import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

-- Reduction OeisA232616.conjecture_3.R1.H1.R2.H2.R2 of step OeisA232616.conjecture_3.R1.H1.R2.H2
-- Credit: @anfreshman (building on team note #971084 by @joce)

/-!
# A232616, conjecture 3, `x` odd and `x + n ≡ 0 (mod 4)`: p-adic valuation & square-exponent reduction

For `x^n + n = z^2` with odd `x > 1`, `z > 1`, odd `n > 1`, `x + n ≡ 0 (mod 4)`, `¬ IsSquare x`:

1. **Shared-prime valuation parity (`shared_prime_even_factorization`)**:
   If a prime `p` divides `x`, then `p ^ n > n`, so `n.factorization p < n` and `p ^ (n.factorization p + 1) ∣ x ^ n`.
   Hence `(x ^ n + n).factorization p = n.factorization p`. Because `x ^ n + n = z ^ 2`,
   `n.factorization p` must be even.
2. **Coprime odd square exponents (`no_coprime_odd_square_exponent`)**:
   If `n = s ^ 2 > 1` is odd and `Nat.Coprime x n`, then `z - s` and `z + s` are coprime positive
   factors of `x ^ n`, hence both are `n`-th powers `a ^ n` and `b ^ n` with `1 ≤ a < b`.
   Then `2 * s = b ^ n - a ^ n ≥ (a + 1) ^ n - a ^ n ≥ n = s ^ 2 ≥ 3 * s`, contradiction.
3. **Prime-power base with odd square exponent (`no_prime_power_odd_square_exponent`)**:
   If `x = p ^ k` is a prime power and `n = s ^ 2 > 1` is odd with `p ∣ s`, dividing out
   `g = p ^ (s.factorization p)` leaves coprime factors `z₁ - s₁ = 1` and `z₁ + s₁ = p ^ (k * n - 2 * e)`,
   forcing `3 ^ n ≤ p ^ (k * n) ≤ n * (2 * n + 1) < 3 ^ n`, contradiction.

Remaining hypotheses:
* `H1`: `¬ IsSquare n`, with `Even (n.factorization p)` for every prime `p ∣ x`.
* `H2`: `IsSquare n`, with `¬ Nat.Coprime x n`, `2 ≤ x.primeFactors.card`, and `Even (n.factorization p)`
  for every prime `p ∣ x`.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H2_R2

/-- For every prime `p ∣ x`, `n.factorization p` is even whenever `x ^ n + n = z ^ 2` with `1 < n`. -/
lemma shared_prime_even_factorization {x z n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hpx : p ∣ x) (heq : x ^ n + n = z ^ 2) : Even (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at heq
    omega
  set e := n.factorization p
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hpe_not_dvd : ¬ p ^ (e + 1) ∣ n := by
    intro h
    have hle : e + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp h
    omega
  have hpe_le : p ^ e ≤ n := Nat.le_of_dvd (by omega) hpe_dvd
  have hlt_pow : n < p ^ n := Nat.lt_pow_self hp.one_lt
  have he_lt_n : e < n := by
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_right hp.pos h
    omega
  have hpxn : p ^ (e + 1) ∣ x ^ n :=
    (Nat.pow_dvd_pow p (show e + 1 ≤ n by omega)).trans (pow_dvd_pow_of_dvd hpx n)
  have hpe_xn : p ^ e ∣ x ^ n :=
    (Nat.pow_dvd_pow p (Nat.le_succ e)).trans hpxn
  have hdvd_z2 : p ^ e ∣ z ^ 2 := by
    rw [← heq]
    exact dvd_add hpe_xn hpe_dvd
  have hnot_dvd_z2 : ¬ p ^ (e + 1) ∣ z ^ 2 := by
    rw [← heq]
    intro h
    exact hpe_not_dvd ((Nat.dvd_add_right hpxn).mp h)
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hge : e ≤ (z ^ 2).factorization p :=
    (hp.pow_dvd_iff_le_factorization hz2_ne).mp hdvd_z2
  have hlt : (z ^ 2).factorization p < e + 1 := by
    by_contra h
    push Not at h
    exact hnot_dvd_z2 ((hp.pow_dvd_iff_le_factorization hz2_ne).mpr h)
  have hfac_eq : (z ^ 2).factorization p = e := by omega
  rw [Nat.factorization_pow] at hfac_eq
  simp only [Finsupp.smul_apply, smul_eq_mul] at hfac_eq
  exact ⟨z.factorization p, by omega⟩

/-- Elementary lower bound `(a + 1) ^ n ≥ a ^ n + n` for `1 ≤ a` and `1 ≤ n`. -/
lemma succ_pow_ge_pow_add (a n : ℕ) (ha : 1 ≤ a) : a ^ n + n ≤ (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (a + 1) ^ k ≥ 1 := Nat.one_le_pow k (a + 1) (by omega)
    calc
      a ^ (k + 1) + (k + 1) = a ^ k * a + k + 1 := by ring
      _ ≤ (a ^ k + k) * a + (a + 1) ^ k := by nlinarith
      _ ≤ (a + 1) ^ k * a + (a + 1) ^ k := Nat.add_le_add_right (Nat.mul_le_mul_right a ih) _
      _ = (a + 1) ^ (k + 1) := by ring

/-- If `u * v = x ^ n` with `Nat.Coprime u v` and `u, v > 0`, then `u` and `v` are `n`-th powers. -/
lemma coprime_mul_eq_pow_iff {u v x n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hcop : Nat.Coprime u v) (hmul : u * v = x ^ n) :
    (∃ a : ℕ, u = a ^ n) ∧ (∃ b : ℕ, v = b ^ n) := by
  have h_one : ∀ {w y : ℕ}, 0 < w → 0 < y → Nat.Coprime w y → w * y = x ^ n → ∃ a : ℕ, w = a ^ n := by
    intro w y hw hy hwy hEq
    refine ⟨∏ p ∈ w.primeFactors, p ^ (w.factorization p / n), ?_⟩
    rw [← Finset.prod_pow]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hw.ne']
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpw : p ∣ w := Nat.dvd_of_mem_primeFactors hp
    have hpy : ¬ p ∣ y := fun h => hpp.not_dvd_one (hwy.gcd_eq_one ▸ Nat.dvd_gcd hpw h)
    have hfy : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
    have hfac : (w * y).factorization p = (x ^ n).factorization p := congrArg (fun t => t.factorization p) hEq
    rw [Nat.factorization_mul hw.ne' hy.ne', Finsupp.add_apply, hfy, add_zero,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
    have hdvd : n ∣ w.factorization p := ⟨x.factorization p, by omega⟩
    exact (Nat.div_mul_cancel hdvd).symm
  exact ⟨h_one hu hv hcop hmul, h_one hv hu hcop.symm (by rwa [mul_comm])⟩

/-- No solution exists when `n = s ^ 2 > 1` is an odd square coprime to odd `x > 1`. -/
lemma no_coprime_odd_square_exponent {x z n s : ℕ} (hx : 1 < x) (hn : 1 < n)
    (hnod : ¬ 2 ∣ n) (hxo : Odd x) (hs : n = s ^ 2) (hcop : Nat.Coprime x n)
    (heq : x ^ n + n = z ^ 2) : False := by
  have hs3 : 3 ≤ s := by
    have hs2 : 2 ≤ s := by
      by_contra h
      push Not at h
      interval_cases s <;> omega
    have hs_odd : ¬ 2 ∣ s := by
      intro h
      exact hnod (hs ▸ dvd_trans h (dvd_pow_self s (by decide)))
    omega
  have hcop_xs : Nat.Coprime x s := by
    rw [hs] at hcop
    exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) x s).mp hcop
  have hsz : s < z := by
    have h1 : s ^ 2 < z ^ 2 := by
      have hxpow : 0 < x ^ n := pow_pos (by omega) n
      omega
    nlinarith
  have hmul : (z - s) * (z + s) = x ^ n := by
    have hs2_le : s ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hsz.le 2
    have hsub : (z - s) * (z + s) = z ^ 2 - s ^ 2 := by
      zify [hsz.le, hs2_le]
      ring
    omega
  have hcop_fac : Nat.Coprime (z - s) (z + s) := by
    refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
    have hpxn : p ∣ x ^ n := hmul ▸ dvd_mul_of_dvd_left hd1 (z + s)
    have hpx : p ∣ x := hp.dvd_of_dvd_pow hpxn
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hxo.not_two_dvd_nat hpx
    have hp2s : p ∣ 2 * s := by
      have hdiff : (z + s) - (z - s) = 2 * s := by omega
      rw [← hdiff]
      exact Nat.dvd_sub hd2 hd1
    have hps : p ∣ s := (hp.dvd_mul.mp hp2s).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact hp.not_dvd_one (hcop_xs.gcd_eq_one ▸ Nat.dvd_gcd hpx hps)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    coprime_mul_eq_pow_iff (by omega : 0 < z - s) (by omega : 0 < z + s) hcop_fac hmul
  have ha1 : 1 ≤ a := by
    by_contra h
    push Not at h
    have ha0 : a = 0 := by omega
    rw [ha0, zero_pow (by omega)] at ha
    omega
  have hab : a < b := by
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_left h n
    omega
  have hstep : a ^ n + n ≤ b ^ n :=
    (succ_pow_ge_pow_add a n ha1).trans (Nat.pow_le_pow_left (show a + 1 ≤ b by omega) n)
  have hgap : n ≤ 2 * s := by omega
  nlinarith

/-- Elementary growth bound `n * (2 * n + 1) < 3 ^ n` for all `n ≥ 6`. -/
lemma three_pow_gt_quad (n : ℕ) (hn : 6 ≤ n) : n * (2 * n + 1) < 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    nlinarith

/-- No solution exists when `x` is a prime power (`x.primeFactors.card = 1`) and `n = s ^ 2 > 1` is odd. -/
lemma no_prime_power_odd_square_exponent {x z n s : ℕ} (hx : 1 < x) (hn : 1 < n)
    (hnod : ¬ 2 ∣ n) (hxo : Odd x) (hs : n = s ^ 2) (hcard : x.primeFactors.card = 1)
    (heq : x ^ n + n = z ^ 2) : False := by
  obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hcard
  have hpmem : p ∈ x.primeFactors := by simp [hp_set]
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpx : p ∣ x := Nat.dvd_of_mem_primeFactors hpmem
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    have hne2 : p ≠ 2 := by rintro rfl; exact hxo.not_two_dvd_nat hpx
    omega
  by_cases hps : p ∣ s
  · -- Shared prime `p ∣ s`: divide out `g = p ^ (s.factorization p)`
    have hs3 : 3 ≤ s := by
      have hs2 : 2 ≤ s := by
        by_contra h; push Not at h; interval_cases s <;> omega
      have hs_odd : ¬ 2 ∣ s := by
        intro h; exact hnod (hs ▸ dvd_trans h (dvd_pow_self s (by decide)))
      omega
    have hn9 : 9 ≤ n := by nlinarith
    have hx_eq : x = p ^ (x.factorization p) := by
      have hprod := Nat.prod_primeFactors_pow_factorization (show x ≠ 0 by omega)
      rw [hp_set, Finset.prod_singleton] at hprod
      exact hprod
    set k := x.factorization p
    have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpx
    set e := s.factorization p
    have he_n : n.factorization p = 2 * e := by
      rw [hs, Nat.factorization_pow]
      simp [e]
    have hn0 : n ≠ 0 := by omega
    have hz0 : z ≠ 0 := by rintro rfl; simp at heq; omega
    have hpe_le : p ^ (2 * e) ≤ n := by
      rw [← he_n]; exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have h2e_lt_n : 2 * e < n := by
      have hlt := Nat.lt_pow_self hp.one_lt (n := n)
      by_contra h; push Not at h
      have := Nat.pow_le_pow_right hp.pos h
      omega
    have hkn_ge : 2 * e + 1 ≤ k * n := by nlinarith
    have hxn_eq : x ^ n = p ^ (k * n) := by rw [hx_eq, ← pow_mul]
    have hpe1_xn : p ^ (2 * e + 1) ∣ x ^ n := by
      rw [hxn_eq]; exact Nat.pow_dvd_pow p hkn_ge
    have hpe_n : p ^ (2 * e) ∣ n := he_n ▸ Nat.ordProj_dvd n p
    have hpe1_not_n : ¬ p ^ (2 * e + 1) ∣ n := by
      intro h
      have := (hp.pow_dvd_iff_le_factorization hn0).mp h
      omega
    have hz2_fac : (z ^ 2).factorization p = 2 * e := by
      have hge : 2 * e ≤ (z ^ 2).factorization p := by
        apply (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hz0)).mp
        rw [← heq]
        exact dvd_add ((Nat.pow_dvd_pow p (Nat.le_succ _)).trans hpe1_xn) hpe_n
      have hlt : (z ^ 2).factorization p < 2 * e + 1 := by
        by_contra h; push Not at h
        have hd : p ^ (2 * e + 1) ∣ z ^ 2 :=
          (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hz0)).mpr h
        rw [← heq] at hd
        exact hpe1_not_n ((Nat.dvd_add_right hpe1_xn).mp hd)
      omega
    have hz_fac : z.factorization p = e := by
      rw [Nat.factorization_pow] at hz2_fac
      simp only [Finsupp.smul_apply, smul_eq_mul] at hz2_fac
      omega
    set g := p ^ e
    have hg_pos : 0 < g := pow_pos hp.pos e
    have hgs : g ∣ s := Nat.ordProj_dvd s p
    have hgz : g ∣ z := by
      dsimp [g]
      rw [← hz_fac]
      exact Nat.ordProj_dvd z p
    obtain ⟨s₁, hs₁⟩ := hgs
    obtain ⟨z₁, hz₁⟩ := hgz
    have hp_not_s₁ : ¬ p ∣ s₁ := by
      intro h
      have hpe1 : p ^ (e + 1) ∣ s := by
        rw [hs₁, pow_succ]
        exact mul_dvd_mul_left g h
      have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
      omega
    have hs₁_lt_z₁ : s₁ < z₁ := by
      have hsz : s < z := by
        have hxpos : 0 < x ^ n := pow_pos (by omega) n
        nlinarith
      rw [hs₁, hz₁] at hsz
      exact (Nat.mul_lt_mul_left hg_pos).mp hsz
    have hmul_red : (z₁ - s₁) * (z₁ + s₁) = p ^ (k * n - 2 * e) := by
      have hg2_eq : g ^ 2 = p ^ (2 * e) := by dsimp [g]; rw [← pow_mul, mul_comm]
      have hmul_g2 : g ^ 2 * ((z₁ - s₁) * (z₁ + s₁)) = g ^ 2 * p ^ (k * n - 2 * e) := by
        have h1 : g ^ 2 * ((z₁ - s₁) * (z₁ + s₁)) = z ^ 2 - s ^ 2 := by
          have hs2_le : s ^ 2 ≤ z ^ 2 := by rw [← hs, ← heq]; exact Nat.le_add_left n (x ^ n)
          have h1' : (g * s₁) ^ 2 ≤ (g * z₁) ^ 2 := by rw [← hs₁, ← hz₁]; exact hs2_le
          rw [hs₁, hz₁]
          zify [hs₁_lt_z₁.le, h1']
          ring
        have h2 : g ^ 2 * p ^ (k * n - 2 * e) = x ^ n := by
          rw [hg2_eq, ← pow_add, Nat.add_sub_cancel' (by omega), hxn_eq]
        rw [h1, h2, ← hs, ← heq, Nat.add_sub_cancel]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) hmul_g2
    have hnot_both : ¬ (p ∣ z₁ - s₁ ∧ p ∣ z₁ + s₁) := by
      rintro ⟨hd1, hd2⟩
      have hp2s₁ : p ∣ 2 * s₁ := by
        have hdiff : (z₁ + s₁) - (z₁ - s₁) = 2 * s₁ := by omega
        rw [← hdiff]
        exact Nat.dvd_sub hd2 hd1
      have hp_ne2 : p ≠ 2 := by omega
      exact hp_not_s₁ ((hp.dvd_mul.mp hp2s₁).resolve_left (fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)))
    have hz1_minus_eq_one : z₁ - s₁ = 1 := by
      have hdvd_minus : z₁ - s₁ ∣ p ^ (k * n - 2 * e) := ⟨z₁ + s₁, hmul_red.symm⟩
      have hdvd_plus : z₁ + s₁ ∣ p ^ (k * n - 2 * e) := ⟨z₁ - s₁, hmul_red.symm.trans (mul_comm _ _)⟩
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hdvd_minus
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd_plus
      have hij : i ≤ j := by
        by_contra h; push Not at h
        have hpj : p ^ j < p ^ i := Nat.pow_lt_pow_right hp.one_lt h
        omega
      by_cases hi0 : i = 0
      · simpa [hi0] using hi
      · exfalso
        apply hnot_both
        exact ⟨hi ▸ dvd_pow_self p hi0, hj ▸ dvd_pow_self p (by omega)⟩
    have hz1_plus_eq : z₁ + s₁ = p ^ (k * n - 2 * e) := by
      rw [hz1_minus_eq_one, one_mul] at hmul_red
      exact hmul_red
    have h2s1 : p ^ (k * n - 2 * e) = 2 * s₁ + 1 := by omega
    have hupper : p ^ (k * n) ≤ n * (2 * n + 1) := by
      have hg2_eq : g ^ 2 = p ^ (2 * e) := by dsimp [g]; rw [← pow_mul, mul_comm]
      have hg2_le_n : g ^ 2 ≤ n := by rw [hg2_eq]; exact hpe_le
      have hs1_le_n : s₁ ≤ n := by
        have : s₁ ≤ s := by rw [hs₁]; exact Nat.le_mul_of_pos_left s₁ hg_pos
        nlinarith
      calc
        p ^ (k * n) = g ^ 2 * p ^ (k * n - 2 * e) := by
          rw [hg2_eq, ← pow_add, Nat.add_sub_cancel' (by omega)]
        _ = g ^ 2 * (2 * s₁ + 1) := by rw [h2s1]
        _ ≤ n * (2 * n + 1) := Nat.mul_le_mul hg2_le_n (by omega)
    have hlower : 3 ^ n ≤ p ^ (k * n) := by
      calc
        3 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp3 n
        _ ≤ p ^ (k * n) := Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left n hk1)
    have hgt := three_pow_gt_quad n (by omega)
    omega
  · -- `p ∤ s`, so `Nat.Coprime x n` and we apply `no_coprime_odd_square_exponent`
    have hcop_xs : Nat.Coprime x s := by
      refine Nat.coprime_of_dvd fun q hq hqx hqs => ?_
      have hqmem : q ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqx, by omega⟩
      rw [hp_set, Finset.mem_singleton] at hqmem
      exact hps (hqmem ▸ hqs)
    have hcop_xn : Nat.Coprime x n := hs ▸ hcop_xs.pow_right 2
    exact no_coprime_odd_square_exponent hx hn hnod hxo hs hcop_xn heq

/-- Nonsquare odd exponent `n`, with every prime factor of `x` having even valuation in `n`. -/
def H1 : Prop :=
  ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n →
    Odd x → (x + n) % 4 = 0 → ¬ IsSquare x → ¬ IsSquare n →
    (∀ p : ℕ, p.Prime → p ∣ x → Even (n.factorization p)) →
    x ^ n + n ≠ z ^ 2

/-- Odd square exponent `n` sharing a prime with a non-prime-power base `x`, with even valuations. -/
def H2 : Prop :=
  ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n →
    Odd x → (x + n) % 4 = 0 → ¬ IsSquare x → IsSquare n →
    ¬ Nat.Coprime x n → 2 ≤ x.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ x → Even (n.factorization p)) →
    x ^ n + n ≠ z ^ 2

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R2.H2 := by
  intro h1 h2 x z n hx hz hn hnod hxo hx4 hxsq heq
  have heven : ∀ p : ℕ, p.Prime → p ∣ x → Even (n.factorization p) :=
    fun p hp hpx => shared_prime_even_factorization hn hp hpx heq
  by_cases hnsq : IsSquare n
  · obtain ⟨s, hs⟩ := hnsq
    have hs_pow : n = s ^ 2 := by simpa [pow_two] using hs
    by_cases hcop : Nat.Coprime x n
    · exact no_coprime_odd_square_exponent hx hn hnod hxo hs_pow hcop heq
    · have hcard_pos : 1 ≤ x.primeFactors.card := by
        have hne : x.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hx
        exact Finset.card_pos.mpr hne
      by_cases hcard1 : x.primeFactors.card = 1
      · exact no_prime_power_odd_square_exponent hx hn hnod hxo hs_pow hcard1 heq
      · exact h2 x z n hx hz hn hnod hxo hx4 hxsq ⟨s, hs⟩ hcop (by omega) heven heq
  · exact h1 x z n hx hz hn hnod hxo hx4 hxsq hnsq heven heq

end OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H2_R2
