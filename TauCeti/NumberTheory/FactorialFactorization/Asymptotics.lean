/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.SmoothNumbers
public import TauCeti.NumberTheory.FactorialFactorization.Balance
public import TauCeti.NumberTheory.FactorialFactorization.Basic
public import TauCeti.NumberTheory.FactorialFactorization.Score
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Choose.Factorization
import TauCeti.Algebra.Order.BigOperators.Sum.Union
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Data.Nat.Interval
import TauCeti.NumberTheory.Chebyshev.PowerTail

/-!
# Asymptotics for bounded factorial factorizations and Erdős problem 392

This file constructs the initial smooth approximate factorization
`Nat.factorialFactorizationInitial n M L` of `n!`, consisting of `M` copies of each
`(n / L)`-smooth integer in `[n - n / M, n)`, bounds its prime-exponent balances and
waste-and-score penalty, and deduces the two asymptotics for `Nat.factorialFactorCount`:
* `Nat.factorialFactorCount_self_sub_isLittleO`:
  `factorialFactorCount n n = n - n / log n + o(n / log n)`;
* `Nat.factorialFactorCount_sq_sub_isLittleO` (Erdős problem 392):
  `factorialFactorCount (n ^ 2) n = n / 2 - n / (2 log n) + o(n / log n)`.

## References

* A. Kontorovich, T. Tao and contributors, *Prime Number Theorem And …*, blueprint, §8.1,
  Theorems 8.1.1–8.1.2 (initial smooth factorization and score estimates).
* T. F. Bloom, *Erdős problem #392*, <https://www.erdosproblems.com/392>.
* T. Tao and contributors, *IEANTN: Integrated Explicit Analytic Number Theory Network*, the
  Erdős 392 blueprint, <https://github.com/teorth/IEANTN>.
* B. Alexeev et al., *Decomposing a factorial into large factors*, arXiv:2503.20170v4, §1.
-/

public section

open Filter Finset Asymptotics Topology

namespace Nat

/-! ### Initial smooth factorization -/

/-- The `(n / L)`-smooth integers in `[n - n / M, n)`. -/
def factorialFactorizationInitialSmoothSet (n M L : ℕ) : Finset ℕ :=
  (Finset.Ico (n - n / M) n).filter (· ∈ Nat.smoothNumbers (n / L))

/-- Defining formula for `Nat.factorialFactorizationInitialSmoothSet`. -/
theorem factorialFactorizationInitialSmoothSet_def (n M L : ℕ) :
    factorialFactorizationInitialSmoothSet n M L =
      (Finset.Ico (n - n / M) n).filter (· ∈ Nat.smoothNumbers (n / L)) := (rfl)

/-- Membership criterion for `Nat.factorialFactorizationInitialSmoothSet`. -/
@[simp]
theorem mem_factorialFactorizationInitialSmoothSet {n M L a : ℕ} :
    a ∈ factorialFactorizationInitialSmoothSet n M L ↔
      n - n / M ≤ a ∧ a < n ∧ a ∈ Nat.smoothNumbers (n / L) := by
  simp [factorialFactorizationInitialSmoothSet_def, and_assoc]

/-- The initial approximate factorization `A₀` of `n!`, consisting of `M` copies of each
`(n / L)`-smooth integer in `[n - n / M, n)`. -/
def factorialFactorizationInitial (n M L : ℕ) : Multiset ℕ :=
  M • (factorialFactorizationInitialSmoothSet n M L).val

/-- Defining formula for `Nat.factorialFactorizationInitial`. -/
theorem factorialFactorizationInitial_def (n M L : ℕ) :
    factorialFactorizationInitial n M L =
      M • (factorialFactorizationInitialSmoothSet n M L).val := (rfl)

/-- Every element of `Nat.factorialFactorizationInitial n M L` lies in `[1, n]`. -/
theorem mem_factorialFactorizationInitial_bounds (n M L : ℕ) :
    ∀ a ∈ factorialFactorizationInitial n M L, 1 ≤ a ∧ a ≤ n := by
  intro a ha
  rw [factorialFactorizationInitial_def, Multiset.mem_nsmul] at ha
  have ha' := mem_factorialFactorizationInitialSmoothSet.1 ha.2
  exact ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers ha'.2.2), ha'.2.1.le⟩

/-- The cardinality of `Nat.factorialFactorizationInitial n M L` is at most `n`. -/
theorem card_factorialFactorizationInitial_le (n M L : ℕ) :
    (factorialFactorizationInitial n M L).card ≤ n := by
  rw [factorialFactorizationInitial_def, Multiset.card_nsmul, Finset.card_val]
  calc
    M * #(factorialFactorizationInitialSmoothSet n M L)
      ≤ M * #(Finset.Ico (n - n / M) n) :=
        Nat.mul_le_mul_left M (Finset.card_le_card (Finset.filter_subset _ _))
    _ = M * (n - (n - n / M)) := by rw [Nat.card_Ico]
    _ = M * (n / M) := by rw [Nat.sub_sub_self (Nat.div_le_self n M)]
    _ ≤ n := Nat.mul_div_le n M

private lemma one_sub_inv_pos {M : ℕ} (hM : 2 ≤ M) : 0 < 1 - 1 / (M : ℝ) :=
  sub_pos.2 ((div_lt_one (by positivity)).2 (by exact_mod_cast (by omega : 1 < M)))

/-- For `2 ≤ M`, the waste of `Nat.factorialFactorizationInitial n M L` is at most
`n * log (1 / (1 - 1 / M))`. -/
theorem factorialFactorizationWaste_factorialFactorizationInitial_le {n M L : ℕ} (hM : 2 ≤ M) :
    factorialFactorizationWaste n (factorialFactorizationInitial n M L) ≤
      n * Real.log (1 / (1 - 1 / (M : ℝ))) := by
  have hM0 : (0 : ℝ) < M := by positivity
  have h1M : 0 < 1 - 1 / (M : ℝ) := one_sub_inv_pos hM
  have hlog0 : 0 ≤ Real.log (1 / (1 - 1 / (M : ℝ))) :=
    Real.log_nonneg ((one_le_div h1M).2 (by linarith [_root_.div_pos zero_lt_one hM0]))
  have hterm (a : ℕ) (ha : a ∈ factorialFactorizationInitialSmoothSet n M L) :
      Real.log ((n : ℝ) / (a : ℝ)) ≤ Real.log (1 / (1 - 1 / (M : ℝ))) := by
    have ha_mem := mem_factorialFactorizationInitialSmoothSet.1 ha
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers ha_mem.2.2)
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (ha1.trans ha_mem.2.1.le)
    refine Real.log_le_log (_root_.div_pos hn_pos ha_pos) ?_
    have hsub : (n : ℝ) * (1 - 1 / (M : ℝ)) ≤ (n - n / M : ℕ) := by
      have h2 : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M :=
        (le_div_iff₀ hM0).2 (by exact_mod_cast Nat.div_mul_le_self n M)
      rw [Nat.cast_sub (Nat.div_le_self n M), mul_sub, mul_one, ← mul_div_assoc, mul_one]
      linarith
    have ha_ge : (n : ℝ) * (1 - 1 / (M : ℝ)) ≤ a := hsub.trans (by exact_mod_cast ha_mem.1)
    rw [div_le_div_iff₀ ha_pos h1M, one_mul]
    exact ha_ge
  rw [factorialFactorizationInitial_def, factorialFactorizationWaste_nsmul,
    factorialFactorizationWaste_def, ← Finset.sum_eq_multiset_sum]
  calc
    (M : ℝ) * ∑ a ∈ factorialFactorizationInitialSmoothSet n M L, Real.log ((n : ℝ) / (a : ℝ))
      ≤ (M : ℝ) * ∑ _ ∈ factorialFactorizationInitialSmoothSet n M L,
          Real.log (1 / (1 - 1 / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hM0.le
    _ = ((factorialFactorizationInitial n M L).card : ℝ) *
          Real.log (1 / (1 - 1 / (M : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, factorialFactorizationInitial_def,
          Multiset.card_nsmul, Finset.card_val, Nat.cast_mul]; ring
    _ ≤ n * Real.log (1 / (1 - 1 / (M : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_factorialFactorizationInitial_le n M L) hlog0

/-! ### Interval prime-exponent bounds -/

private lemma card_Ico_sub_div_filter_dvd_bounds {n M d : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) :
    (n / M) / d ≤ #((Finset.Ico (n - n / M) n).filter (d ∣ ·)) ∧
      #((Finset.Ico (n - n / M) n).filter (d ∣ ·)) ≤ (n / M) / d + 1 := by
  have hdiv2 : n / M ≤ n / 2 := Nat.div_le_div_left hM zero_lt_two
  have hlt2 : n / 2 < n := Nat.div_lt_self hn one_lt_two
  have hsub1 : 1 ≤ n - n / M := by omega
  have hIco_eq : Finset.Ico (n - n / M) n = Finset.Ioc (n - n / M - 1) (n - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  rw [hIco_eq, Nat.Ioc_filter_dvd_card]
  have hdiff : (n - 1) - (n - n / M - 1) = n / M := by
    rw [Nat.sub_sub_sub_cancel_right hsub1, Nat.sub_sub_self (hdiv2.trans hlt2.le)]
  exact ⟨by simpa [hdiff] using Nat.sub_div_le_div_sub_div (n - 1) (n - n / M - 1) d,
    by simpa [hdiff] using Nat.div_sub_div_le_sub_div_add_one (n - 1) (n - n / M - 1) d⟩

private lemma sum_Ico_factorization_eq {n M p : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hp : p.Prime) :
    ∑ m ∈ Finset.Ico (n - n / M) n, m.factorization p =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
        #((Finset.Ico (n - n / M) n).filter (p ^ i ∣ ·)) := by
  have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_add_one _
  have hdiv2 : n / M ≤ n / 2 := Nat.div_le_div_left hM zero_lt_two
  have hlt2 : n / 2 < n := Nat.div_lt_self hn one_lt_two
  have hm_pos {m : ℕ} (hm : m ∈ Finset.Ico (n - n / M) n) : 0 < m :=
    (by omega : 1 ≤ n - n / M).trans (Finset.mem_Ico.1 hm).1
  have hm_lt {m : ℕ} (hm : m ∈ Finset.Ico (n - n / M) n) : m < p ^ (Nat.log p n + 1) :=
    (Finset.mem_Ico.1 hm).2.trans (Nat.lt_pow_of_log_lt hp.one_lt hb)
  trans ∑ m ∈ Finset.Ico (n - n / M) n,
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), if p ^ i ∣ m then 1 else 0
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (hm_pos hm) (hm_lt hm), Finset.card_filter]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm

private lemma mul_sum_Ico_factorization_le {n M p : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hp : p.Prime) :
    M * ∑ m ∈ Finset.Ico (n - n / M) n, m.factorization p ≤
      (n !).factorization p + M * Nat.log p n := by
  have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_add_one _
  rw [sum_Ico_factorization_eq hM hn hp, Nat.factorization_factorial hp hb, Finset.mul_sum]
  calc
    ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
        M * #((Finset.Ico (n - n / M) n).filter (p ^ i ∣ ·))
      ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n / p ^ i + M) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hd : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
        have hhi := (card_Ico_sub_div_filter_dvd_bounds (d := p ^ i) hM hn).2
        have hmul : M * ((n / M) / p ^ i) ≤ n / p ^ i := by
          rw [Nat.le_div_iff_mul_le hd]
          calc
            M * ((n / M) / p ^ i) * p ^ i = M * (p ^ i * ((n / M) / p ^ i)) := by ring
            _ ≤ M * (n / M) := Nat.mul_le_mul_left M (Nat.mul_div_le _ _)
            _ ≤ n := Nat.mul_div_le n M
        have := Nat.mul_le_mul_left M hhi
        rw [mul_add, mul_one] at this
        omega
    _ = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i + M * Nat.log p n := by
        simp [Finset.sum_add_distrib, mul_comm]

private lemma factorization_factorial_le_mul_sum_Ico {n M p : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n)
    (hp : p.Prime) :
    (n !).factorization p ≤
      M * ∑ m ∈ Finset.Ico (n - n / M) n, m.factorization p + M * Nat.log p n := by
  have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_add_one _
  rw [sum_Ico_factorization_eq hM hn hp, Nat.factorization_factorial hp hb, Finset.mul_sum]
  calc
    ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i
      ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
          (M * #((Finset.Ico (n - n / M) n).filter (p ^ i ∣ ·)) + M) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hd : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
        have hlo := (card_Ico_sub_div_filter_dvd_bounds (d := p ^ i) hM hn).1
        have hlt : n < (M * ((n / M) / p ^ i) + M) * p ^ i := by
          have h1 : n < M * (n / M + 1) := by
            have := Nat.div_add_mod n M
            have := Nat.mod_lt n (by omega : 0 < M)
            nlinarith
          have h2 : n / M + 1 ≤ p ^ i * ((n / M) / p ^ i + 1) := Nat.lt_mul_div_succ (n / M) hd
          calc
            n < M * (n / M + 1) := h1
            _ ≤ M * (p ^ i * ((n / M) / p ^ i + 1)) := Nat.mul_le_mul_left M h2
            _ = (M * ((n / M) / p ^ i) + M) * p ^ i := by ring
        have hdiv_lt : n / p ^ i < M * ((n / M) / p ^ i) + M := (Nat.div_lt_iff_lt_mul hd).2 hlt
        have := Nat.mul_le_mul_left M hlo
        omega
    _ = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
          M * #((Finset.Ico (n - n / M) n).filter (p ^ i ∣ ·)) + M * Nat.log p n := by
        simp [Finset.sum_add_distrib, mul_comm]

private lemma mul_sum_Ico_factorization_bounds {n M p : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n)
    (hp : p.Prime) :
    M * ∑ m ∈ Finset.Ico (n - n / M) n, m.factorization p ≤
        (n !).factorization p + M * Nat.log p n ∧
      (n !).factorization p ≤
        M * ∑ m ∈ Finset.Ico (n - n / M) n, m.factorization p + M * Nat.log p n :=
  ⟨mul_sum_Ico_factorization_le hM hn hp, factorization_factorial_le_mul_sum_Ico hM hn hp⟩

/-! ### Balance bounds for the initial factorization -/

private lemma initialSmoothSet_prod_factorization {n M L p : ℕ} :
    (factorialFactorizationInitial n M L).prod.factorization p =
      M * ∑ m ∈ factorialFactorizationInitialSmoothSet n M L, m.factorization p := by
  rw [factorialFactorizationInitial_def, Multiset.prod_nsmul, factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.prod_val]
  simp only [id_eq]
  rw [factorization_prod_apply]
  intro m hm
  exact Nat.ne_zero_of_mem_smoothNumbers (mem_factorialFactorizationInitialSmoothSet.1 hm).2.2

/-- For primes `p ≥ n / L`, `factorialFactorizationInitial n M L` has no factor divisible by `p`,
so its balance at `p` is `-(n / p)`. -/
theorem factorialFactorizationBalance_factorialFactorizationInitial_of_div_le {n M L p : ℕ}
    (hn2 : n < (n / L) ^ 2) (hp : p.Prime) (hp_ge : n / L ≤ p) :
    factorialFactorizationBalance n (factorialFactorizationInitial n M L) p =
      -((n / p : ℕ) : ℤ) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn2
  have hsum0 : ∑ m ∈ factorialFactorizationInitialSmoothSet n M L, m.factorization p = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    refine factorization_eq_zero_of_not_dvd fun hdvd ↦ ?_
    have hlt := (mem_factorialFactorizationInitialSmoothSet.1 hm).2.2.2 p
      ((Nat.mem_primeFactorsList (Nat.ne_zero_of_mem_smoothNumbers
        (mem_factorialFactorizationInitialSmoothSet.1 hm).2.2)).2 ⟨hp, hdvd⟩)
    omega
  have hfac_n : (n !).factorization p = n / p := by
    have hnp : n < p ^ 2 := hn2.trans_le (Nat.pow_le_pow_left hp_ge 2)
    have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow hn0 hnp
    rw [Nat.factorization_factorial hp hlog, Nat.Ico_succ_singleton 1,
      Finset.sum_singleton, pow_one]
  rw [factorialFactorizationBalance_eq_sub, initialSmoothSet_prod_factorization,
    hsum0, mul_zero, hfac_n, Int.natCast_zero, zero_sub]

/-- For every prime `p`, the balance of `factorialFactorizationInitial n M L` at `p` is at most
`M * Nat.log p n`. -/
theorem factorialFactorizationBalance_factorialFactorizationInitial_le_mul_log {n M L p : ℕ}
    (hM : 2 ≤ M) (hp : p.Prime) :
    factorialFactorizationBalance n (factorialFactorizationInitial n M L) p ≤
      ((M * Nat.log p n : ℕ) : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hsum0 : ∑ m ∈ factorialFactorizationInitialSmoothSet 0 M L, m.factorization p = 0 := by
      simp [factorialFactorizationInitialSmoothSet]
    rw [factorialFactorizationBalance_eq_sub, initialSmoothSet_prod_factorization, hsum0]
    simp
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hsum_le : ∑ m ∈ factorialFactorizationInitialSmoothSet n M L, m.factorization p ≤
      ∑ m ∈ Finset.Ico (n - n / M) n, m.factorization p :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hup := (mul_sum_Ico_factorization_bounds hM hn hp).1
  rw [factorialFactorizationBalance_eq_sub, initialSmoothSet_prod_factorization]
  have := Nat.mul_le_mul_left M hsum_le
  omega

/-- For every prime `p` with `n < p ^ 2`, `balance_p ≤ M`. -/
theorem factorialFactorizationBalance_factorialFactorizationInitial_le_of_lt_sq {n M L p : ℕ}
    (hM : 2 ≤ M) (hp : p.Prime) (hnp : n < p ^ 2) :
    factorialFactorizationBalance n (factorialFactorizationInitial n M L) p ≤ M := by
  have hlog : Nat.log p n ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have : Nat.log p n < 2 := Nat.log_lt_of_lt_pow hn0 hnp
      omega
  have h1 := factorialFactorizationBalance_factorialFactorizationInitial_le_mul_log
    (n := n) (L := L) hM hp
  have h2 : M * Nat.log p n ≤ M := (Nat.mul_le_mul_left M hlog).trans_eq (mul_one M)
  omega

/-- For every prime `p`, `balance_p ≤ M * log n / log 2`. -/
theorem factorialFactorizationBalance_factorialFactorizationInitial_le {n M L p : ℕ}
    (hM : 2 ≤ M) (hp : p.Prime) :
    (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) ≤
      M * (Real.log n / Real.log 2) := by
  have hbal := factorialFactorizationBalance_factorialFactorizationInitial_le_mul_log
    (n := n) (L := L) hM hp
  have hlog : (Nat.log p n : ℝ) ≤ Real.log n / Real.log 2 :=
    (Nat.cast_le.mpr (Nat.log_anti_left one_lt_two hp.two_le)).trans
      (by simpa [Real.logb] using Real.natLog_le_logb n 2)
  calc
    (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ)
      ≤ M * Nat.log p n := by exact_mod_cast hbal
    _ ≤ M * (Real.log n / Real.log 2) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg M)

private lemma neg_mul_log_le_factorialFactorizationBalance_initial_of {n M L p : ℕ}
    (hM : 2 ≤ M) (hn : 1 ≤ n) (hp : p.Prime) (hp_lt : p < n / L)
    (hmul : ∀ q, q.Prime → n / L ≤ q → n ≤ p * q) :
    -((M * Nat.log p n : ℕ) : ℤ) ≤
      factorialFactorizationBalance n (factorialFactorizationInitial n M L) p := by
  have hdiv2 : n / M ≤ n / 2 := Nat.div_le_div_left hM zero_lt_two
  have hlt2 : n / 2 < n := Nat.div_lt_self hn one_lt_two
  have hsum_eq : ∑ m ∈ factorialFactorizationInitialSmoothSet n M L, m.factorization p =
      ∑ m ∈ Finset.Ico (n - n / M) n, m.factorization p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hmS ↦ ?_
    by_cases hdvd : p ∣ m
    · exfalso
      have hm1 : 1 ≤ m := (by omega : 1 ≤ n - n / M).trans (Finset.mem_Ico.1 hm).1
      have hnot : m ∉ Nat.smoothNumbers (n / L) := fun h ↦
        hmS (Finset.mem_filter.2 ⟨hm, h⟩)
      rw [Nat.mem_smoothNumbers'] at hnot
      push Not at hnot
      obtain ⟨q, hq, hqm, hq_ge⟩ := hnot
      have hpq : p ≠ q := by omega
      have hpq_le : p * q ≤ m := Nat.le_of_dvd hm1
        (((Nat.coprime_primes hp hq).2 hpq).mul_dvd_of_dvd_of_dvd hdvd hqm)
      have hm_lt : m < n := (Finset.mem_Ico.1 hm).2
      have hle := hmul q hq hq_ge
      omega
    · exact factorization_eq_zero_of_not_dvd hdvd
  have hdn := (mul_sum_Ico_factorization_bounds hM hn hp).2
  rw [factorialFactorizationBalance_eq_sub, initialSmoothSet_prod_factorization, hsum_eq]
  omega

/-- For primes `p` with `n < p ^ 2` and `p < n / L`, every multiple of `p` in `[n - n / M, n)`
is `(n / L)`-smooth, so `-(M : ℤ) ≤ balance_p`. -/
theorem neg_le_factorialFactorizationBalance_factorialFactorizationInitial_of_lt_sq {n M L p : ℕ}
    (hM : 2 ≤ M) (hp : p.Prime) (hnp : n < p ^ 2) (hp_lt : p < n / L) :
    -(M : ℤ) ≤ factorialFactorizationBalance n (factorialFactorizationInitial n M L) p := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hp_lt
  have hge := neg_mul_log_le_factorialFactorizationBalance_initial_of hM
    (Nat.pos_of_ne_zero hn0) hp hp_lt fun q _ hq_ge ↦ by nlinarith
  have hlog : Nat.log p n ≤ 1 := by
    have : Nat.log p n < 2 := Nat.log_lt_of_lt_pow hn0 hnp
    omega
  have h2 : M * Nat.log p n ≤ M := (Nat.mul_le_mul_left M hlog).trans_eq (mul_one M)
  omega

/-- For primes `L < p < n / L`, every multiple of `p` in `[n - n / M, n)` is `(n / L)`-smooth,
so `-(M * log n / log 2) ≤ balance_p`. -/
theorem neg_le_factorialFactorizationBalance_factorialFactorizationInitial_of_gt {n M L p : ℕ}
    (hM : 2 ≤ M) (hn2 : n < (n / L) ^ 2) (hp : p.Prime) (hpL : L < p) (hp_lt : p < n / L) :
    -(M * (Real.log n / Real.log 2)) ≤
      (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn2)
  have hdiv := Nat.lt_add_one_mul_div_of_lt_div (Nat.lt_div_of_lt_div_sq hn2)
  have hbal_ge := neg_mul_log_le_factorialFactorizationBalance_initial_of hM hn1 hp hp_lt
    fun q _ hq_ge ↦ hdiv.le.trans (Nat.mul_le_mul hpL hq_ge)
  have hlog : (Nat.log p n : ℝ) ≤ Real.log n / Real.log 2 :=
    (Nat.cast_le.mpr (Nat.log_anti_left one_lt_two hp.two_le)).trans
      (by simpa [Real.logb] using Real.natLog_le_logb n 2)
  calc
    -(M * (Real.log n / Real.log 2)) ≤ -((M : ℝ) * (Nat.log p n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg M)
      linarith
    _ ≤ (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) := by
      exact_mod_cast hbal_ge

private lemma sum_Ico_filter_dvd_factorization_le {n L p q : ℕ} (hL_lt : L < n / L)
    (hdiv : n < (L + 1) * (n / L)) (hp : p.Prime) (hpL : p ≤ L) (hq : q ∈ Nat.primesLE n)
    (hq_ge : n / L ≤ q) :
    ∑ m ∈ (Finset.Ico 1 n).filter (q ∣ ·), m.factorization p ≤ L := by
  have hq_prime := Nat.prime_of_mem_primesLE hq
  have hqp : q ≠ p := by omega
  have hsum_div : ∑ m ∈ (Finset.Ico 1 n).filter (q ∣ ·), m.factorization p =
      ∑ m ∈ (Finset.Ico 1 n).filter (q ∣ ·), (m / q).factorization p := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hm).2
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hm).1).1
      rintro rfl; simp at this
    rw [Nat.mul_div_cancel_left k hq_prime.pos, factorization_mul hq_prime.ne_zero hk0,
      Finsupp.add_apply, hq_prime.factorization, Finsupp.single_apply]
    simp [hqp]
  have hle_Icc : ∑ m ∈ (Finset.Ico 1 n).filter (q ∣ ·), (m / q).factorization p ≤
      ∑ c ∈ Finset.Icc 1 L, c.factorization p := by
    rw [← Finset.sum_image (f := fun c ↦ c.factorization p) (g := (· / q))]
    · refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun m hm ↦ ?_)
      have hm' := Finset.mem_filter.1 hm
      have hmq1 : 1 ≤ m / q :=
        Nat.div_pos (Nat.le_of_dvd (Finset.mem_Ico.1 hm'.1).1 hm'.2) hq_prime.pos
      have hmqL : m / q ≤ L := by
        have : m < (L + 1) * q := (Finset.mem_Ico.1 hm'.1).2.trans_le
          (hdiv.le.trans (Nat.mul_le_mul_left (L + 1) hq_ge))
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hq_prime.pos).2 (by linarith))
      exact Finset.mem_Icc.2 ⟨hmq1, hmqL⟩
    · intro m₁ hm₁ m₂ hm₂ h_eq
      dsimp only at h_eq
      have hm₁' := (Finset.mem_filter.1 (Finset.mem_coe.1 hm₁)).2
      have hm₂' := (Finset.mem_filter.1 (Finset.mem_coe.1 hm₂)).2
      rw [← Nat.mul_div_cancel' hm₁', ← Nat.mul_div_cancel' hm₂', h_eq]
  have hfac_L : ∑ c ∈ Finset.Icc 1 L, c.factorization p = (L !).factorization p := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, ← Finset.prod_Ico_id_eq_factorial,
      factorization_prod_apply fun c hc ↦ by have hc1 := (Finset.mem_Ico.1 hc).1; omega]
  have hL_div := Nat.factorization_factorial_le_div_pred hp L
  exact (hsum_div.trans_le hle_Icc).trans ((hfac_L ▸ hL_div).trans (Nat.div_le_self L (p - 1)))

private lemma sum_Ico_sdiff_initialSmoothSet_factorization_le {n M L p : ℕ}
    (hM : 2 ≤ M) (hn2 : n < (n / L) ^ 2) (hp : p.Prime) (hpL : p ≤ L) :
    ∑ m ∈ Finset.Ico (n - n / M) n \ factorialFactorizationInitialSmoothSet n M L,
        m.factorization p ≤
      L * Nat.primeCounting n := by
  let Q := (Nat.primesLE n).filter (n / L ≤ ·)
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn2)
  have hdiv2 : n / M ≤ n / 2 := Nat.div_le_div_left hM zero_lt_two
  have hlt2 : n / 2 < n := Nat.div_lt_self hn1 one_lt_two
  have hL_lt : L < n / L := Nat.lt_div_of_lt_div_sq hn2
  have hdiv : n < (L + 1) * (n / L) := Nat.lt_add_one_mul_div_of_lt_div hL_lt
  have hsub : Finset.Ico (n - n / M) n \ factorialFactorizationInitialSmoothSet n M L ⊆
      Q.biUnion fun q ↦ (Finset.Ico 1 n).filter (q ∣ ·) := by
    intro m hm
    rw [Finset.mem_sdiff, Finset.mem_Ico] at hm
    have hm1 : 1 ≤ m := by omega
    have hnot : m ∉ Nat.smoothNumbers (n / L) := fun h ↦
      hm.2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 hm.1, h⟩)
    rw [Nat.mem_smoothNumbers'] at hnot
    push Not at hnot
    obtain ⟨q, hq, hqm, hq_ge⟩ := hnot
    refine Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨?_, hq⟩, hq_ge⟩,
      Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hm1, hm.1.2⟩, hqm⟩⟩
    exact (Nat.le_of_dvd hm1 hqm).trans hm.1.2.le
  calc
    ∑ m ∈ Finset.Ico (n - n / M) n \ factorialFactorizationInitialSmoothSet n M L, m.factorization p
      ≤ ∑ m ∈ Q.biUnion (fun q ↦ (Finset.Ico 1 n).filter (q ∣ ·)), m.factorization p :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ q ∈ Q, ∑ m ∈ (Finset.Ico 1 n).filter (q ∣ ·), m.factorization p :=
        Finset.sum_biUnion_le fun _ _ ↦ Nat.zero_le _
    _ ≤ ∑ _ ∈ Q, L := Finset.sum_le_sum fun q hq ↦
        sum_Ico_filter_dvd_factorization_le hL_lt hdiv hp hpL (Finset.mem_filter.1 hq).1
          (Finset.mem_filter.1 hq).2
    _ = L * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ L * Nat.primeCounting n := by
        gcongr
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (Nat.primesLE_card_eq_primeCounting n)

/-- For primes `p ≤ L`, `-(M * log n / log 2 + M * L * π(n)) ≤ balance_p`. -/
theorem neg_le_factorialFactorizationBalance_factorialFactorizationInitial_of_le {n M L p : ℕ}
    (hM : 2 ≤ M) (hn2 : n < (n / L) ^ 2) (hp : p.Prime) (hpL : p ≤ L) :
    -(M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) ≤
      (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn2)
  have hsplit : ∑ m ∈ Finset.Ico (n - n / M) n, m.factorization p =
      ∑ m ∈ factorialFactorizationInitialSmoothSet n M L, m.factorization p +
        ∑ m ∈ Finset.Ico (n - n / M) n \ factorialFactorizationInitialSmoothSet n M L,
          m.factorization p := by
    rw [factorialFactorizationInitialSmoothSet_def, ← Finset.sum_sdiff (Finset.filter_subset
      (· ∈ Nat.smoothNumbers (n / L)) (Finset.Ico (n - n / M) n)), add_comm]
  have hsdiff := sum_Ico_sdiff_initialSmoothSet_factorization_le hM hn2 hp hpL
  have hdn := (mul_sum_Ico_factorization_bounds hM hn1 hp).2
  have hbal_ge : -((M * Nat.log p n + M * (L * Nat.primeCounting n) : ℕ) : ℤ) ≤
      factorialFactorizationBalance n (factorialFactorizationInitial n M L) p := by
    rw [factorialFactorizationBalance_eq_sub, initialSmoothSet_prod_factorization]
    have := Nat.mul_le_mul_left M hsdiff
    rw [hsplit, mul_add] at hdn
    omega
  have hlog : (Nat.log p n : ℝ) ≤ Real.log n / Real.log 2 :=
    (Nat.cast_le.mpr (Nat.log_anti_left one_lt_two hp.two_le)).trans
      (by simpa [Real.logb] using Real.natLog_le_logb n 2)
  calc
    -(M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ))
      ≤ -((M * Nat.log p n + M * (L * Nat.primeCounting n) : ℕ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg M)
        linarith
    _ ≤ (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) := by
        exact_mod_cast hbal_ge

/-! ### Initial score bound and `o(n)` score existence -/

private lemma sum_penalty_le_of_div_le {n M L : ℕ} (hn2 : n < (n / L) ^ 2) :
    ∑ p ∈ (Nat.primesLE n).filter (n / L ≤ ·),
        factorialFactorizationPrimePenalty n L p
          (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) ≤
      (Nat.primeCounting n : ℝ) * ((L + 1) * Real.log (L + 1)) := by
  have hL_lt : L < n / L := Nat.lt_div_of_lt_div_sq hn2
  have hdiv : n < (L + 1) * (n / L) := Nat.lt_add_one_mul_div_of_lt_div hL_lt
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn2)
  have hterm (p : ℕ) (hp : p ∈ (Nat.primesLE n).filter (n / L ≤ ·)) :
      factorialFactorizationPrimePenalty n L p
          (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) ≤
        (L + 1) * Real.log (L + 1) := by
    have hp_mem := Finset.mem_filter.1 hp
    have hp_prime := Nat.prime_of_mem_primesLE hp_mem.1
    have hpL : L < p := hL_lt.trans_le hp_mem.2
    have hbal := factorialFactorizationBalance_factorialFactorizationInitial_of_div_le
      (M := M) hn2 hp_prime hp_mem.2
    rw [hbal]
    have hlogL1 : 0 ≤ Real.log ((L : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 L)
    rcases eq_or_ne (n / p) 0 with h0 | hpos
    · simp only [h0, CharP.cast_eq_zero, neg_zero, factorialFactorizationPrimePenalty_zero]
      exact mul_nonneg (by positivity) hlogL1
    · have hnp_pos : 0 < n / p := Nat.pos_of_ne_zero hpos
      rw [factorialFactorizationPrimePenalty_of_neg_of_gt (by omega) hpL,
        Int.cast_neg, neg_neg, Int.cast_natCast]
      have hdiv_le : (n : ℝ) / p ≤ L + 1 := by
        rw [div_le_iff₀ (by exact_mod_cast hp_prime.pos)]
        exact_mod_cast (hdiv.le.trans (Nat.mul_le_mul_left (L + 1) hp_mem.2))
      have hnp_le : ((n / p : ℕ) : ℝ) ≤ L + 1 :=
        ((Nat.cast_div_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p)).trans hdiv_le
      have hlog_le : Real.log ((n : ℝ) / p) ≤ Real.log (L + 1) :=
        Real.log_le_log (_root_.div_pos (by exact_mod_cast hn0) (by exact_mod_cast hp_prime.pos))
          hdiv_le
      have hlog0 : 0 ≤ Real.log ((n : ℝ) / p) :=
        Real.log_nonneg ((one_le_div (by exact_mod_cast hp_prime.pos)).2
          (by exact_mod_cast Nat.le_of_mem_primesLE hp_mem.1))
      exact mul_le_mul hnp_le hlog_le hlog0 (by positivity)
  calc
    _ ≤ ∑ _ ∈ (Nat.primesLE n).filter (n / L ≤ ·), ((L + 1 : ℝ) * Real.log (L + 1)) :=
      Finset.sum_le_sum hterm
    _ = ((Nat.primesLE n).filter (n / L ≤ ·)).card * ((L + 1 : ℝ) * Real.log (L + 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.primeCounting n : ℝ) * ((L + 1) * Real.log (L + 1)) := by
      have hcard : #((Nat.primesLE n).filter (n / L ≤ ·)) ≤ Nat.primeCounting n :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (Nat.primesLE_card_eq_primeCounting n)
      have hlogL1 : 0 ≤ Real.log ((L : ℝ) + 1) :=
        Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 L)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) hlogL1)

private lemma penalty_le_of_lt_sq_lt_div {n M L p : ℕ} (hM : 2 ≤ M)
    (hp : p ∈ (Nat.primesLE n).filter (fun p ↦ n < p ^ 2 ∧ p < n / L)) :
    factorialFactorizationPrimePenalty n L p
        (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) ≤
      M * Real.log n := by
  have hp_mem := Finset.mem_filter.1 hp
  have hp_prime := Nat.prime_of_mem_primesLE hp_mem.1
  have hpn := Nat.le_of_mem_primesLE hp_mem.1
  have hn1 : 1 ≤ n := hp_prime.one_le.trans hpn
  have hup := factorialFactorizationBalance_factorialFactorizationInitial_le_of_lt_sq
    (L := L) hM hp_prime hp_mem.2.1
  have hdn := neg_le_factorialFactorizationBalance_factorialFactorizationInitial_of_lt_sq
    (L := L) hM hp_prime hp_mem.2.1 hp_mem.2.2
  rw [factorialFactorizationPrimePenalty_def]
  split_ifs with hb hpL
  · have h1 : (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) ≤ M :=
      by exact_mod_cast hup
    have h2 : Real.log p ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hpn)
    exact mul_le_mul h1 h2 (Real.log_natCast_nonneg p) (by positivity)
  · have h1 : (-factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) ≤ M :=
      by exact_mod_cast (by
        omega : -factorialFactorizationBalance n (factorialFactorizationInitial n M L) p ≤ M)
    have hLn : L ≤ n := by
      rcases eq_or_ne L 0 with rfl | _
      · exact Nat.zero_le n
      · have : 1 ≤ n / L := (hp_prime.one_lt.trans hp_mem.2.2).le
        have := Nat.mul_div_le n L
        nlinarith
    have h2 : Real.log L ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos L with rfl | hL0
      · simp [Real.log_natCast_nonneg n]
      · exact Real.log_le_log (by exact_mod_cast hL0) (by exact_mod_cast hLn)
    exact mul_le_mul h1 h2 (Real.log_natCast_nonneg L) (by positivity)
  · have h1 : (-factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) ≤ M :=
      by exact_mod_cast (by
        omega : -factorialFactorizationBalance n (factorialFactorizationInitial n M L) p ≤ M)
    have h2 : Real.log ((n : ℝ) / p) ≤ Real.log n :=
      Real.log_le_log (_root_.div_pos (by exact_mod_cast hn1) (by exact_mod_cast hp_prime.pos))
        (_root_.div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hp_prime.one_le))
    have hlog0 : 0 ≤ Real.log ((n : ℝ) / p) :=
      Real.log_nonneg ((one_le_div (by exact_mod_cast hp_prime.pos)).2 (by exact_mod_cast hpn))
    exact mul_le_mul h1 h2 hlog0 (by positivity)

private lemma sum_penalty_le_of_lt_sq_lt_div {n M L : ℕ} (hM : 2 ≤ M) :
    ∑ p ∈ (Nat.primesLE n).filter (fun p ↦ n < p ^ 2 ∧ p < n / L),
        factorialFactorizationPrimePenalty n L p
          (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) ≤
      (Nat.primeCounting (n / L) : ℝ) * (M * Real.log n) := by
  have hsub : (Nat.primesLE n).filter (fun p ↦ n < p ^ 2 ∧ p < n / L) ⊆ Nat.primesLE (n / L) := by
    intro p hp
    have hp_mem := Finset.mem_filter.1 hp
    exact Nat.mem_primesLE.2 ⟨hp_mem.2.2.le, Nat.prime_of_mem_primesLE hp_mem.1⟩
  calc
    _ ≤ ∑ _ ∈ (Nat.primesLE n).filter (fun p ↦ n < p ^ 2 ∧ p < n / L), (M * Real.log n) :=
      Finset.sum_le_sum fun p hp ↦ penalty_le_of_lt_sq_lt_div hM hp
    _ = #((Nat.primesLE n).filter (fun p ↦ n < p ^ 2 ∧ p < n / L)) * (M * Real.log n) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.primeCounting (n / L) : ℝ) * (M * Real.log n) := by
      have hcard := (Finset.card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting (n / L))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg (Nat.cast_nonneg M) (Real.log_natCast_nonneg n))

private lemma penalty_le_of_sq_le_neg {n M L p : ℕ} (hM : 2 ≤ M) (hn2 : n < (n / L) ^ 2)
    (hp : p.Prime) (hpn : p ≤ n) (hp_lt : p < n / L)
    (hb : ¬0 ≤ factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) :
    factorialFactorizationPrimePenalty n L p
        (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) ≤
      M * (Real.log n) ^ 2 / Real.log 2 +
        if p ≤ L then (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) *
          Real.log L else 0 := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn2)
  rw [factorialFactorizationPrimePenalty_def]
  by_cases hpL : p ≤ L <;> simp only [hb, hpL, ↓reduceIte]
  · have hdn := neg_le_factorialFactorizationBalance_factorialFactorizationInitial_of_le
      hM hn2 hp hpL
    have hneg : (-factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) ≤
        M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.log_natCast_nonneg L)
    have hnonneg : 0 ≤ (M : ℝ) * (Real.log n) ^ 2 / Real.log 2 := by positivity
    linarith
  · have hdn := neg_le_factorialFactorizationBalance_factorialFactorizationInitial_of_gt
      hM hn2 hp (not_le.1 hpL) hp_lt
    have hneg : (-factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) ≤
        M * (Real.log n / Real.log 2) := by linarith
    have h1 : Real.log ((n : ℝ) / p) ≤ Real.log n := Real.log_le_log
      (_root_.div_pos (by exact_mod_cast hn1) (by exact_mod_cast hp.pos))
      (_root_.div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hp.one_le))
    have hlog0 : 0 ≤ Real.log ((n : ℝ) / p) :=
      Real.log_nonneg ((one_le_div (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hpn))
    have hmul := mul_le_mul hneg h1 hlog0 (by positivity)
    have hsq : (M : ℝ) * (Real.log n / Real.log 2) * Real.log n =
        M * (Real.log n) ^ 2 / Real.log 2 := by ring
    linarith

private lemma penalty_le_of_sq_le {n M L p : ℕ} (hM : 2 ≤ M) (hn2 : n < (n / L) ^ 2)
    (hp : p ∈ (Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)) :
    factorialFactorizationPrimePenalty n L p
        (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) ≤
      M * (Real.log n) ^ 2 / Real.log 2 +
        if p ≤ L then (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) *
          Real.log L else 0 := by
  have hp_mem := Finset.mem_filter.1 hp
  have hp_prime := Nat.prime_of_mem_primesLE hp_mem.1
  have hpn := Nat.le_of_mem_primesLE hp_mem.1
  have hp_lt : p < n / L := by by_contra! h; have := Nat.pow_le_pow_left h 2; omega
  by_cases hb : 0 ≤ factorialFactorizationBalance n (factorialFactorizationInitial n M L) p
  · rw [factorialFactorizationPrimePenalty_of_nonneg hb]
    have hup := factorialFactorizationBalance_factorialFactorizationInitial_le
      (n := n) (L := L) hM hp_prime
    have h1 : Real.log p ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hpn)
    have h2 : (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p : ℝ) *
          Real.log p ≤
        M * (Real.log n / Real.log 2) * Real.log n :=
      mul_le_mul hup h1 (Real.log_natCast_nonneg p) (by positivity)
    have hsq : (M : ℝ) * (Real.log n / Real.log 2) * Real.log n =
        M * (Real.log n) ^ 2 / Real.log 2 := by ring
    have hnonneg : 0 ≤ (if p ≤ L then
        (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) * Real.log L
        else 0) := by
      have := Real.log_natCast_nonneg n; have := Real.log_natCast_nonneg L; split_ifs <;> positivity
    linarith
  · exact penalty_le_of_sq_le_neg hM hn2 hp_prime hpn hp_lt hb

private lemma sum_penalty_le_of_sq_le {n M L : ℕ} (hM : 2 ≤ M) (hn2 : n < (n / L) ^ 2) :
    ∑ p ∈ (Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n),
        factorialFactorizationPrimePenalty n L p
          (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) ≤
      Real.sqrt n * (M * (Real.log n) ^ 2 / Real.log 2) +
        L * (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) * Real.log L := by
  have hcard1 : #((Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)) ≤ Nat.sqrt n := by
    calc
      #((Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)) ≤ #(Finset.Icc 1 (Nat.sqrt n)) :=
        Finset.card_le_card fun p hp ↦ Finset.mem_Icc.2
          ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.1 hp).1).one_le,
            Nat.le_sqrt.2 (by simpa [pow_two] using (Finset.mem_filter.1 hp).2)⟩
      _ = Nat.sqrt n := by simp
  have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hcard2 : #(((Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)).filter (· ≤ L)) ≤ L := by
    calc
      _ ≤ #(Finset.Icc 1 L) := Finset.card_le_card fun p hp ↦ by
        have hp' := Finset.mem_filter.1 hp
        exact Finset.mem_Icc.2
          ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.1 hp'.1).1).one_le, hp'.2⟩
      _ = L := by simp
  calc
    _ ≤ ∑ p ∈ (Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n),
        (M * (Real.log n) ^ 2 / Real.log 2 +
          if p ≤ L then (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) *
            Real.log L else 0) :=
        Finset.sum_le_sum fun p hp ↦ penalty_le_of_sq_le hM hn2 hp
    _ = #((Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)) * (M * (Real.log n) ^ 2 / Real.log 2) +
        #(((Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)).filter (· ≤ L)) *
          ((M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) * Real.log L) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt n * (M * (Real.log n) ^ 2 / Real.log 2) +
        L * (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) * Real.log L := by
        have hC : 0 ≤ (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) *
            Real.log L := by positivity
        have hcard1R : (#((Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)) : ℝ) ≤ Real.sqrt n :=
          (by exact_mod_cast hcard1 :
            (#((Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)) : ℝ) ≤ Nat.sqrt n).trans hsqrt
        have hcard2R : (#(((Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)).filter (· ≤ L)) : ℝ) ≤
            L := by exact_mod_cast hcard2
        rw [mul_assoc (L : ℝ)]
        exact _root_.add_le_add (_root_.mul_le_mul_of_nonneg_right hcard1R (by positivity))
          (_root_.mul_le_mul_of_nonneg_right hcard2R hC)

/-- Explicit upper bound on `factorialFactorizationScore n L (factorialFactorizationInitial n M L)`
for `2 ≤ M` and `n < (n / L) ^ 2`. -/
theorem factorialFactorizationScore_factorialFactorizationInitial_le {n M L : ℕ}
    (hM : 2 ≤ M) (hn2 : n < (n / L) ^ 2) :
    factorialFactorizationScore n L (factorialFactorizationInitial n M L) ≤
      n * Real.log (1 / (1 - 1 / (M : ℝ))) + Real.log n +
        (Nat.primeCounting (n / L) : ℝ) * (M * Real.log n) +
        Real.sqrt n * (M * (Real.log n) ^ 2 / Real.log 2) +
        L * (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) * Real.log L +
        (Nat.primeCounting n : ℝ) * ((L + 1) * Real.log (L + 1)) := by
  have hwaste := factorialFactorizationWaste_factorialFactorizationInitial_le (n := n) (L := L) hM
  have himb : (if factorialFactorizationImbalance n (factorialFactorizationInitial n M L) ≠ 0 then
      Real.log n else 0) ≤ Real.log n := by
    split_ifs <;> simp [Real.log_natCast_nonneg n]
  let S₁ := (Nat.primesLE n).filter (fun p ↦ p ^ 2 ≤ n)
  let S₂ := (Nat.primesLE n).filter (fun p ↦ n < p ^ 2 ∧ p < n / L)
  let S₃ := (Nat.primesLE n).filter (n / L ≤ ·)
  have hpart : Nat.primesLE n = (S₁ ∪ S₂) ∪ S₃ := by
    ext p; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
    constructor <;> intro h
    · by_cases h1 : p ^ 2 ≤ n
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · by_cases h2 : p < n / L
        · exact Or.inl (Or.inr ⟨h, Nat.lt_of_not_ge h1, h2⟩)
        · exact Or.inr ⟨h, Nat.le_of_not_gt h2⟩
    · rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ Nat.not_lt.2 h1 h2.1
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
    refine Finset.disjoint_left.2 fun p hp hp3 ↦ ?_
    have hp3' := (Finset.mem_filter.1 hp3).2
    rcases Finset.mem_union.1 hp with hp1 | hp2
    · have hpow := Nat.pow_le_pow_left hp3' 2
      have hp1' := (Finset.mem_filter.1 hp1).2
      omega
    · have := (Finset.mem_filter.1 hp2).2.2; omega
  have hsum_eq : ∑ p ∈ Nat.primesLE n, factorialFactorizationPrimePenalty n L p
        (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p) =
      (∑ p ∈ S₁, factorialFactorizationPrimePenalty n L p
        (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p)) +
      (∑ p ∈ S₂, factorialFactorizationPrimePenalty n L p
        (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p)) +
      (∑ p ∈ S₃, factorialFactorizationPrimePenalty n L p
        (factorialFactorizationBalance n (factorialFactorizationInitial n M L) p)) := by
    rw [hpart, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  have h1 := sum_penalty_le_of_sq_le (n := n) (M := M) (L := L) hM hn2
  have h2 := sum_penalty_le_of_lt_sq_lt_div (n := n) (M := M) (L := L) hM
  have h3 := sum_penalty_le_of_div_le (n := n) (M := M) (L := L) hn2
  rw [factorialFactorizationScore_def, hsum_eq]; linarith

private lemma remainder_terms_isLittleO_id (M L : ℕ) :
    (fun n : ℕ ↦ Real.log n + Real.sqrt n * (M * (Real.log n) ^ 2 / Real.log 2) +
        L * (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) * Real.log L +
        (Nat.primeCounting n : ℝ) * ((L + 1) * Real.log (L + 1))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have h1 : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hsqrt : (fun n : ℕ ↦ Real.sqrt n * (Real.log n) ^ 2) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using
      (TauCeti.Real.isLittleO_rpow_mul_log_pow_rpow_atTop
        (show (1 / 2 : ℝ) < 1 by norm_num) 2).comp_tendsto tendsto_natCast_atTop_atTop
  have h2 : (fun n : ℕ ↦ Real.sqrt n * (M * (Real.log n) ^ 2 / Real.log 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
    have : (fun n : ℕ ↦ Real.sqrt n * (M * (Real.log n) ^ 2 / Real.log 2)) =
        fun n : ℕ ↦ ((M : ℝ) / Real.log 2) * (Real.sqrt n * (Real.log n) ^ 2) := by
      ext n; ring
    rw [this]
    exact hsqrt.const_mul_left _
  have h3 : (fun n : ℕ ↦ L * (M * (Real.log n / Real.log 2) +
      M * L * (Nat.primeCounting n : ℝ)) * Real.log L) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    have h3a : (fun n : ℕ ↦ ((L : ℝ) * M * Real.log L / Real.log 2) * Real.log n) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := h1.const_mul_left _
    have h3b : (fun n : ℕ ↦ ((L : ℝ) * M * L * Real.log L) * (Nat.primeCounting n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := Nat.primeCounting_isLittleO_id.const_mul_left _
    exact (h3a.add h3b).congr'
      (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have h4 : (fun n : ℕ ↦ (Nat.primeCounting n : ℝ) * ((L + 1) * Real.log (L + 1))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
    (Nat.primeCounting_isLittleO_id.const_mul_left ((L + 1 : ℝ) * Real.log (L + 1))).congr'
      (Eventually.of_forall fun _ ↦ mul_comm _ _) (Eventually.of_forall fun _ ↦ rfl)
  exact ((h1.add h2).add h3).add h4

private lemma exists_nat_log_one_sub_inv_le {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 2 ≤ M ∧ Real.log (1 / (1 - 1 / (M : ℝ))) ≤ ε := by
  let M : ℕ := max 2 (⌈1 / ε⌉₊ + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_ge : 1 / ε + 1 ≤ M := by
    have h1 : 1 / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil (1 / ε)
    have h2 : (⌈1 / ε⌉₊ + 1 : ℝ) ≤ M := by exact_mod_cast le_max_right 2 (⌈1 / ε⌉₊ + 1)
    linarith
  have hM0 : (0 : ℝ) < M := by positivity
  have h1M : 0 < 1 - 1 / (M : ℝ) := one_sub_inv_pos hM2
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.2 h1M)
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith
  have hsub : 1 / (1 - 1 / (M : ℝ)) - 1 = 1 / ((M : ℝ) - 1) := by
    field_simp [hM0.ne', hM1.ne']
    ring
  have hle : 1 / ((M : ℝ) - 1) ≤ ε := by
    rw [div_le_iff₀ hM1]
    have h1 : 1 / ε ≤ (M : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith [mul_comm ε ((M : ℝ) - 1)]
  exact ⟨M, hM2, by linarith⟩

private lemma primeCounting_div_mul_log_le {n M L : ℕ} {ε : ℝ} (hL : 0 < L)
    (hn2 : n < (n / L) ^ 2) (hdiv2 : 2 ≤ n / L)
    (hmid : 2 * (2 * Real.log 4 + 2) * M / L ≤ ε) :
    (Nat.primeCounting (n / L) : ℝ) * (M * Real.log n) ≤ ε * n := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn2)
  have hpi := TauCeti.primeCounting_floor_le (x := ((n / L : ℕ) : ℝ)) (by exact_mod_cast hdiv2)
  rw [Nat.floor_natCast] at hpi
  have hlog_div_pos : 0 < Real.log ((n / L : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n / L))
  have hlog_n_le : Real.log n ≤ 2 * Real.log ((n / L : ℕ) : ℝ) := by
    have hsq : (n : ℝ) ≤ ((n / L : ℕ) : ℝ) ^ 2 := by exact_mod_cast hn2.le
    have hlp := Real.log_le_log (by exact_mod_cast hn0) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at hlp
  have hdiv_le_R : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / L :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < L)).2 (by exact_mod_cast Nat.div_mul_le_self n L)
  calc
    (Nat.primeCounting (n / L) : ℝ) * (M * Real.log n)
      ≤ ((2 * Real.log 4 + 2) * ((n / L : ℕ) : ℝ) / Real.log ((n / L : ℕ) : ℝ)) *
          (M * (2 * Real.log ((n / L : ℕ) : ℝ))) :=
        mul_le_mul hpi (mul_le_mul_of_nonneg_left hlog_n_le (Nat.cast_nonneg M))
          (by positivity) (by positivity)
    _ = (2 * (2 * Real.log 4 + 2) * M) * ((n / L : ℕ) : ℝ) := by
        field_simp [hlog_div_pos.ne']
    _ ≤ (2 * (2 * Real.log 4 + 2) * M) * ((n : ℝ) / L) :=
        mul_le_mul_of_nonneg_left hdiv_le_R (by positivity)
    _ = (2 * (2 * Real.log 4 + 2) * M / L) * n := by ring
    _ ≤ ε * n := mul_le_mul_of_nonneg_right hmid (Nat.cast_nonneg n)

/-- For every `ε > 0` and all sufficiently large `n`, there exist a cutoff `L` and an approximate
factorization `A` of `n!` into `[1, n]` with `factorialFactorizationScore n L A ≤ ε * n`. -/
theorem exists_factorialFactorizationScore_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, ∃ A : Multiset ℕ, (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) ∧
      factorialFactorizationScore n L A ≤ ε * n := by
  obtain ⟨M, hM2, hwaste_c⟩ := exists_nat_log_one_sub_inv_le (show 0 < ε / 5 by positivity)
  let K : ℝ := 2 * (2 * Real.log 4 + 2) * M
  let L : ℕ := max 2 (⌈5 * K / ε⌉₊ + 1)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hmid_c : K / L ≤ ε / 5 := by
    have hL_ge : 5 * K / ε ≤ L := (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_add_right ⌈5 * K / ε⌉₊ 1).trans (le_max_right 2 _))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < L)]
    calc
      K = (5 * K / ε) * (ε / 5) := by field_simp
      _ ≤ L * (ε / 5) := mul_le_mul_of_nonneg_right hL_ge (by positivity)
      _ = ε / 5 * L := mul_comm _ _
  have hev_rem := (Asymptotics.isLittleO_iff.1 (remainder_terms_isLittleO_id M L))
    (show 0 < 3 * ε / 5 by positivity)
  filter_upwards [eventually_ge_atTop (4 * L ^ 2), hev_rem] with n hn4 hrem
  have hn2_lt : n < (n / L) ^ 2 := by
    have hmod := Nat.div_add_mod n L
    have hlt := Nat.mod_lt n (by omega : 0 < L)
    have hdiv_ge : 4 * L ≤ n / L := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    nlinarith
  have hdiv_ge2 : 2 ≤ n / L := by
    have : 4 * L ≤ n / L := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    omega
  have hpi_div := primeCounting_div_mul_log_le (by omega : 0 < L) hn2_lt hdiv_ge2 hmid_c
  have hscore := factorialFactorizationScore_factorialFactorizationInitial_le
    (n := n) (M := M) (L := L) hM2 hn2_lt
  have hrem' : Real.log n + Real.sqrt n * (M * (Real.log n) ^ 2 / Real.log 2) +
      L * (M * (Real.log n / Real.log 2) + M * L * (Nat.primeCounting n : ℝ)) * Real.log L +
      (Nat.primeCounting n : ℝ) * ((L + 1) * Real.log (L + 1)) ≤ 3 * ε / 5 * n := by
    have h1 := (le_abs_self _).trans hrem
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg n)] at h1
  refine ⟨L, factorialFactorizationInitial n M L,
    mem_factorialFactorizationInitial_bounds n M L, ?_⟩
  have h1 : n * Real.log (1 / (1 - 1 / (M : ℝ))) ≤ ε / 5 * n :=
    (mul_comm (n : ℝ) _).le.trans (mul_le_mul_of_nonneg_right hwaste_c (Nat.cast_nonneg n))
  linarith

/-! ### Main asymptotics -/

private lemma log_add_one_isLittleO_id :
    (fun n : ℕ ↦ Real.log (n : ℝ) + 1) =o[atTop] fun n : ℕ ↦ (n : ℝ) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).add
    (Asymptotics.isLittleO_const_left.2
      (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)))

/-- **Factors of `n!` at most `n`.** The least number of factors at most `n` whose product is `n!`
is `n - n / log n + o(n / log n)`. -/
theorem factorialFactorCount_self_sub_isLittleO :
    (fun n : ℕ ↦ (factorialFactorCount n n : ℝ) - (n - n / Real.log n))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) / Real.log n := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hev_score := exists_factorialFactorizationScore_le_mul (show 0 < ε / 2 by positivity)
  have hev_log : ∀ᶠ n : ℕ in atTop, Real.log n + 1 ≤ (ε / 2) * n := by
    filter_upwards [(Asymptotics.isLittleO_iff.1 log_add_one_isLittleO_id)
      (show 0 < ε / 2 by positivity), eventually_ge_atTop 1] with n hn _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
    exact hn
  filter_upwards [eventually_ge_atTop 2, hev_score, hev_log] with n hn2 ⟨L, A, hA, hscore⟩ hlog1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlo : (0 : ℝ) ≤ (factorialFactorCount n n : ℝ) - (n - n / Real.log n) :=
    sub_nonneg.2 (sub_div_log_le_factorialFactorCount_self (by omega))
  have hfac_le : Real.log (n !) ≤ n * Real.log n - n + Real.log n + 1 := by
    rw [← Real.sum_log_eq_log_factorial]
    simpa [Nat.floor_natCast] using Real.sum_log_le (x := (n : ℝ))
      (by exact_mod_cast (by omega : 1 ≤ n))
  have hmul_le := factorialFactorCount_mul_log_le_add_score (L := L) hA
  have hup_mul : ((factorialFactorCount n n : ℝ) - (n - n / Real.log n)) * Real.log n ≤
      ε * n := by
    calc
      ((factorialFactorCount n n : ℝ) - (n - n / Real.log n)) * Real.log n
        = (factorialFactorCount n n : ℝ) * Real.log n - n * Real.log n + n := by
          field_simp [hlog_pos.ne']
          ring
      _ ≤ (Real.log (n !) + factorialFactorizationScore n L A) - n * Real.log n + n := by linarith
      _ ≤ (n * Real.log n - n + Real.log n + 1 + (ε / 2) * n) - n * Real.log n + n := by linarith
      _ = (Real.log n + 1) + (ε / 2) * n := by ring
      _ ≤ (ε / 2) * n + (ε / 2) * n := by linarith
      _ = ε * n := by ring
  have hup : (factorialFactorCount n n : ℝ) - (n - n / Real.log n) ≤ ε * (n / Real.log n) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hlog_pos).2 hup_mul
  rw [Real.norm_of_nonneg hlo, Real.norm_of_nonneg (_root_.div_nonneg hn_pos.le hlog_pos.le)]
  exact hup

/-- **Erdős problem 392.** The least number of factors at most `n ^ 2` whose product is `n!` is
`n / 2 - n / (2 log n) + o(n / log n)`. -/
theorem factorialFactorCount_sq_sub_isLittleO :
    (fun n : ℕ ↦ (factorialFactorCount (n ^ 2) n : ℝ) - (n / 2 - n / (2 * Real.log n)))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) / Real.log n := by
  have h1 : (fun n : ℕ ↦ ((factorialFactorCount n n : ℝ) - (n - n / Real.log n)) / 2)
      =o[atTop] fun n : ℕ ↦ (n : ℝ) / Real.log n :=
    (factorialFactorCount_self_sub_isLittleO.const_mul_left (1 / 2)).congr'
      (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have h2 : (fun _ : ℕ ↦ (1 / 2 : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) / Real.log n :=
    (TauCeti.Real.isLittleO_const_div_log (1 / 2)).comp_tendsto tendsto_natCast_atTop_atTop
  have hsum := h1.add h2
  rw [Asymptotics.isLittleO_iff] at hsum ⊢
  intro ε hε
  filter_upwards [eventually_ge_atTop 2, hsum hε] with n hn2 hbound
  have hlo : (0 : ℝ) ≤ (factorialFactorCount (n ^ 2) n : ℝ) - (n / 2 - n / (2 * Real.log n)) :=
    sub_nonneg.2 (div_two_sub_div_log_le_factorialFactorCount_sq (by omega))
  have hsq_le : (factorialFactorCount (n ^ 2) n : ℝ) ≤
      ((factorialFactorCount n n : ℝ) + 1) / 2 := by
    have hnat := factorialFactorCount_sq_le (B := n) (n := n) fun _ _ h ↦ h
    have hnatR : (factorialFactorCount (n ^ 2) n : ℝ) ≤
        ((factorialFactorCount n n + 1) / 2 : ℕ) := by exact_mod_cast hnat
    exact hnatR.trans (by
      exact_mod_cast Nat.cast_div_le (m := factorialFactorCount n n + 1) (n := 2))
  have hdiv_eq : (n : ℝ) / (2 * Real.log n) = (n / Real.log n) / 2 := by ring
  have hle_sum : (factorialFactorCount (n ^ 2) n : ℝ) - (n / 2 - n / (2 * Real.log n)) ≤
      ((factorialFactorCount n n : ℝ) - (n - n / Real.log n)) / 2 + 1 / 2 := by
    linarith
  rw [Real.norm_of_nonneg hlo]
  exact hle_sum.trans (le_trans (le_abs_self _) hbound)

end Nat
