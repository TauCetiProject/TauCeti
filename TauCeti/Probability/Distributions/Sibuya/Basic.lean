/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import TauCeti.Probability.GeneratingFunction
import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Multichoose
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.RingTheory.Binomial

/-!
# The Sibuya distribution

For `0 < α ≤ 1` the Sibuya law is the probability measure on the positive integers with generating
function `1 - (1 - z) ^ α`. Its mass at `k ≥ 1` is the negative of the coefficient of `z ^ k` in
`(1 - z) ^ α`, which in terms of multiset coefficients is `-Ring.multichoose (-α) k`; equivalently
it is `α (1 - α) (2 - α) ⋯ (k - 1 - α) / k!`. It is the law of the first success in independent
trials whose `k`-th trial succeeds with probability `α / k`.

The partial sums of the coefficients of `(1 - z) ^ α` are those of `(1 - z) ^ (α - 1)`, so the upper
tail is `P(X > n) = Ring.multichoose (1 - α) n`. For `0 < α < 1` it is of order `n ^ (-α)`, so the
mean is infinite, and these laws are the model example of a heavy-tailed law on the integers:
masses, tail and renewal measure all have closed forms. For `α = 1` the law is the point mass at
`1`.

## Main definitions

* `TauCeti.Probability.sibuyaWeightReal`: the masses.
* `TauCeti.Probability.sibuyaMeasure`: the Sibuya law, as a measure on `ℕ`.

## Main results

* `TauCeti.Probability.sibuyaWeightReal_add_one`: the mass at `k + 1` is
  `α / (k + 1) * Ring.multichoose (1 - α) k`.
* `TauCeti.Probability.isProbabilityMeasure_sibuyaMeasure`: normalization, for `0 < α ≤ 1`.
* `TauCeti.Probability.sibuyaMeasure_real_Ioi`: the upper tail.
* `TauCeti.Probability.pgf_sibuyaMeasure`: the generating function, on `[-1, 1]`.

## References

* M. Sibuya, *Generalized hypergeometric, digamma and trigamma distributions*, Annals of the
  Institute of Statistical Mathematics 31 (1979), 373–390.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

namespace Probability

variable {α : ℝ}

/-- The mass of the Sibuya law of parameter `α` at `k`: zero at `k = 0`, and minus the coefficient
of `z ^ k` in `(1 - z) ^ α` at `k ≥ 1`. -/
def sibuyaWeightReal (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else -Ring.multichoose (-α) k

/-- The Sibuya masses, at every index. -/
theorem sibuyaWeightReal_def (α : ℝ) (k : ℕ) :
    sibuyaWeightReal α k = if k = 0 then 0 else -Ring.multichoose (-α) k :=
  (rfl)

/-- The Sibuya law of parameter `α`, as a measure on `ℕ`. It is a probability measure for
`0 < α ≤ 1`. For `α` outside `[0, 1]` some of the weights are negative, and these are replaced
by `0`. -/
def sibuyaMeasure (α : ℝ) : Measure ℕ :=
  Measure.sum fun k ↦ ENNReal.ofReal (sibuyaWeightReal α k) • Measure.dirac k

/-- The Sibuya law as a weighted sum of Dirac masses. -/
theorem sibuyaMeasure_def (α : ℝ) :
    sibuyaMeasure α = Measure.sum fun k ↦ ENNReal.ofReal (sibuyaWeightReal α k) • Measure.dirac k :=
  (rfl)

/-! ### Masses -/

/-- The Sibuya law puts no mass at zero. -/
@[simp]
theorem sibuyaWeightReal_zero (α : ℝ) : sibuyaWeightReal α 0 = 0 := by
  simp [sibuyaWeightReal]

/-- At a positive integer the Sibuya mass is minus a coefficient of `(1 - z) ^ α`. -/
theorem sibuyaWeightReal_of_ne_zero (α : ℝ) {k : ℕ} (hk : k ≠ 0) :
    sibuyaWeightReal α k = -Ring.multichoose (-α) k := by
  simp [sibuyaWeightReal, hk]

/-- The Sibuya mass at `k + 1` is `α / (k + 1)` times the mass `Ring.multichoose (1 - α) k` of the
integers greater than `k`. -/
theorem sibuyaWeightReal_add_one (α : ℝ) (k : ℕ) :
    sibuyaWeightReal α (k + 1) = α / (k + 1) * Ring.multichoose (1 - α) k := by
  have h := Ring.add_one_nsmul_multichoose_add_one_eq_mul (-α) k
  rw [nsmul_eq_mul, Nat.cast_add_one, neg_add_eq_sub] at h
  rw [sibuyaWeightReal_of_ne_zero α k.succ_ne_zero, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

/-- The Sibuya mass at one is `α`. -/
@[simp]
theorem sibuyaWeightReal_one (α : ℝ) : sibuyaWeightReal α 1 = α := by
  simpa using sibuyaWeightReal_add_one α 0

/-- For `0 ≤ α ≤ 1` the Sibuya masses are nonnegative. -/
theorem sibuyaWeightReal_nonneg (hα : α ∈ Icc 0 1) (k : ℕ) : 0 ≤ sibuyaWeightReal α k := by
  rcases k with _ | k
  · simp
  rw [sibuyaWeightReal_add_one]
  exact mul_nonneg (div_nonneg hα.1 (by positivity))
    (Ring.multichoose_nonneg (sub_nonneg.2 hα.2) k)

/-- For `0 < α < 1` the Sibuya mass is positive exactly at the positive integers. -/
@[simp]
theorem sibuyaWeightReal_pos_iff (hα : α ∈ Ioo 0 1) (k : ℕ) :
    0 < sibuyaWeightReal α k ↔ k ≠ 0 := by
  refine ⟨fun h hk ↦ by simp [hk] at h, fun hk ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one, sibuyaWeightReal_add_one]
  exact mul_pos (div_pos hα.1 (by positivity)) (Ring.multichoose_pos (sub_pos.2 hα.2) k)

/-- The partial sums of the Sibuya masses. -/
theorem sum_range_sibuyaWeightReal (α : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), sibuyaWeightReal α k = 1 - Ring.multichoose (1 - α) n := by
  rw [← neg_add_eq_sub α 1, ← Ring.sum_range_multichoose, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp [sibuyaWeightReal_of_ne_zero]

/-- For `0 ≤ α` the power series with the Sibuya masses as coefficients sums to `1 - (1 - z) ^ α`
on `[-1, 1]`. -/
theorem hasSum_sibuyaWeightReal_mul_pow (hα : 0 ≤ α) {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun k ↦ sibuyaWeightReal α k * z ^ k) (1 - (1 - z) ^ α) := by
  refine ((hasSum_ite_eq 0 (1 : ℝ)).sub
    (hasSum_multichoose_neg_mul_pow_of_abs_le_one hα hz)).congr_fun fun k ↦ ?_
  rw [sibuyaWeightReal_def]
  split_ifs with hk <;> simp [hk]

/-- For `0 < α` the Sibuya masses sum to one. For `α > 1` some of them may be negative. -/
theorem hasSum_sibuyaWeightReal (hα : 0 < α) : HasSum (sibuyaWeightReal α) 1 := by
  simpa [Real.zero_rpow hα.ne'] using hasSum_sibuyaWeightReal_mul_pow hα.le (z := 1) (by simp)

/-- The Sibuya measure is a probability measure for `0 < α ≤ 1`. -/
theorem isProbabilityMeasure_sibuyaMeasure (hα : α ∈ Ioc 0 1) :
    IsProbabilityMeasure (sibuyaMeasure α) :=
  (hasSum_sibuyaWeightReal hα.1).isProbabilityMeasure_sum_dirac
    (sibuyaWeightReal_nonneg ⟨hα.1.le, hα.2⟩)

/-- The singleton masses of the Sibuya measure. -/
@[simp]
theorem sibuyaMeasure_singleton (α : ℝ) (k : ℕ) :
    sibuyaMeasure α {k} = ENNReal.ofReal (sibuyaWeightReal α k) :=
  Measure.sum_smul_dirac_singleton

/-- The real singleton masses of the Sibuya measure, for `0 ≤ α ≤ 1`. -/
theorem sibuyaMeasure_real_singleton (hα : α ∈ Icc 0 1) (k : ℕ) :
    (sibuyaMeasure α).real {k} = sibuyaWeightReal α k := by
  rw [measureReal_def, sibuyaMeasure_singleton,
    ENNReal.toReal_ofReal (sibuyaWeightReal_nonneg hα k)]

/-- For `α = 0` all the masses vanish, so the Sibuya measure is zero. -/
@[simp]
theorem sibuyaMeasure_zero : sibuyaMeasure 0 = 0 := by
  have h (k : ℕ) : sibuyaWeightReal 0 k = 0 := by
    cases k <;> simp [sibuyaWeightReal_add_one]
  simp [sibuyaMeasure_def, h]

/-- The Sibuya law of parameter `1` is the point mass at `1`. -/
@[simp]
theorem sibuyaMeasure_one : sibuyaMeasure 1 = Measure.dirac 1 := by
  have := isProbabilityMeasure_sibuyaMeasure (α := 1) (by simp)
  exact Measure.eq_dirac_of_measure_singleton_eq_one (by simp)

/-! ### Cumulative masses and tails -/

/-- The cumulative mass of the Sibuya law through `n`. -/
theorem sibuyaMeasure_real_Iic (hα : α ∈ Icc 0 1) (n : ℕ) :
    (sibuyaMeasure α).real (Iic n) = 1 - Ring.multichoose (1 - α) n := by
  have hnonneg : ∀ k ∈ Finset.range (n + 1), 0 ≤ sibuyaWeightReal α k :=
    fun k _ ↦ sibuyaWeightReal_nonneg hα k
  rw [← sum_range_sibuyaWeightReal, ← Finset.coe_Iic, ← Nat.range_succ_eq_Iic, measureReal_def,
    ← sum_measure_singleton]
  simp only [sibuyaMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ENNReal.toReal_ofReal (Finset.sum_nonneg hnonneg)]

/-- The upper tail of the Sibuya law: `P(X > n)` is the coefficient of `z ^ n` in
`(1 - z) ^ (α - 1)`. -/
theorem sibuyaMeasure_real_Ioi (hα : α ∈ Ioc 0 1) (n : ℕ) :
    (sibuyaMeasure α).real (Ioi n) = Ring.multichoose (1 - α) n := by
  have := isProbabilityMeasure_sibuyaMeasure hα
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    sibuyaMeasure_real_Iic ⟨hα.1.le, hα.2⟩, sub_sub_cancel]

/-- For `0 < α < 1`, the upper tail of the Sibuya law is
`P(X > n) = Γ(n + 1 - α) / (Γ(1 - α) n!)`. -/
theorem sibuyaMeasure_real_Ioi_eq_Gamma_div (hα : α ∈ Ioo 0 1) (n : ℕ) :
    (sibuyaMeasure α).real (Ioi n) =
      Real.Gamma (n + 1 - α) / (Real.Gamma (1 - α) * n.factorial) := by
  rw [sibuyaMeasure_real_Ioi ⟨hα.1, hα.2.le⟩,
    Real.multichoose_eq_Gamma_div (Real.ne_neg_natCast_of_pos (sub_pos.2 hα.2))]
  ring_nf

/-! ### The generating function -/

/-- The generating function of the Sibuya law is `1 - (1 - z) ^ α` on `[-1, 1]`. -/
theorem pgf_sibuyaMeasure (hα : α ∈ Icc 0 1) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (sibuyaMeasure α) z = 1 - (1 - z) ^ α := by
  rcases hα.1.eq_or_lt with rfl | hα₀
  · simp
  have := isProbabilityMeasure_sibuyaMeasure ⟨hα₀, hα.2⟩
  refine (hasSum_pgf (sibuyaMeasure α) hz).unique
    ((hasSum_sibuyaWeightReal_mul_pow hα.1 hz).congr_fun fun k ↦ ?_)
  rw [sibuyaMeasure_real_singleton hα]

end Probability

end TauCeti
