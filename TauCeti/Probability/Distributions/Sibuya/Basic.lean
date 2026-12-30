/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.Probability.GeneratingFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Binomial

/-!
# The Sibuya distribution

For `0 < α ≤ 1`, the Sibuya law of parameter `α` is the probability measure on `ℕ` with generating
function `1 - (1 - t) ^ α`. It has no mass at `0`, and its mass at `k ≥ 1` is
`α (1 - α) (2 - α) ⋯ (k - 1 - α) / k!`. It is the law of the first success in independent trials
of which the `k`-th succeeds with probability `α / k`: the probability of no success in the first
`k` trials is `(1 - α) (1 - α / 2) ⋯ (1 - α / k)`. For `α = 1` it is the point mass at `1`; for
`α < 1` its tail decays like `k ^ (-α)`, so its mean is infinite.

The masses and tails are written with the generalized binomial coefficients
`Ring.multichoose r k = r (r + 1) ⋯ (r + k - 1) / k!`, which are the Taylor coefficients of
`(1 - t) ^ (-r)`. The mass at `k ≥ 1` is `-Ring.multichoose (-α) k` and the tail is
`P(X > k) = Ring.multichoose (1 - α) k = Γ(1 - α + k) / (k! Γ(1 - α))`.

## Main definitions

* `TauCeti.Probability.sibuyaMeasure`: the Sibuya law, totalized to the zero measure outside
  `0 < α ≤ 1`.

## Main results

* `TauCeti.Probability.isProbabilityMeasure_sibuyaMeasure`: normalization.
* `TauCeti.Probability.sibuyaMeasure_real_singleton`: the point masses, and
  `TauCeti.Probability.sibuyaMeasure_singleton_ne_zero_iff`: for `α < 1` every positive integer is
  charged.
* `TauCeti.Probability.sibuyaMeasure_real_Ioi` and
  `TauCeti.Probability.sibuyaMeasure_real_Ioi_eq_Gamma`: the tail.
* `TauCeti.Probability.pgf_sibuyaMeasure`: the generating function on `[-1, 1]`.

## References

* M. Sibuya, *Generalized hypergeometric, digamma and trigamma distributions*, Ann. Inst. Statist.
  Math. 31 (1979), 373–390.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

namespace Probability

variable {α : ℝ}

/-- The real Sibuya mass at `k`: zero at `k = 0`, and
`-Ring.multichoose (-α) k = α (1 - α) (2 - α) ⋯ (k - 1 - α) / k!` at `k ≥ 1`. -/
def sibuyaWeightReal (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else -Ring.multichoose (-α) k

/-- The Sibuya law with parameter `α`.

For `0 < α ≤ 1` this is the weighted Dirac sum with masses `sibuyaWeightReal α k`, the probability
measure on `ℕ` with generating function `1 - (1 - t) ^ α`; every other parameter gives the zero
measure. -/
def sibuyaMeasure (α : ℝ) : Measure ℕ :=
  if 0 < α ∧ α ≤ 1 then
    Measure.sum (fun k ↦ ENNReal.ofReal (sibuyaWeightReal α k) • Measure.dirac k)
  else 0

/-- For `0 < α ≤ 1`, the Sibuya law is its weighted Dirac sum. -/
theorem sibuyaMeasure_eq_sum_dirac (hα0 : 0 < α) (hα1 : α ≤ 1) :
    sibuyaMeasure α =
      Measure.sum (fun k ↦ ENNReal.ofReal (sibuyaWeightReal α k) • Measure.dirac k) := by
  simp [sibuyaMeasure, hα0, hα1]

/-- Outside the parameter range `0 < α ≤ 1`, the measure is explicitly totalized to zero. -/
@[simp]
theorem sibuyaMeasure_eq_zero_of_invalid (h : ¬(0 < α ∧ α ≤ 1)) : sibuyaMeasure α = 0 := by
  simp [sibuyaMeasure, h]

/-! ### Masses -/

/-- The Sibuya law puts no mass at zero. -/
@[simp]
theorem sibuyaWeightReal_zero (α : ℝ) : sibuyaWeightReal α 0 = 0 := by
  simp [sibuyaWeightReal]

/-- At a positive integer the Sibuya mass is the negative of a coefficient of `(1 - t) ^ α`. -/
theorem sibuyaWeightReal_of_ne_zero (α : ℝ) {k : ℕ} (hk : k ≠ 0) :
    sibuyaWeightReal α k = -Ring.multichoose (-α) k := by
  simp [sibuyaWeightReal, hk]

/-- The Sibuya mass at one is `α`. -/
@[simp]
theorem sibuyaWeightReal_one (α : ℝ) : sibuyaWeightReal α 1 = α := by
  simp [sibuyaWeightReal]

/-- The Sibuya mass at `k + 1` is `α / (k + 1)` times the tail beyond `k`: in independent trials of
which the `j`-th succeeds with probability `α / j`, the first `k` fail and the next succeeds. -/
theorem sibuyaWeightReal_add_one (α : ℝ) (k : ℕ) :
    sibuyaWeightReal α (k + 1) = α / (k + 1) * Ring.multichoose (1 - α) k := by
  have h := Ring.add_one_nsmul_multichoose_add_one_eq_mul (-α) k
  rw [nsmul_eq_mul, Nat.cast_add_one, neg_add_eq_sub] at h
  rw [sibuyaWeightReal_of_ne_zero α k.succ_ne_zero, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

/-- The Sibuya masses are nonnegative for `0 ≤ α ≤ 1`. -/
theorem sibuyaWeightReal_nonneg (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) : 0 ≤ sibuyaWeightReal α k := by
  rcases k with _ | k
  · simp
  rw [sibuyaWeightReal_add_one]
  rcases hα1.eq_or_lt with rfl | hα1
  · rcases k with _ | k <;> simp
  · exact mul_nonneg (by positivity) (Ring.multichoose_pos (sub_pos.2 hα1) k).le

/-- For `0 < α < 1` the Sibuya mass is positive exactly at the positive integers. -/
theorem sibuyaWeightReal_pos_iff (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    0 < sibuyaWeightReal α k ↔ k ≠ 0 := by
  refine ⟨fun h hk ↦ by simp [hk] at h, fun hk ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one, sibuyaWeightReal_add_one]
  exact mul_pos (by positivity) (Ring.multichoose_pos (sub_pos.2 hα1) k)

/-- The generating series of the Sibuya masses sums to `1 - (1 - t) ^ α` for `|t| ≤ 1`. -/
theorem hasSum_sibuyaWeightReal_mul_pow (hα0 : 0 < α) {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (fun k ↦ sibuyaWeightReal α k * t ^ k) (1 - (1 - t) ^ α) := by
  refine ((hasSum_ite_eq 0 1).sub
    (hasSum_multichoose_neg_mul_pow_of_abs_le_one hα0 ht)).congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk <;> simp [sibuyaWeightReal, *]

/-- The cumulative Sibuya masses: `∑_{j ≤ k} P(X = j) = 1 - Ring.multichoose (1 - α) k`. -/
theorem sum_range_sibuyaWeightReal (α : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), sibuyaWeightReal α j = 1 - Ring.multichoose (1 - α) k := by
  rw [← neg_add_eq_sub α 1, ← Ring.sum_range_multichoose, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp [sibuyaWeightReal]

/-- The Sibuya law is a probability measure for `0 < α ≤ 1`. -/
theorem isProbabilityMeasure_sibuyaMeasure (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (sibuyaMeasure α) := by
  rw [sibuyaMeasure_eq_sum_dirac hα0 hα1]
  refine HasSum.isProbabilityMeasure_sum_dirac (sibuyaWeightReal_nonneg hα0.le hα1) ?_
  simpa [hα0.ne'] using hasSum_sibuyaWeightReal_mul_pow hα0 (t := 1) (by simp)

/-- The point masses of the Sibuya law for `0 < α ≤ 1`. -/
@[simp]
theorem sibuyaMeasure_singleton (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    sibuyaMeasure α {k} = ENNReal.ofReal (sibuyaWeightReal α k) := by
  rw [sibuyaMeasure_eq_sum_dirac hα0 hα1]
  exact Measure.sum_smul_dirac_singleton

/-- The real point masses of the Sibuya law for `0 < α ≤ 1`. -/
theorem sibuyaMeasure_real_singleton (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    (sibuyaMeasure α).real {k} = sibuyaWeightReal α k := by
  rw [measureReal_def, sibuyaMeasure_singleton hα0 hα1,
    ENNReal.toReal_ofReal (sibuyaWeightReal_nonneg hα0.le hα1 k)]

/-- Every Sibuya measure, including the totalized zero measure, vanishes at zero. -/
@[simp]
theorem sibuyaMeasure_singleton_zero (α : ℝ) : sibuyaMeasure α {0} = 0 := by
  by_cases h : 0 < α ∧ α ≤ 1
  · simp [sibuyaMeasure_singleton h.1 h.2]
  · simp [h]

/-- For `0 < α < 1` the Sibuya law charges exactly the positive integers. -/
theorem sibuyaMeasure_singleton_ne_zero_iff (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    sibuyaMeasure α {k} ≠ 0 ↔ k ≠ 0 := by
  rw [sibuyaMeasure_singleton hα0 hα1.le, ENNReal.ofReal_ne_zero_iff,
    sibuyaWeightReal_pos_iff hα0 hα1]

/-- At `α = 1` the Sibuya law is the point mass at `1`. -/
@[simp]
theorem sibuyaMeasure_one : sibuyaMeasure 1 = Measure.dirac 1 := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [sibuyaMeasure_singleton one_pos le_rfl]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp [sibuyaWeightReal_add_one]

/-! ### Cumulative masses and tails -/

/-- The cumulative Sibuya mass is `P(X ≤ k) = 1 - Ring.multichoose (1 - α) k`. -/
theorem sibuyaMeasure_real_Iic (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    (sibuyaMeasure α).real (Iic k) = 1 - Ring.multichoose (1 - α) k := by
  have := isProbabilityMeasure_sibuyaMeasure hα0 hα1
  have hIic : (Iic k : Set ℕ) = ↑(Finset.range (k + 1)) := by
    ext j
    simp
  rw [← sum_range_sibuyaWeightReal, hIic, ← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun j _ ↦ sibuyaMeasure_real_singleton hα0 hα1 j

/-- The tail of the Sibuya law is
`P(X > k) = Ring.multichoose (1 - α) k = (1 - α) (1 - α / 2) ⋯ (1 - α / k)`. -/
theorem sibuyaMeasure_real_Ioi (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    (sibuyaMeasure α).real (Ioi k) = Ring.multichoose (1 - α) k := by
  have := isProbabilityMeasure_sibuyaMeasure hα0 hα1
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, sibuyaMeasure_real_Iic hα0 hα1,
    sub_sub_cancel]

/-- The tail of the Sibuya law as a quotient of Gamma values, for `0 < α < 1`:
`P(X > k) = Γ(1 - α + k) / (k! Γ(1 - α))`. -/
theorem sibuyaMeasure_real_Ioi_eq_Gamma (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    (sibuyaMeasure α).real (Ioi k) =
      Real.Gamma (1 - α + k) / (k.factorial * Real.Gamma (1 - α)) := by
  rw [sibuyaMeasure_real_Ioi hα0 hα1.le, Real.multichoose_eq_Gamma_add_natCast_div
    fun m ↦ ((neg_nonpos.2 m.cast_nonneg).trans_lt (sub_pos.2 hα1)).ne']

/-! ### Probability-generating function -/

/-- The probability-generating function of the Sibuya law is `1 - (1 - t) ^ α` for `|t| ≤ 1`. -/
theorem pgf_sibuyaMeasure (hα0 : 0 < α) (hα1 : α ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    pgf id (sibuyaMeasure α) t = 1 - (1 - t) ^ α := by
  rw [pgf_def, sibuyaMeasure_eq_sum_dirac hα0 hα1, integral_sum_dirac (by simp)]
  simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal (sibuyaWeightReal_nonneg hα0.le hα1 _)]
  exact (hasSum_sibuyaWeightReal_mul_pow hα0 ht).tsum_eq

end Probability

end TauCeti
