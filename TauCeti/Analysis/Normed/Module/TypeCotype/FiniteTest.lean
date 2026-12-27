/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteTest
import TauCeti.Analysis.Normed.Module.TypeCotype.Moment
import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.Data.ENNReal.Mul
import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# Finite cotype from a strict gain at one length

For real signs the optimal cotype-two constant at length `n`, taken at moment two, is at most
`√n`. A strict improvement on this bound at a single length already forces finite Rademacher
cotype. This restates `TauCeti.exists_hasCotype_iff_exists_lt_sqrt_forall_norm_toLp_two_le`
for the constants `TauCeti.TypeCotype.cotypeAt` and `TauCeti.TypeCotype.cot`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, Theorem 7.3.20, pp. 102–103.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Finite test for the optimal cotype constants.** If at one length `n` the optimal
cotype-two constant for real signs is strictly below `√n`, the space has finite Rademacher
cotype. The hypothesis excludes `n = 0`. -/
theorem exists_cot_rademacherMeasure_lt_top_of_cotypeAt_lt_sqrt {n : ℕ}
    (h : cotypeAt E rademacherMeasure 2 2 n < ENNReal.ofReal √n) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  lift cotypeAt E rademacherMeasure 2 2 n to ℝ≥0 using h.ne_top with A hA
  have htest (x : Fin n → E) : ‖WithLp.toLp 2 x‖ ≤ A * rademacherSecondMoment x := by
    have hx := ((isUnitLaw_rademacherMeasure.memLp_id 2).cotypeAt_le_iff
      ENNReal.coe_ne_top).mp hA.ge x
    rwa [lawNorm_rademacherMeasure_two,
      ENNReal.ofReal_le_coe_mul_ofReal_iff (rademacherSecondMoment_nonneg x)] at hx
  obtain ⟨q, hq, C, hC⟩ := exists_hasCotype_iff_exists_lt_sqrt_forall_norm_toLp_two_le.mpr
    ⟨n, hn, A, (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp h, htest⟩
  refine ⟨.ofReal q, by simpa using ENNReal.ofReal_le_ofReal hq, ENNReal.ofReal_lt_top,
    (cot_rademacherMeasure_lt_top_iff (by linarith : 0 < q) zero_lt_two).mpr ?_⟩
  rw [ENNReal.ofReal_ofNat]
  exact (cot_rademacherMeasure_two_le_iff_hasCotype.mpr hC).trans_lt ENNReal.coe_lt_top

end TauCeti.TypeCotype
