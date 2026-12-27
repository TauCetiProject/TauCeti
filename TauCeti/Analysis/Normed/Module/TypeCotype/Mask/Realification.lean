/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Comparison

/-!
# Mask constants under realification

On a complex normed space the full and triangular mask constants for real signs are at
most `(π / 2) ^ 4` times those for independent phases, at every moment from one to
infinity. Changing signs into phases, or back, costs at most `π / 2` in each of the two
variables of a double sum, and both changes are needed to compare a multiplier.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1 and 7.5.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal Real

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : ℝ≥0∞}

/-- On a complex normed space the real-sign mask constant of either class is at most
`(π / 2) ^ 4` times the phase mask constant, at moments at least one, including infinity. -/
theorem maskConst_rademacherMeasure_le_pi_div_two_pow_four_mul_phaseLaw {M : Mask} (hs : 1 ≤ s) :
    maskConst E M rademacherMeasure s ≤
      ENNReal.ofReal (π / 2) ^ 4 * maskConst E M phaseLaw s := by
  have := isUnitLaw_phaseLaw.symmetricLaw.isNegInvariant
  refine maskConst_le_of_forall fun n x a ha ↦ ?_
  let b := fun ij ↦ (a ij : ℂ)
  have hb : M.Allowed b := by
    cases M with
    | full =>
      simp only [Mask.allowed_full_iff, b, Complex.norm_real]
      exact Mask.allowed_full_iff.mp ha
    | lower =>
      simp [Mask.allowed_lower_iff, b, Mask.allowed_lower_iff.mp ha, apply_ite]
  have hab : a • x = b • x := by
    ext ij
    simp only [Pi.smul_apply', b, Complex.coe_smul]
  let K := ENNReal.ofReal (π / 2)
  calc
    _ ≤ K * K * doubleNorm phaseLaw s (a • x) :=
      doubleNorm_le_mul_of_lawNorm_le le_rfl
        (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs)
        (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs) _
    _ ≤ K * K * (maskConst E M phaseLaw s * doubleNorm phaseLaw s x) := by
      rw [hab]
      exact mul_le_mul' le_rfl (doubleNorm_smul_le_maskConst_mul ae_norm_eq_one_phaseLaw x hb)
    _ ≤ K * K * (maskConst E M phaseLaw s * (K * K * doubleNorm rademacherMeasure s x)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (doubleNorm_le_mul_of_lawNorm_le le_rfl
          (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs)
          (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs) _))
    _ = _ := by unfold K; ring

end TauCeti.TypeCotype
