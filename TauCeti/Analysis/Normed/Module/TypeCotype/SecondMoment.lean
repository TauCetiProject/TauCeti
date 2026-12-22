/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.Basic
public import TauCeti.Probability.Distributions.Rademacher.Realization

import TauCeti.Data.ENNReal.Mul

/-!
# Optimal constants at the second moment and the real predicates

At moment two, with real Rademacher or real standard Gaussian coefficients, the optimal
constants `TauCeti.TypeCotype.tau` and `TauCeti.TypeCotype.cot` are the least constants in the
predicates `TauCeti.HasType`, `TauCeti.HasCotype` and `TauCeti.HasGaussianCotype`, which are
stated with the finite-average Rademacher second moment and the Gaussian second moment.
A real space has type `p` with constant `C` exactly when its optimal Rademacher type constant
at moment two is at most `C`, and similarly for the two cotype predicates. The sequence exponent
is arbitrary.

The identifications rest on the formulas `MeasureTheory.Measure.lawNorm_rademacherMeasure`
and `MeasureTheory.Measure.lawNorm_gaussianReal_two` for the random norms. Both coefficient laws
have finite second moment, so the cotype tests characterize every finite multiplier.

## Main results

* `TauCeti.TypeCotype.tau_rademacherMeasure_two_le_iff_hasType`
* `TauCeti.TypeCotype.cot_rademacherMeasure_two_le_iff_hasCotype`
* `TauCeti.TypeCotype.cot_gaussianReal_two_le_iff_hasGaussianCotype`

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–55.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℝ≥0∞} {C : ℝ≥0}

/-- The optimal real Rademacher type constant at moment two is at most `C` exactly when the
space has Rademacher type `p` with constant `C`. -/
theorem tau_rademacherMeasure_two_le_iff_hasType :
    tau E rademacherMeasure p 2 ≤ C ↔ HasType E p C := by
  rw [tau_le_iff, hasType_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  rw [lawNorm_rademacherMeasure_two]
  exact ENNReal.ofReal_le_coe_mul_ofReal_iff (PiLp.norm_nonneg' _)

/-- The optimal real Rademacher cotype constant at moment two is at most `C` exactly when the
space has Rademacher cotype `q` with constant `C`. -/
theorem cot_rademacherMeasure_two_le_iff_hasCotype :
    cot E rademacherMeasure q 2 ≤ C ↔ HasCotype E q C := by
  rw [(HasLaw.id.memLp_rademacherMeasure 2).cot_le_iff ENNReal.coe_ne_top, hasCotype_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  rw [lawNorm_rademacherMeasure_two]
  exact ENNReal.ofReal_le_coe_mul_ofReal_iff (rademacherSecondMoment_nonneg x)

/-- The optimal real Gaussian cotype constant at moment two is at most `C` exactly when the
space has Gaussian cotype `q` with constant `C`. -/
theorem cot_gaussianReal_two_le_iff_hasGaussianCotype :
    cot E (gaussianReal 0 1) q 2 ≤ C ↔ HasGaussianCotype E q C := by
  rw [(memLp_id_gaussianReal' 2 (by simp)).cot_le_iff ENNReal.coe_ne_top, hasGaussianCotype_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  rw [lawNorm_gaussianReal_two]
  exact ENNReal.ofReal_le_coe_mul_ofReal_iff (gaussianSecondMoment_nonneg x)

end TauCeti.TypeCotype
