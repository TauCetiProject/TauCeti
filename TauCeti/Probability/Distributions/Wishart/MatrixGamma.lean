/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gamma
public import TauCeti.Probability.Distributions.Wishart.Nonsingular
import TauCeti.Analysis.Matrix.PosDef.Measurable

/-!
# The Wishart law as a matrix Gamma law

The matrix Gamma laws `(det A) ^ a * exp (-θ tr A) d_* A` on the cone of positive definite matrices
over `ℝ` or `ℂ` (`TauCeti.SelfAdjointMatrix.detExpMeasure`) are written with respect to the
congruence-invariant measure `d_* A` of the cone. This file identifies the nonsingular Wishart law
of scale `1`, whose density is taken with respect to Lebesgue measure, with a multiple of such a law
over `ℝ`, for every real degree above the critical value.

## Main results

* `TauCeti.Probability.nonsingularWishartMeasure_one_eq_smul_detExpMeasure`: the Wishart law of
  scale `1` as a matrix Gamma law, with its constant.
-/

public section

open Matrix MeasureTheory Module Real Set
open scoped ENNReal TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open TauCeti.SelfAdjointMatrix

variable {p : ℕ}

/-- The Wishart law of degree `ν > p - 1` and scale `1` is the matrix Gamma law
`(det A) ^ (ν / 2) * exp (-tr A / 2) d_* A` divided by `2 ^ (ν p / 2) Γ_p(ν / 2)`. -/
theorem nonsingularWishartMeasure_one_eq_smul_detExpMeasure {ν : ℝ} (hν : (p : ℝ) - 1 < ν) :
    nonsingularWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal ((2 : ℝ) ^ (ν * p / 2) * multivariateGamma p (ν / 2))⁻¹ •
        detExpMeasure ℝ p (ν / 2) (1 / 2) := by
  have hK : 0 < multivariateGamma p (ν / 2) := multivariateGamma_pos (by linarith)
  rw [nonsingularWishartMeasure_of_posDef PosDef.one hν, detExpMeasure_eq_withDensity_coordVolume,
    coordVolume_real, posCone_def, ← withDensity_indicator measurableSet_setOf_posDef_selfAdjoint,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (funext fun A ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, nonsingularWishartPDF_def]
  by_cases hA : (A : Matrix (Fin p) (Fin p) ℝ).PosDef
  · rw [indicator_of_mem (by exact hA), ← ENNReal.ofReal_mul (by positivity),
      nonsingularWishartPDFReal_of_posDef _ _ hA]
    simp only [inv_one, one_mul, det_one, one_rpow, mul_one, dimDivRank_real, RCLike.re_to_real]
    have he : (ν - p - 1) / 2 = ν / 2 - ((p : ℝ) + 1) / 2 := by ring
    have ht : -(A : Matrix (Fin p) (Fin p) ℝ).trace / 2 =
        -(1 / 2 * (A : Matrix (Fin p) (Fin p) ℝ).trace) := by ring
    rw [he, ht, div_eq_inv_mul]
  · rw [indicator_of_notMem (by exact hA), nonsingularWishartPDFReal_of_not_posDef _ _ hA,
      ENNReal.ofReal_zero, mul_zero]

end TauCeti.Probability
