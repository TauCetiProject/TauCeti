/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Analysis.Matrix.SelfAdjoint.Inversion
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Inversion of self-adjoint matrices

The derivative of inversion at an invertible self-adjoint matrix is minus the congruence by its
inverse. By `Matrix.abs_det_selfAdjointConjugate`, the absolute Jacobian on the positive definite
cone is `(det X) ^ (-(2 h))`, where `h = dimDivRank 𝕜 m`. The exponent `2 h` is `m + 1` over
`ℝ` and `2 m` over `ℂ`.

## Inversion and its derivative from `TauCeti.Analysis.Matrix.SelfAdjoint.Inversion`

* `TauCeti.SelfAdjointMatrix.hermInv`: matrix inversion as a self-map of the self-adjoint
  matrices.

* `TauCeti.SelfAdjointMatrix.hasFDerivAt_hermInv`: the derivative of inversion.

## Main results

* `MeasureTheory.Measure.lintegral_posCone_comp_hermInv`: the change of variables for
  inversion on the cone.
* `MeasureTheory.Measure.map_hermInv_restrict_posCone`: the corresponding pushforward.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorems 2.1.6
  and 2.1.8, pp. 58-59.
* A. M. Mathai, S. B. Provost, H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, Theorems 1.6.5, 1.6a.5, 1.6.6 and 1.6a.6, pp. 44-45.
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- Inversion is measurable on all self-adjoint matrices, `X⁻¹` being `(det X)⁻¹ • adjugate X`. -/
@[fun_prop]
theorem measurable_hermInv {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (hermInv (𝕜 := 𝕜) (n := n)) := by
  apply measurable_comap_iff.mpr
  simp only [Function.comp_def, coe_hermInv]
  exact measurable_matrix_inv.comp measurable_subtypeVal

/-- The absolute Jacobian of inversion at an invertible self-adjoint `X` is `|det X| ^ (-(2 h))`. -/
theorem abs_det_fderiv_hermInv {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0) :
    |(fderiv ℝ hermInv X).det| =
      ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ ^ (-(2 * dimDivRank 𝕜 m)) := by
  let L := selfAdjointConjugate ℝ (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹
  have hneg : |LinearMap.det (-L)| = |LinearMap.det L| := by
    rw [← neg_one_smul ℝ, LinearMap.det_smul]
    simp [abs_mul, abs_pow]
  rw [(hasFDerivAt_hermInv hX).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_neg, LinearMap.coe_toContinuousLinearMap, hneg]
  rw [Matrix.abs_det_selfAdjointConjugate, ← norm_det_rpow_two_mul_dimDivRank]
  rw [det_nonsing_inv, Ring.inverse_eq_inv', norm_inv,
    Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

/-- **Change of variables for inversion on the cone.** For an additive Haar measure on the
self-adjoint matrices, the substitution `X ↦ X⁻¹` on the positive definite ones has Jacobian
`(det X) ^ (-(2 h))`. -/
theorem _root_.MeasureTheory.Measure.lintegral_posCone_comp_hermInv
    [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure]
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X in posCone 𝕜 (Fin m), f (hermInv X) ∂μ =
      ∫⁻ X in posCone 𝕜 (Fin m),
        ENNReal.ofReal (hdet X ^ (-(2 * dimDivRank 𝕜 m))) * f X ∂μ := by
  have hdet {X} (hX : X ∈ posCone 𝕜 (Fin m)) : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0 :=
    (mem_posCone.1 hX).det_pos.ne'
  conv_lhs => rw [← bijOn_hermInv.image_eq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    Matrix.measurableSet_setOf_posDef_selfAdjoint
    (fun X hX ↦ (hasFDerivAt_hermInv (hdet hX)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    bijOn_hermInv.injOn]
  refine setLIntegral_congr_fun Matrix.measurableSet_setOf_posDef_selfAdjoint fun X hX ↦ ?_
  simp only [abs_det_fderiv_hermInv (hdet hX), hermInv_hermInv (hdet hX), norm_det_coe,
    abs_of_pos (hdet_pos hX)]

/-- Inversion pushes the restriction of any additive Haar measure to the positive definite
cone forward to the same restriction weighted by the absolute Jacobian of inversion. -/
theorem _root_.MeasureTheory.Measure.map_hermInv_restrict_posCone [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure] :
    (μ.restrict (posCone 𝕜 (Fin m))).map hermInv =
      (μ.restrict (posCone 𝕜 (Fin m))).withDensity fun X ↦
        ENNReal.ofReal (hdet X ^ (-(2 * dimDivRank 𝕜 m))) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_hermInv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  exact μ.lintegral_posCone_comp_hermInv f

end TauCeti.SelfAdjointMatrix
