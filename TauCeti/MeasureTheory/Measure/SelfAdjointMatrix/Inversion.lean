/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SelfAdjoint.Inversion
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The Jacobian of inversion on the cone of positive definite matrices

Let `𝕜` be `ℝ` or `ℂ`, and let `h = dimDivRank 𝕜 m`, so that `2 h` is `m + 1` for real symmetric
and `2 m` for complex Hermitian `m × m` matrices. The derivative of inversion at an invertible
self-adjoint matrix `X` is minus the congruence by `X⁻¹`, so its determinant has absolute value
`|det X| ^ (-(2 h))`. Since inversion is a bijection of the cone of positive definite matrices,
the substitution `X ↦ X⁻¹` on the cone multiplies every additive Haar measure by
`(det X) ^ (-(2 h))`. It follows that the measure `d_* X = (det X) ^ (-h) dX` on the cone
(`TauCeti.SelfAdjointMatrix.invMeasure`) is invariant under inversion. Its invariance under
invertible congruences is `TauCeti.SelfAdjointMatrix.map_selfAdjointConjugate_invMeasure`.

## Main results

* `TauCeti.SelfAdjointMatrix.abs_det_fderiv_hermInv`: the absolute Jacobian of inversion.
* `MeasureTheory.Measure.lintegral_posCone_comp_hermInv`: the change of variables for inversion on
  the cone, for every additive Haar measure.
* `MeasureTheory.Measure.map_hermInv_restrict_posCone`: the corresponding pushforward.
* `TauCeti.SelfAdjointMatrix.measurePreserving_hermInv_invMeasure`: the measure `d_* X` is
  invariant under inversion.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 2.1.8, p. 59.
* A. M. Mathai, S. B. Provost, H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, Theorems 1.6.6 and 1.6a.6, p. 45.
* J. Faraut, A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

namespace TauCeti.SelfAdjointMatrix

/-- The absolute Jacobian of inversion at a self-adjoint matrix `X` is `|det X| ^ (-(2 h))`, with
`h = dimDivRank 𝕜 m`. If `X` is not invertible, then inversion is not differentiable at `X` and
both sides are `0`. -/
theorem abs_det_fderiv_hermInv (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    |(fderiv ℝ hermInv X).det| =
      ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ ^ (-(2 * dimDivRank 𝕜 m)) := by
  by_cases hX : (X : Matrix (Fin m) (Fin m) 𝕜).det = 0
  · rcases m with _ | m
    · simp at hX
    have hexp : -(2 * dimDivRank 𝕜 (m + 1)) ≠ 0 := by
      rw [dimDivRank_def]
      push_cast
      have : (0 : ℝ) ≤ Module.finrank ℝ 𝕜 * (m + 1 - 1) := by
        simp only [add_sub_cancel_right]
        positivity
      linarith
    have : Nontrivial (selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)) :=
      ⟨⟨0, ⟨1, .one _⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
    rw [fderiv_zero_of_not_differentiableAt fun h ↦ not_continuousAt_hermInv hX h.continuousAt,
      hX, norm_zero, Real.zero_rpow hexp, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero,
      zero_pow Module.finrank_pos.ne', abs_zero]
  let L := selfAdjointConjugate ℝ (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹
  have hneg : |LinearMap.det (-L)| = |LinearMap.det L| := by
    rw [← neg_one_smul ℝ, LinearMap.det_smul]
    simp [abs_mul, abs_pow]
  rw [(hasFDerivAt_hermInv hX).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_neg, LinearMap.coe_toContinuousLinearMap, hneg]
  rw [abs_det_selfAdjointConjugate, ← norm_det_rpow_two_mul_dimDivRank]
  rw [det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, Real.inv_rpow (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _)]

end TauCeti.SelfAdjointMatrix

section Measure

open TauCeti.SelfAdjointMatrix

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- **The inversion Jacobian on the cone.** For an additive Haar measure on the self-adjoint
matrices, the substitution `X ↦ X⁻¹` on the cone of positive definite matrices has Jacobian
`(det X) ^ (-(2 h))`, with `h = dimDivRank 𝕜 m`. The exponent `2 h` is `m + 1` over `ℝ` and `2 m`
over `ℂ`. The function `f` need not be measurable. -/
theorem MeasureTheory.Measure.lintegral_posCone_comp_hermInv
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure]
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X in posCone 𝕜 (Fin m), f (hermInv X) ∂μ =
      ∫⁻ X in posCone 𝕜 (Fin m),
        ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^
          (-(2 * dimDivRank 𝕜 m))) * f X ∂μ := by
  have hdet {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
      (hX : X ∈ posCone 𝕜 (Fin m)) : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0 :=
    ((mem_posCone X).1 hX).det_pos.ne'
  have hbij : Set.BijOn hermInv (posCone 𝕜 (Fin m)) (posCone 𝕜 (Fin m)) := by
    simpa only [posCone_def] using bijOn_hermInv
  conv_lhs => rw [← hbij.image_eq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ isOpen_posCone.measurableSet
    (fun X hX ↦ (hasFDerivAt_hermInv (hdet hX)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    hbij.injOn]
  refine setLIntegral_congr_fun isOpen_posCone.measurableSet fun X hX ↦ ?_
  have hnorm : ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ =
      RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det := by
    rw [← RCLike.ofReal_re (K := 𝕜) ‖_‖, RCLike.norm_of_nonneg' ((mem_posCone X).1 hX).det_pos.le]
  simp only [abs_det_fderiv_hermInv, hermInv_hermInv (hdet hX).isUnit, hnorm]

/-- Inversion pushes the restriction of an additive Haar measure to the cone of positive definite
matrices forward to the same restriction with the density `(det X) ^ (-(2 h))`, where
`h = dimDivRank 𝕜 m`. -/
theorem MeasureTheory.Measure.map_hermInv_restrict_posCone
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure] :
    (μ.restrict (posCone 𝕜 (Fin m))).map hermInv =
      (μ.restrict (posCone 𝕜 (Fin m))).withDensity fun X ↦
        ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^
          (-(2 * dimDivRank 𝕜 m))) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_hermInv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  exact μ.lintegral_posCone_comp_hermInv f

/-- **Invariance of `d_* X` under inversion.** The measure `(det X) ^ (-h) dX` on the cone of
positive definite matrices, with `h = dimDivRank 𝕜 m`, is invariant under `X ↦ X⁻¹`. -/
theorem TauCeti.SelfAdjointMatrix.measurePreserving_hermInv_invMeasure :
    MeasurePreserving hermInv (invMeasure 𝕜 m) (invMeasure 𝕜 m) := by
  refine ⟨measurable_hermInv, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf measurable_hermInv, lintegral_invMeasure, lintegral_invMeasure]
  have hpos {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
      (hX : X ∈ posCone 𝕜 (Fin m)) : 0 < RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det :=
    (RCLike.pos_iff.1 ((mem_posCone X).1 hX).det_pos).1
  have key := (coordVolume 𝕜 m).lintegral_posCone_comp_hermInv fun X ↦
    ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^ dimDivRank 𝕜 m) * f X
  refine (setLIntegral_congr_fun isOpen_posCone.measurableSet fun X hX ↦ ?_).trans
    (key.trans (setLIntegral_congr_fun isOpen_posCone.measurableSet fun X hX ↦ ?_))
  · simp only [re_det_hermInv, Real.inv_rpow (hpos hX).le, Real.rpow_neg (hpos hX).le]
  · have h := hpos hX
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h,
      show -(2 * dimDivRank 𝕜 m) + dimDivRank 𝕜 m = -dimDivRank 𝕜 m by ring]

end Measure
