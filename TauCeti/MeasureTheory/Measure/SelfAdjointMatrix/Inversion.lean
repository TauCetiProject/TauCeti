/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef.Measurable

/-!
# Inversion of self-adjoint matrices

The derivative of inversion at an invertible self-adjoint matrix is minus the congruence by its
inverse. By `Matrix.abs_det_selfAdjointConjugate`, the absolute Jacobian on the positive definite
cone is `(det X) ^ (-(2 h))`, where `h = dimDivRank 𝕜 m`. The exponent `2 h` is `m + 1` over
`ℝ` and `2 m` over `ℂ`.

## Main definitions

* `TauCeti.SelfAdjointMatrix.hermInv`: matrix inversion as a self-map of the self-adjoint
  matrices.

## Main results

* `TauCeti.SelfAdjointMatrix.hasFDerivAt_hermInv`: the derivative of inversion.
* `TauCeti.SelfAdjointMatrix.lintegral_posCone_comp_hermInv`: the change of variables for
  inversion on the cone.
* `TauCeti.SelfAdjointMatrix.map_hermInv_restrict_posCone`: the corresponding pushforward.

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

/-! ### Inversion -/

/-- Matrix inversion as a self-map of the self-adjoint matrices. It inherits from Mathlib's matrix
inverse the value `0` at singular matrices. -/
def hermInv (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
  ⟨(X : Matrix (Fin m) (Fin m) 𝕜)⁻¹,
    isHermitian_iff_isSelfAdjoint.1 (selfAdjoint.isHermitian_coe X).inv⟩

/-- The underlying matrix of `hermInv X` is the inverse of that of `X`. -/
@[simp]
theorem coe_hermInv (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (hermInv X : Matrix (Fin m) (Fin m) 𝕜) = (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹ :=
  (rfl)

/-- Inversion takes a congruence by `C` to a congruence by the adjoint of its inverse. -/
@[simp]
theorem hermInv_selfAdjointConjugate (C : Matrix (Fin m) (Fin m) 𝕜)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    hermInv (selfAdjointConjugate ℝ C X) = selfAdjointConjugate ℝ (C⁻¹)ᴴ (hermInv X) := by
  apply Subtype.ext
  simp only [coe_hermInv, coe_selfAdjointConjugate_apply, Matrix.mul_inv_rev,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, Matrix.mul_assoc]

/-- Inversion is an involution at an invertible matrix. -/
@[simp]
theorem hermInv_hermInv {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0) : hermInv (hermInv X) = X :=
  Subtype.ext <| by
    rw [coe_hermInv, coe_hermInv, nonsing_inv_nonsing_inv _ hX.isUnit]

/-- Inversion inverts the determinant. -/
@[simp]
theorem hdet_hermInv (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    hdet (hermInv X) = (hdet X)⁻¹ := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_hdet, coe_hermInv, det_nonsing_inv, Ring.inverse_eq_inv', RCLike.ofReal_inv,
    ofReal_hdet]

/-- Inversion is a bijection of the cone of positive definite matrices onto itself. -/
theorem bijOn_hermInv : Set.BijOn hermInv (posCone 𝕜 m) (posCone 𝕜 m) := by
  have hmaps : Set.MapsTo hermInv (posCone 𝕜 m) (posCone 𝕜 m) := fun X hX ↦ by
    simpa using hX
  have hinv : Set.LeftInvOn hermInv hermInv (posCone 𝕜 m) := fun X hX ↦
    hermInv_hermInv (mem_posCone.1 hX).det_pos.ne'
  exact Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps

/-- Inversion is measurable on all self-adjoint matrices, `X⁻¹` being `(det X)⁻¹ • adjugate X`. -/
@[fun_prop]
theorem measurable_hermInv [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (hermInv (𝕜 := 𝕜) (m := m)) :=
  (measurable_matrix_inv.comp measurable_subtypeVal).subtype_mk

open scoped Matrix.Norms.Frobenius in
/-- The derivative of inversion at an invertible self-adjoint `X` is `H ↦ -(X⁻¹ * H * X⁻¹)`, minus
the congruence by `X⁻¹`. -/
theorem hasFDerivAt_hermInv {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0) :
    HasFDerivAt hermInv
      (-(selfAdjointConjugate ℝ (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹).toContinuousLinearMap) X := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (X : Matrix (Fin m) (Fin m) 𝕜)).2 hX.isUnit
  -- The ambient inversion has derivative `H ↦ -(X⁻¹ * H * X⁻¹)`.
  have hambient := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [coe_units_inv, hu] at hambient
  -- Restrict the source, and corestrict the target along the self-adjoint part, which is the
  -- identity on self-adjoint matrices.
  set ι : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) →L[ℝ] Matrix (Fin m) (Fin m) 𝕜 :=
    (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)).subtypeL
  -- `selfAdjointPartL` lands in the additive subgroup `selfAdjoint`. Its subtype and real
  -- module structure agree definitionally with those of the submodule, so `Subtype.ext`
  -- reduces `hπ` to the formula for the self-adjoint part.
  set π : Matrix (Fin m) (Fin m) 𝕜 →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
    selfAdjointPartL ℝ (Matrix (Fin m) (Fin m) 𝕜)
  have hπ (Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      π (Y : Matrix (Fin m) (Fin m) 𝕜) = Y :=
    Subtype.ext (IsSelfAdjoint.coe_selfAdjointPart_apply ℝ Y.property)
  have hcomp := π.hasFDerivAt.comp X (hambient.comp X ι.hasFDerivAt)
  refine (hcomp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)).congr_of_eventuallyEq
    (.of_forall fun Y ↦ ?_)
  -- Both goals are closed up to definitional unfolding of the composite. A rewrite with
  -- `ContinuousLinearMap.comp_apply` is not possible: `ι` and `π` are continuous linear maps for
  -- the standard matrix instances (`instTopologicalSpaceMatrix`, `Matrix.addCommMonoid`,
  -- `Matrix.module`), while `ContinuousLinearMap.mulLeftRight` and `hasFDerivAt_ringInverse`
  -- use the Frobenius ones (`Matrix.frobeniusNormedSpace` and the instances it induces). The two
  -- instance paths agree definitionally but not syntactically, so the composite is not
  -- type-correct at the reducibility a rewrite uses; `exact` and `rfl` unfold it instead.
  · have h := hπ (-selfAdjointConjugate ℝ (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹ H)
    rw [NegMemClass.coe_neg, coe_selfAdjointConjugate_apply, conjTranspose_nonsing_inv,
      selfAdjoint.conjTranspose_coe] at h
    -- `h` is the goal, with the composite `π ∘L (-mulLeftRight ∘L ι)` evaluated at `H`.
    exact h
  · rw [← hπ (hermInv Y), coe_hermInv, nonsing_inv_eq_ringInverse]
    -- The two sides differ only in the instance path through which `Y` is read as a matrix.
    rfl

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
theorem lintegral_posCone_comp_hermInv [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure]
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X in posCone 𝕜 m, f (hermInv X) ∂μ =
      ∫⁻ X in posCone 𝕜 m,
        ENNReal.ofReal (hdet X ^ (-(2 * dimDivRank 𝕜 m))) * f X ∂μ := by
  have hdet {X} (hX : X ∈ posCone 𝕜 m) : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0 :=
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
theorem map_hermInv_restrict_posCone [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure] :
    (μ.restrict (posCone 𝕜 m)).map hermInv =
      (μ.restrict (posCone 𝕜 m)).withDensity fun X ↦
        ENNReal.ofReal (hdet X ^ (-(2 * dimDivRank 𝕜 m))) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_hermInv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  exact lintegral_posCone_comp_hermInv μ f

end TauCeti.SelfAdjointMatrix
