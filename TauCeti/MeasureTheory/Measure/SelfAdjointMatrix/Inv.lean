/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Inversion on the cone of positive definite matrices

Let `𝕜` be `ℝ` or `ℂ` and `d = finrank ℝ 𝕜`. Matrix inversion is a self-map
`TauCeti.SelfAdjointMatrix.hermInv` of the real space of self-adjoint matrices over `𝕜`, and an
involution of the open cone of positive definite matrices. Its derivative at an invertible `X` is
`H ↦ -X⁻¹ * H * X⁻¹`, minus the congruence by `X⁻¹`, whose absolute determinant is
`|det X| ^ (-(2 h))` with `h = dimDivRank 𝕜 m = 1 + d (m - 1) / 2`
(`Matrix.abs_det_selfAdjointConjugate`). Hence, for every additive Haar measure `dX` on the
self-adjoint matrices, the substitution `X ↦ X⁻¹` on the cone multiplies `dX` by
`(det X) ^ (-(2 h))`: the exponent is `-(m + 1)` for real symmetric and `-2 m` for complex
Hermitian matrices. Combined with `det (X⁻¹) = (det X)⁻¹`, this makes the invariant measure
`d_* X = (det X) ^ (-h) dX` of the cone invariant under inversion.

## Main declarations

* `TauCeti.SelfAdjointMatrix.hermInv`: matrix inversion on the self-adjoint matrices.
* `TauCeti.SelfAdjointMatrix.bijOn_hermInv`: inversion is a bijection of the cone onto itself.
* `TauCeti.SelfAdjointMatrix.hasFDerivAt_hermInv`,
  `TauCeti.SelfAdjointMatrix.abs_det_fderiv_hermInv`: the derivative of inversion and its absolute
  determinant.
* `TauCeti.SelfAdjointMatrix.lintegral_posCone_comp_hermInv`,
  `TauCeti.SelfAdjointMatrix.map_hermInv_restrict_posCone`: the change of variables for inversion
  on the cone.
* `TauCeti.SelfAdjointMatrix.map_hermInv_invMeasure`: the invariant measure of the cone is
  invariant under inversion.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 2.1.8, p. 59.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, Theorems 1.6.6 and 1.6a.6, p. 45.
* Y. Chikuse, *Statistics on Special Manifolds*, Lecture Notes in Statistics 174, Springer, 2003,
  Lemma 1.5.1 (iv), p. 19.
-/

public section

noncomputable section

open Matrix MeasureTheory Module
open scoped ENNReal ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜]

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix inversion as a self-map of the self-adjoint matrices. Mathlib's totalized inverse is
zero on singular matrices and that value is kept here; on the cone of positive definite matrices
the map is an involution (`bijOn_hermInv`). -/
def hermInv (X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) :=
  ⟨(X : Matrix ι ι 𝕜)⁻¹,
    isHermitian_iff_isSelfAdjoint.1 (isHermitian_iff_isSelfAdjoint.2 X.property).inv⟩

/-- The underlying matrix of the inverse is the inverse of the underlying matrix. -/
@[simp]
theorem coe_hermInv (X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    (hermInv X : Matrix ι ι 𝕜) = (X : Matrix ι ι 𝕜)⁻¹ :=
  (rfl)

/-- Mathlib's totalized inverse sends the zero matrix to zero. -/
@[simp]
theorem hermInv_zero : hermInv (0 : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) = 0 :=
  Subtype.ext <| by rw [coe_hermInv, ZeroMemClass.coe_zero, Matrix.inv_zero]

/-- Inversion is an involution at an invertible matrix. -/
@[simp]
theorem hermInv_hermInv {X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)}
    (hX : (X : Matrix ι ι 𝕜).det ≠ 0) : hermInv (hermInv X) = X :=
  Subtype.ext <| by rw [coe_hermInv, coe_hermInv, nonsing_inv_nonsing_inv _ hX.isUnit]

/-- Inversion turns the congruence by `C` into the congruence by `(C⁻¹)ᴴ`:
`(C * X * Cᴴ)⁻¹ = (C⁻¹)ᴴ * X⁻¹ * C⁻¹`. No invertibility is needed, since Mathlib's totalized
inverse reverses every product. -/
theorem hermInv_selfAdjointConjugate (C : Matrix ι ι 𝕜)
    (X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    hermInv (selfAdjointConjugate ℝ C X) = selfAdjointConjugate ℝ (C⁻¹)ᴴ (hermInv X) :=
  Subtype.ext <| by
    rw [coe_hermInv, coe_selfAdjointConjugate_apply, coe_selfAdjointConjugate_apply, coe_hermInv,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, Matrix.mul_assoc]

/-- The inverse is positive definite exactly when the matrix is. -/
theorem hermInv_mem_posCone_iff {X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)} :
    hermInv X ∈ posCone 𝕜 ι ↔ X ∈ posCone 𝕜 ι := by
  rw [mem_posCone, mem_posCone, coe_hermInv, posDef_inv_iff]

/-- Inversion is a bijection of the cone of positive definite matrices onto itself: it maps the
cone into itself and is its own inverse there. -/
theorem bijOn_hermInv : Set.BijOn hermInv (posCone 𝕜 ι) (posCone 𝕜 ι) := by
  have hmaps : Set.MapsTo hermInv (posCone 𝕜 ι) (posCone 𝕜 ι) := fun _ hX ↦
    hermInv_mem_posCone_iff.2 hX
  have hinv : Set.LeftInvOn hermInv hermInv (posCone 𝕜 ι) := fun X hX ↦
    hermInv_hermInv ((mem_posCone X).1 hX).det_pos.ne'
  exact Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps

/-- The real determinant of the inverse is the inverse of the real determinant. -/
theorem re_det_hermInv (X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    RCLike.re (hermInv X : Matrix ι ι 𝕜).det = (RCLike.re (X : Matrix ι ι 𝕜).det)⁻¹ := by
  rw [coe_hermInv, det_nonsing_inv, Ring.inverse_eq_inv']
  conv_lhs => rw [← (isHermitian_iff_isSelfAdjoint.2 X.property).ofReal_re_det]
  rw [← RCLike.ofReal_inv, RCLike.ofReal_re]

/-- On the cone, a power of the real determinant times a power of the real determinant of the
inverse is a single power: `(det X) ^ b * (det X⁻¹) ^ a = (det X) ^ (b - a)`. -/
private theorem ofReal_re_det_rpow_mul_ofReal_re_det_hermInv_rpow
    {X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)} (hX : X ∈ posCone 𝕜 ι) (a b : ℝ) :
    ENNReal.ofReal (RCLike.re (X : Matrix ι ι 𝕜).det ^ b) *
        ENNReal.ofReal (RCLike.re (hermInv X : Matrix ι ι 𝕜).det ^ a) =
      ENNReal.ofReal (RCLike.re (X : Matrix ι ι 𝕜).det ^ (b - a)) := by
  have hd : 0 < RCLike.re (X : Matrix ι ι 𝕜).det :=
    (RCLike.pos_iff.1 ((mem_posCone X).1 hX).det_pos).1
  rw [← ENNReal.ofReal_mul (by positivity), re_det_hermInv, Real.inv_rpow hd.le,
    ← Real.rpow_neg hd.le, ← Real.rpow_add hd, ← sub_eq_add_neg]

end Algebra

section Analysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inversion is measurable, being a rational expression in the entries: Mathlib's totalized
inverse is `(det X)⁻¹ • adjugate X` everywhere. -/
@[fun_prop]
theorem measurable_hermInv [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (hermInv (𝕜 := 𝕜) (ι := ι)) :=
  (measurable_matrix_inv.comp measurable_subtypeVal).subtype_mk

open scoped Matrix.Norms.Frobenius in
/-- The derivative of inversion at an invertible self-adjoint matrix `X` is
`H ↦ -X⁻¹ * H * X⁻¹`, minus the congruence by `X⁻¹`. -/
theorem hasFDerivAt_hermInv {X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)}
    (hX : (X : Matrix ι ι 𝕜).det ≠ 0) :
    HasFDerivAt hermInv
      (-(selfAdjointConjugate ℝ (X : Matrix ι ι 𝕜)⁻¹).toContinuousLinearMap) X := by
  -- The ambient inversion is differentiable at `X`, with derivative `H ↦ -X⁻¹ * H * X⁻¹`.
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (X : Matrix ι ι 𝕜)).2 hX.isUnit
  have hambient := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [coe_units_inv, hu] at hambient
  -- Restrict the source to the self-adjoint subspace and project the target onto it along the
  -- self-adjoint part, which is the identity on self-adjoint matrices.
  set incl : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) →L[ℝ] Matrix ι ι 𝕜 :=
    (selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)).subtypeL
  set π : Matrix ι ι 𝕜 →L[ℝ] selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) :=
    selfAdjointPartL ℝ (Matrix ι ι 𝕜)
  -- Mathlib states `selfAdjointPartL` into the additive subgroup `selfAdjoint`, which carries the
  -- same subtype and module structure as `selfAdjoint.submodule`, so its lemmas apply to `π`
  -- after `Subtype.ext`.
  have hπ (Y : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) : π (Y : Matrix ι ι 𝕜) = Y :=
    Subtype.ext (IsSelfAdjoint.coe_selfAdjointPart_apply ℝ Y.property)
  have hfun : π ∘ Ring.inverse ∘ Subtype.val = hermInv := funext fun Y ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← nonsing_inv_eq_ringInverse, ← coe_hermInv Y,
      hπ]
  have hcomp := π.hasFDerivAt.comp X (hambient.comp X incl.hasFDerivAt)
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  -- Both sides are the self-adjoint part of `-X⁻¹ * H * X⁻¹`, which is already self-adjoint.
  have hXinv : ((X : Matrix ι ι 𝕜)⁻¹)ᴴ = (X : Matrix ι ι 𝕜)⁻¹ :=
    (isHermitian_iff_isSelfAdjoint.2 X.property).inv
  have hself : -((X : Matrix ι ι 𝕜)⁻¹ * (H : Matrix ι ι 𝕜) *
      (X : Matrix ι ι 𝕜)⁻¹) ∈ selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) := by
    have hH : (H : Matrix ι ι 𝕜)ᴴ = H := isHermitian_iff_isSelfAdjoint.2 H.property
    refine selfAdjoint.mem_iff.2 ?_
    rw [star_neg, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, hXinv, hH,
      Matrix.mul_assoc]
  -- The left side is `π (-(X⁻¹ * H * X⁻¹))` only definitionally, so `.trans` closes it by
  -- unification rather than by rewriting with `ContinuousLinearMap.comp_apply`, which does not
  -- fire: `incl` is a continuous linear map for the plain matrix instances
  -- (`instTopologicalSpaceMatrix`, `Matrix.addCommMonoid`, `Matrix.module`), while
  -- `ContinuousLinearMap.mulLeftRight` in `hambient` forces the Frobenius normed ones. The two
  -- agree definitionally but not syntactically, so the composite is not type-correct at the
  -- reducibility a rewrite uses.
  refine Subtype.ext ((congrArg Subtype.val (hπ ⟨_, hself⟩)).trans ?_)
  simp only [neg_apply, LinearMap.coe_toContinuousLinearMap', NegMemClass.coe_neg,
    coe_selfAdjointConjugate_apply, hXinv]

/-- The Fréchet derivative of inversion at a self-adjoint matrix `X` is minus the congruence by
`X⁻¹`. At a singular `X` both sides are zero: inversion vanishes near `X` if it is differentiable
there, and Mathlib's totalized inverse `X⁻¹` is zero. -/
theorem fderiv_hermInv (X : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) :
    fderiv ℝ hermInv X =
      -(selfAdjointConjugate ℝ (X : Matrix ι ι 𝕜)⁻¹).toContinuousLinearMap := by
  by_cases hX : (X : Matrix ι ι 𝕜).det = 0
  swap
  · exact (hasFDerivAt_hermInv hX).fderiv
  have hinv : (X : Matrix ι ι 𝕜)⁻¹ = 0 :=
    nonsing_inv_apply_not_isUnit _ fun h ↦ by simp [hX] at h
  have hzero : -(selfAdjointConjugate ℝ (X : Matrix ι ι 𝕜)⁻¹).toContinuousLinearMap = 0 :=
    ContinuousLinearMap.ext fun H ↦ Subtype.ext <| by simp [hinv]
  rw [hzero]
  by_cases hd : DifferentiableAt ℝ hermInv X
  swap
  · exact fderiv_zero_of_not_differentiableAt hd
  -- `det (Y⁻¹) * det Y` is continuous at `X`, where it is `0`, so it is not `1` near `X`: every
  -- matrix near `X` is singular, and inversion vanishes there.
  have hc : ContinuousAt (fun Y : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ↦
      (hermInv Y : Matrix ι ι 𝕜).det * (Y : Matrix ι ι 𝕜).det) X :=
    (continuous_id.matrix_det.continuousAt.comp
      (continuous_subtypeVal.continuousAt.comp hd.continuousAt)).mul
      continuous_subtypeVal.matrix_det.continuousAt
  have hloc : hermInv =ᶠ[nhds X] fun _ ↦ 0 := by
    filter_upwards [hc.eventually_ne (by simp [hX] : _ ≠ (1 : 𝕜))] with Y hY
    refine Subtype.ext (nonsing_inv_apply_not_isUnit _ fun h ↦ hY ?_)
    exact det_nonsing_inv_mul_det _ h
  rw [hloc.fderiv_eq, fderiv_const_apply]

end Analysis

section Jacobian

variable {m : ℕ}

/-- The absolute Jacobian of inversion at a self-adjoint matrix `X` is `‖det X‖ ^ (-(2 h))`,
where `h = dimDivRank 𝕜 m`: it is `|det X| ^ (-(m + 1))` for real symmetric and
`|det X| ^ (-2 m)` for complex Hermitian matrices. At a singular `X` both sides are zero. -/
theorem abs_det_fderiv_hermInv (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    |(fderiv ℝ hermInv X).det| =
      ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ ^ (-(2 * dimDivRank 𝕜 m)) := by
  rw [fderiv_hermInv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg,
    LinearMap.coe_toContinuousLinearMap,
    ← neg_one_smul ℝ (selfAdjointConjugate ℝ (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹),
    LinearMap.det_smul]
  -- The sign `(-1) ^ finrank` has absolute value one.
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_det_selfAdjointConjugate, ← norm_det_rpow_two_mul_dimDivRank, det_nonsing_inv,
    Ring.inverse_eq_inv', norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

/-! ### The change of variables -/

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- **The inversion Jacobian.** On the cone of positive definite matrices, the substitution
`X ↦ X⁻¹` multiplies an additive Haar measure `dX` on the self-adjoint matrices by
`(det X) ^ (-(2 h))`, where `h = dimDivRank 𝕜 m`:
`∫⁻ X in cone, f (X⁻¹) dX = ∫⁻ X in cone, (det X) ^ (-(2 h)) * f X dX`. The exponent `2 h` is
`m + 1` over `ℝ` and `2 m` over `ℂ`. The integrand need not be measurable. -/
theorem lintegral_posCone_comp_hermInv
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure]
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X in posCone 𝕜 (Fin m), f (hermInv X) ∂μ =
      ∫⁻ X in posCone 𝕜 (Fin m),
        ENNReal.ofReal (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^ (-(2 * dimDivRank 𝕜 m))) *
          f X ∂μ := by
  have hP := (isOpen_posCone (𝕜 := 𝕜) (ι := Fin m)).measurableSet
  have hne (X) (hX : X ∈ posCone 𝕜 (Fin m)) : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0 :=
    ((mem_posCone X).1 hX).det_pos.ne'
  -- Substitute `Y = X⁻¹` in the right-hand side; the Jacobian cancels the weight at `X⁻¹`.
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hP
    (fun X hX ↦ (hasFDerivAt_hermInv (hne X hX)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    bijOn_hermInv.injOn fun Y ↦
      ENNReal.ofReal (RCLike.re (Y : Matrix (Fin m) (Fin m) 𝕜).det ^ (-(2 * dimDivRank 𝕜 m))) * f Y
  rw [bijOn_hermInv.image_eq] at key
  rw [key]
  refine setLIntegral_congr_fun hP fun X hX ↦ ?_
  have hd : 0 < RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det :=
    (RCLike.pos_iff.1 ((mem_posCone X).1 hX).det_pos).1
  -- On the cone the determinant is a positive real number, so its norm is its real part.
  have hnorm :
      ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ = RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det := by
    conv_lhs => rw [← (isHermitian_iff_isSelfAdjoint.2 X.property).ofReal_re_det]
    exact RCLike.norm_of_nonneg hd.le
  rw [abs_det_fderiv_hermInv, hnorm, ← mul_assoc,
    ofReal_re_det_rpow_mul_ofReal_re_det_hermInv_rpow hX, sub_self, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

/-- **Inversion on the cone in measure form.** The image under `X ↦ X⁻¹` of an additive Haar
measure restricted to the cone of positive definite matrices is the same restriction weighted by
`(det X) ^ (-(2 h))`, where `h = dimDivRank 𝕜 m`. -/
theorem map_hermInv_restrict_posCone
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure] :
    (μ.restrict (posCone 𝕜 (Fin m))).map hermInv =
      (μ.restrict (posCone 𝕜 (Fin m))).withDensity fun X ↦ ENNReal.ofReal
        (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^ (-(2 * dimDivRank 𝕜 m))) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg measurable_hermInv, lintegral_posCone_comp_hermInv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  simp only [Pi.mul_apply]

/-- **Invariance of `d_* X` under inversion.** The invariant measure `(det X) ^ (-h) dX` of the
cone of positive definite matrices is preserved by `X ↦ X⁻¹`. -/
@[simp]
theorem map_hermInv_invMeasure : (invMeasure 𝕜 m).map hermInv = invMeasure 𝕜 m := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg measurable_hermInv, lintegral_invMeasure, lintegral_invMeasure]
  -- Apply the inversion Jacobian to `Y ↦ (det Y⁻¹) ^ (-h) * g Y`, evaluated at `X⁻¹`.
  have h := lintegral_posCone_comp_hermInv (coordVolume 𝕜 m) fun Y ↦
    ENNReal.ofReal (RCLike.re (hermInv Y : Matrix (Fin m) (Fin m) 𝕜).det ^ (-dimDivRank 𝕜 m)) *
      g Y
  have hP := (isOpen_posCone (𝕜 := 𝕜) (ι := Fin m)).measurableSet
  rw [setLIntegral_congr_fun hP fun X hX ↦ by
    rw [hermInv_hermInv ((mem_posCone X).1 hX).det_pos.ne']] at h
  rw [h]
  refine setLIntegral_congr_fun hP fun X hX ↦ ?_
  rw [← mul_assoc, ofReal_re_det_rpow_mul_ofReal_re_det_hermInv_rpow hX, neg_sub_neg,
    two_mul, sub_add_cancel_right]

end Jacobian

end TauCeti.SelfAdjointMatrix
