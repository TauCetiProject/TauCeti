/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Maurer–Cartan form of the circle

For a smooth map `w : M → U(1)` into Mathlib's unit circle `Circle ⊆ ℂ`, the pullback `w^* θ` of
the left Maurer–Cartan form of the circle (`TauCeti.leftMaurerCartanForm`) is the logarithmic
derivative `w⁻¹ dw` read in the Lie algebra of the circle. The Lie algebra is the line spanned by
the generator of the rotations `t ↦ exp (t i)`, whose image in `ℂ` is `i`, and the logarithmic
derivative `w⁻¹ dw = i λ_w` of a circle-valued map is `i` times the real one-form
`λ_w = ContMDiffMap.circleLogDeriv w`. So

`θ (dw (v)) = d(exp)_0 (λ_w (v))`

(`ContMDiffMap.leftMaurerCartanForm_apply_mfderiv_circle`), where `d(exp)_0 : ℝ → T₁ U(1)` is the
derivative at `0` of `Circle.exp`. This is how the Lie-algebra-valued gauge transformation law
`Φ_u^* A = Ad(u⁻¹) A + u^* θ` of connection forms is read as the familiar `A + u⁻¹ du` for
gauge transformations with values in the circle, or in a central circle of a larger group.

## Main results

* `ContMDiffMap.leftMaurerCartanForm_apply_mfderiv_circle`: `θ (dw (v)) = d(exp)_0 (λ_w (v))`.
* `ContMDiffMap.mpullback_leftMaurerCartanForm_circle`: as forms, `w^* θ = λ_w ξ` for the
  generator `ξ = d(exp)_0 (1)`, that is `λ_w` read in the Lie algebra through
  `TauCeti.circleGroupLieAlgebraEquiv`.
* `TauCeti.mfderiv_inv_mul_curveVelocity_circleExp`: the velocity of `t ↦ exp (t i)`, translated
  back to the identity, is the generator `ξ`.
* `TauCeti.realToCircleLieAlgebra_eq_coe_circleGroupLieAlgebraEquiv_symm`: the real line read in
  the Lie algebra, `t ↦ t ξ`, is the inverse of the coordinate
  `TauCeti.circleGroupLieAlgebraEquiv`.
* `TauCeti.imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv`: the coordinates `Im (ι_* ξ)`
  and `TauCeti.circleGroupLieAlgebraEquiv ξ` of the Lie algebra of the circle agree.
* `TauCeti.fundamentalLinearMap_circle_apply_eq_smul`: an element `ξ` of the Lie algebra of the
  circle acts on a complex normed space by `v ↦ c i v`, where
  `c = TauCeti.circleGroupLieAlgebraEquiv ξ`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4 (the canonical one-form of a Lie group).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

attribute [local instance] finrank_real_complex_fact'

namespace ContMDiffMap

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 2 M]

/-- **The Maurer–Cartan form of the circle along a circle-valued map.** For a smooth map
`w : M → U(1)`, the left Maurer–Cartan form of the circle on the velocity `dw (v)` is the derivative
at `0` of `Circle.exp` applied to the real logarithmic derivative `λ_w (v)`, where
`w⁻¹ dw = i λ_w`. -/
theorem leftMaurerCartanForm_apply_mfderiv_circle (w : C^∞⟮IM, M; 𝓡 1, Circle⟯) (y : M)
    (v : TangentSpace IM y) :
    (leftMaurerCartanForm (𝓡 1) Circle).val (w y) ![mfderiv IM (𝓡 1) w y v] =
      mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (w.circleLogDeriv.val y ![v]) := by
  have hcoe (z : Circle) : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) z :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hw : MDifferentiableAt IM (𝓡 1) w y := (w.contMDiff y).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt (𝓡 1) (𝓡 1) ((w y)⁻¹ * ·) (w y) :=
    ((contMDiff_mul_left (I := 𝓡 1) (n := 1)) _).mdifferentiableAt one_ne_zero
  rw [leftMaurerCartanForm_apply]
  -- Both sides are tangent vectors at the identity; compare their images in `ℂ`, where the
  -- left side is `w⁻¹ dw (v) = i λ_w (v)` and the right side is `i λ_w (v)`.
  refine injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) (1 : Circle) ?_
  -- Left translation by `(w y)⁻¹` is multiplication by the complex number `(w y)⁻¹` in `ℂ`.
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ ((w y : ℂ))⁻¹
  have hcomp : (fun z : Circle ↦ (z : ℂ)) ∘ ((w y)⁻¹ * ·) = L ∘ fun z : Circle ↦ (z : ℂ) := by
    funext z
    simp [L, Circle.coe_inv]
  have h₁ := mvfderiv_comp_apply_of_eq (w y) (hcoe _) hL (inv_mul_cancel (w y))
    (mfderiv IM (𝓡 1) w y v)
  have h₂ := mvfderiv_comp_apply_of_differentiableAt L.differentiableAt (hcoe (w y))
    (mfderiv IM (𝓡 1) w y v)
  rw [L.fderiv] at h₂
  have h₃ := mvfderiv_comp_apply y (hcoe (w y)) hw v
  have h₄ := w.mlogDeriv_coe_apply_eq_circleLogDeriv_mul_I y ![v]
  rw [mlogDeriv_apply] at h₄
  -- The tangent spaces at `w y` and at `1` are type synonyms, so the chain rules are joined by
  -- transitivity rather than rewriting.
  refine h₁.symm.trans ?_
  rw [hcomp]
  refine h₂.trans ?_
  refine ((congrArg L h₃.symm).trans h₄).trans ?_
  exact (mvfderiv_coe_mfderiv_circleExp_apply _).symm

/-- **The pullback of the Maurer–Cartan form of the circle along a circle-valued map** is
`w^* θ = λ_w ξ`: the real logarithmic derivative `λ_w` of the smooth map `w : M → U(1)`, where
`w⁻¹ dw = i λ_w`, times the generator `ξ` of `t ↦ exp (i t)`. -/
theorem mpullback_leftMaurerCartanForm_circle (w : C^∞⟮IM, M; 𝓡 1, Circle⟯) :
    SmoothForm.mpullback w w.contMDiff (leftMaurerCartanForm (𝓡 1) Circle) =
      SmoothForm.mapCoeff
        (TauCeti.circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
        w.circleLogDeriv := by
  refine SmoothBundleForm.ext_eval₁ fun y v ↦ ?_
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rw [SmoothForm.mpullback_apply_one, w.leftMaurerCartanForm_apply_mfderiv_circle,
    ContinuousLinearEquiv.coe_coe, TauCeti.circleGroupLieAlgebraEquiv_symm_apply]

end ContMDiffMap

namespace TauCeti

/-- **The Maurer–Cartan form of the circle along a curve `t ↦ z exp (i φ t)`.** For `φ : ℝ → ℝ`
differentiable at `u`, the left Maurer–Cartan form of the circle on the velocity `v` at `u` of the
curve `t ↦ z exp (i φ t)` is the derivative at `0` of `Circle.exp` applied to `dφ_u (v)`. Unlike
`ContMDiffMap.leftMaurerCartanForm_apply_mfderiv_circle`, this needs `φ` to be differentiable at
`u` only. -/
theorem leftMaurerCartanForm_apply_mfderiv_mul_circleExp {φ : ℝ → ℝ} {u : ℝ}
    (hφ : DifferentiableAt ℝ φ u) (z : Circle) (v : TangentSpace 𝓘(ℝ) u) :
    (leftMaurerCartanForm (𝓡 1) Circle).val (z * Circle.exp (φ u))
        ![mfderiv 𝓘(ℝ) (𝓡 1) (fun t ↦ z * Circle.exp (φ t)) u v] =
      mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (fderiv ℝ φ u v) := by
  have hexp (x : ℝ) : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp x :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hφ' : DifferentiableAt ℝ (fun t ↦ φ t - φ u) u := hφ.sub_const _
  have hc : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (fun t ↦ z * Circle.exp (φ t)) u :=
    (mdifferentiable_mul_left (I := 𝓡 1) _).comp u ((hexp _).comp u hφ.mdifferentiableAt)
  -- Left translation by the inverse of the point turns the curve into `exp (i (φ - φ u))`.
  have hcomp : ((z * Circle.exp (φ u))⁻¹ * ·) ∘ (fun t ↦ z * Circle.exp (φ t)) =
      Circle.exp ∘ fun t ↦ φ t - φ u := funext fun t ↦ by
    rw [Function.comp_apply, Function.comp_apply, Circle.exp_sub, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left, div_eq_inv_mul]
  rw [leftMaurerCartanForm_apply, ← mfderiv_comp_apply u (mdifferentiable_mul_left _) hc, hcomp,
    mfderiv_comp_apply u (hexp _) hφ'.mdifferentiableAt, mfderiv_eq_fderiv, fderiv_sub_const]
  -- The base point `φ u - φ u` of the derivative of `Circle.exp` is `0`; it is generalized
  -- first because the tangent space at it appears in the type of the argument.
  generalize hx : φ u - φ u = x
  rw [sub_self] at hx
  subst hx
  exact congrArg (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0) (NormedSpace.fromTangentSpace_symm_apply _ _)

/-- **The velocity of `t ↦ exp (t i)`, translated back to the identity, is constant**: it is the
generator of the Lie algebra of the circle. -/
theorem mfderiv_inv_mul_curveVelocity_circleExp (t : ℝ) :
    mfderiv (𝓡 1) (𝓡 1) ((Circle.exp t)⁻¹ * ·) (Circle.exp t)
        (Manifold.curveVelocity (𝓡 1) Circle.exp t) = circleGroupLieAlgebraGenerator := by
  have hid : fderiv ℝ id t (1 : ℝ) = 1 := by simp
  -- `Circle.exp` is the curve `s ↦ z * Circle.exp (φ s)` of the previous theorem for `z = 1` and
  -- `φ = id`.
  have hexp : ⇑Circle.exp = fun s : ℝ ↦ 1 * Circle.exp (id s) :=
    funext fun s ↦ by rw [one_mul, id]
  rw [Manifold.curveVelocity_apply, circleGroupLieAlgebraGenerator_eq_mfderiv]
  conv_lhs => rw [hexp]
  rw [← leftMaurerCartanForm_apply]
  exact (leftMaurerCartanForm_apply_mfderiv_mul_circleExp differentiableAt_id 1 _).trans
    (congrArg (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0) hid)

/-- The two spellings of `ℝ ≅ u(1)` agree: the real line read in the Lie algebra of the circle,
`TauCeti.realToCircleLieAlgebra`, is the inverse of the coordinate
`TauCeti.circleGroupLieAlgebraEquiv`. Both send `t` to `t ξ` for the generator `ξ` of
`t ↦ exp (t i)`. -/
theorem realToCircleLieAlgebra_eq_coe_circleGroupLieAlgebraEquiv_symm :
    realToCircleLieAlgebra =
      (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  ContinuousLinearMap.ext fun t ↦
    (realToCircleLieAlgebra_apply t).trans (circleGroupLieAlgebraEquiv_symm_apply t).symm

/-- The two coordinates of the Lie algebra of the circle agree: the imaginary part
`Im (ι_* ξ)` of the image of `ξ` in `ℂ` (`TauCeti.imCircleLieAlgebra`) is its coordinate
`TauCeti.circleGroupLieAlgebraEquiv ξ` on the model space. Both send the generator of
`t ↦ exp (i t)` to `1`. -/
theorem imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv
    (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    imCircleLieAlgebra ξ = circleGroupLieAlgebraEquiv ξ := by
  obtain ⟨t, rfl⟩ := circleGroupLieAlgebraEquiv.symm.surjective ξ
  rw [ContinuousLinearEquiv.apply_symm_apply]
  -- The element `circleGroupLieAlgebraEquiv.symm t` is the velocity `d(exp)_0 (t)`, whose image in
  -- `ℂ` is `t i`; the equations are chained as terms because the velocity is typed as a tangent
  -- vector of the circle rather than as an element of the Lie algebra.
  exact (imCircleLieAlgebra_apply _).trans <| (congrArg Complex.im
    ((congrArg _ (circleGroupLieAlgebraEquiv_symm_apply t)).trans
      (mvfderiv_coe_mfderiv_circleExp_apply t))).trans (by simp)

/-- **The infinitesimal circle action on a complex normed space.** An element `ξ` of the Lie
algebra of the circle acts on `v` by `c i v`, where `c = TauCeti.circleGroupLieAlgebraEquiv ξ` is
the coordinate of `ξ` that sends the generator of `t ↦ exp (i t)` to `1`. -/
theorem fundamentalLinearMap_circle_apply_eq_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] (ξ : GroupLieAlgebra (𝓡 1) Circle)
    (v : V) :
    fundamentalLinearMap (𝓡 1) Circle V ξ v =
      (circleGroupLieAlgebraEquiv ξ : ℂ) • Complex.I • v := by
  rw [fundamentalLinearMap_circle_apply, mvfderiv_coe_circle_eq_smul_I,
    imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv, Complex.real_smul, mul_smul]

end TauCeti
