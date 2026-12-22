/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Lie.RightInvariantVectorField

/-!
# Invariant vector fields form a global frame

Left translation identifies the Lie algebra of a Lie group `G` with every tangent space
(`TauCeti.mulInvariantVectorFieldEquiv`). Hence the left-invariant vector fields of a basis of the
Lie algebra form a basis of the tangent space at every point, and they are smooth
(`contMDiff_mulInvariantVectorField_infty`): they are a smooth global frame of `G`. The same holds
for the right-invariant vector fields, with right translation in place of left translation.

## Main definitions

* `TauCeti.mulRightInvariantVectorFieldEquiv`: right translation as a continuous linear equivalence
  from the Lie algebra to each tangent space.

## Main results

* `TauCeti.isLocalFrameOn_mulInvariantVectorField`: the invariant vector fields of a basis of the
  Lie algebra are a smooth frame of the tangent bundle on all of `G`.
* `TauCeti.isLocalFrameOn_mulRightInvariantVectorField`: the same for the right-invariant vector
  fields.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {ι : Type*}

section Equiv

variable [ContMDiffMul I 1 G]

variable (I) in
/-- Right translation identifies the Lie algebra with each tangent space: the continuous linear
equivalence `v ↦ v^R g` from `T₁G` to `T_gG`, the derivative at the identity of right translation
by `g`, whose inverse is the derivative at `g` of right translation by `g⁻¹`. -/
noncomputable def mulRightInvariantVectorFieldEquiv (g : G) :
    GroupLieAlgebra I G ≃L[𝕜] TangentSpace I g :=
  .ofContinuousLinearMap (mfderiv I I (· * g) 1) (mfderiv I I (· * g⁻¹) g)
    -- The derivatives are typed in the tangent spaces at `1 * g` and `g * g⁻¹`, which are the ones
    -- at `g` and `1` by definition of `TangentSpace`, so the composites are applied by unfolding.
    (ContinuousLinearMap.ext fun w ↦ (mulRightInvariantVectorField_apply _ g).symm.trans
      (mulRightInvariantVectorField_mfderiv_mul_right_inv g w))
    (ContinuousLinearMap.ext fun v ↦
      (congrArg (mfderiv I I (· * g⁻¹) g) (mulRightInvariantVectorField_apply v g)).symm.trans
        (mfderiv_mul_right_inv_mulRightInvariantVectorField v g))

/-- The equivalence `mulRightInvariantVectorFieldEquiv I g` evaluates the right-invariant field
at `g`. -/
@[simp]
theorem mulRightInvariantVectorFieldEquiv_apply (g : G) (v : GroupLieAlgebra I G) :
    mulRightInvariantVectorFieldEquiv I g v = mulRightInvariantVectorField v g :=
  (mulRightInvariantVectorField_apply v g).symm

/-- The inverse of `mulRightInvariantVectorFieldEquiv I g` translates back to the identity. -/
@[simp]
theorem mulRightInvariantVectorFieldEquiv_symm_apply (g : G) (w : TangentSpace I g) :
    (mulRightInvariantVectorFieldEquiv I g).symm w = mfderiv I I (· * g⁻¹) g w :=
  (rfl)

end Equiv

/-- Smooth vector fields `X v`, for `v` in the Lie algebra, whose values at each point are given by
a linear equivalence with the tangent space, form a global frame when `v` runs over a basis. -/
private lemma isLocalFrameOn_of_equiv [IsManifold I 1 G]
    {X : GroupLieAlgebra I G → (g : G) → TangentSpace I g}
    (e : (g : G) → GroupLieAlgebra I G ≃L[𝕜] TangentSpace I g) (he : ∀ g v, e g v = X v g)
    (hX : ∀ v, ContMDiff I I.tangent ∞ fun g ↦ (X v g : TangentBundle I G))
    (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G)) :
    IsLocalFrameOn I E ∞ (fun j ↦ X (b j)) Set.univ := by
  have hb (g : G) : (fun j ↦ X (b j) g) = b.map (e g).toLinearEquiv := by
    funext j
    simp [he]
  exact
    { linearIndependent := fun {g} _ ↦ by rw [hb g]; exact Module.Basis.linearIndependent _
      generating := fun {g} _ ↦ by rw [hb g, Module.Basis.span_eq]
      contMDiffOn := fun j ↦ (hX (b j)).contMDiffOn }

variable [ContMDiffMul I ∞ G]

/-- **Invariant vector fields form a global frame.** The invariant vector fields of a basis of
the Lie algebra are a smooth frame of the tangent bundle on all of `G`. -/
theorem isLocalFrameOn_mulInvariantVectorField (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G)) :
    IsLocalFrameOn I E ∞ (fun j ↦ mulInvariantVectorField (b j)) Set.univ := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  exact isLocalFrameOn_of_equiv (mulInvariantVectorFieldEquiv I) mulInvariantVectorFieldEquiv_apply
    contMDiff_mulInvariantVectorField_infty b

/-- **Right-invariant vector fields form a global frame.** The right-invariant vector fields of a
basis of the Lie algebra are a smooth frame of the tangent bundle on all of `G`. -/
theorem isLocalFrameOn_mulRightInvariantVectorField (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G)) :
    IsLocalFrameOn I E ∞ (fun j ↦ mulRightInvariantVectorField (b j)) Set.univ := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  exact isLocalFrameOn_of_equiv (mulRightInvariantVectorFieldEquiv I)
    mulRightInvariantVectorFieldEquiv_apply contMDiff_mulRightInvariantVectorField_infty b

end TauCeti
