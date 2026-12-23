/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.TangentBundle

/-!
# The right Maurer–Cartan map

Let `G` be a real Lie group with Lie algebra `𝔤`. The **right Maurer–Cartan map** at `g`
(`TauCeti.rightMaurerCartanMap I g`) moves a tangent vector `v` at `g` to the identity by a right
translation; for a matrix group it is `v ↦ v g⁻¹`. In terms of the left Maurer–Cartan form `θ`
(`TauCeti.leftMaurerCartanForm`) it is `v ↦ Ad_g (θ_g v)`, which is how it is defined here.

It takes the value `ξ` on the right-invariant vector field of `ξ`
(`TauCeti.rightMaurerCartanMap_mulRightInvariantVectorField`), it is invariant under right
translations (`TauCeti.rightMaurerCartanMap_mfderiv_mul_right`), and it is a smooth function on the
tangent bundle of `G` (`TauCeti.contMDiff_rightMaurerCartanMap`).

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4 (invariant vector fields and the canonical one-form of a Lie group).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I) in
/-- The **right Maurer–Cartan map** at `g`, which moves a tangent vector `v` at `g` to the identity
by a right translation: it is `Ad_g (θ_g v)` for the left Maurer–Cartan form `θ`, and takes the
value `ξ` on the right-invariant vector field of `ξ`
(`TauCeti.rightMaurerCartanMap_mulRightInvariantVectorField`). -/
def rightMaurerCartanMap (g : G) : TangentSpace I g →L[ℝ] GroupLieAlgebra I G :=
  (Lie.adjointContinuousLinearMap (I := I) g).comp
    (SmoothForm.degreeOneEquiv (leftMaurerCartanForm I G) g)

/-- The right Maurer–Cartan map is the left Maurer–Cartan form followed by the adjoint action. -/
theorem rightMaurerCartanMap_apply (g : G) (v : TangentSpace I g) :
    rightMaurerCartanMap I g v =
      Lie.adjointContinuousLinearMap (I := I) g ((leftMaurerCartanForm I G).val g ![v]) :=
  congrArg (Lie.adjointContinuousLinearMap (I := I) g)
    (SmoothForm.degreeOneEquiv_apply_apply_vec (leftMaurerCartanForm I G) g v)

/-- The right Maurer–Cartan map takes the value `Ad_g ξ` at `g` on the left-invariant vector field
of `ξ`. -/
@[simp]
theorem rightMaurerCartanMap_mulInvariantVectorField (ξ : GroupLieAlgebra I G) (g : G) :
    rightMaurerCartanMap I g (mulInvariantVectorField ξ g) =
      Lie.adjointContinuousLinearMap (I := I) g ξ := by
  rw [rightMaurerCartanMap_apply, leftMaurerCartanForm_apply_mulInvariantVectorField]

/-- The right Maurer–Cartan map takes the value `ξ` on the right-invariant vector field of `ξ`. -/
@[simp]
theorem rightMaurerCartanMap_mulRightInvariantVectorField (ξ : GroupLieAlgebra I G) (g : G) :
    rightMaurerCartanMap I g (mulRightInvariantVectorField ξ g) = ξ := by
  rw [rightMaurerCartanMap_apply, leftMaurerCartanForm_apply_mulRightInvariantVectorField,
    Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv]

/-- The right Maurer–Cartan map is invariant under right translations. -/
@[simp]
theorem rightMaurerCartanMap_mfderiv_mul_right (g h : G) (v : TangentSpace I g) :
    rightMaurerCartanMap I (g * h) (mfderiv I I (· * h) g v) = rightMaurerCartanMap I g v := by
  obtain ⟨ξ, rfl⟩ := exists_mulInvariantVectorField_eq (I := I) (G := G) (g := g) v
  rw [Lie.mfderiv_mul_right_mulInvariantVectorField, rightMaurerCartanMap_mulInvariantVectorField,
    rightMaurerCartanMap_mulInvariantVectorField, Lie.adjointContinuousLinearMap_mul,
    ContinuousLinearMap.comp_apply,
    Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv]

/-- **The right Maurer–Cartan map is a smooth function on the tangent bundle** of the group. -/
theorem contMDiff_rightMaurerCartanMap :
    ContMDiff I.tangent 𝓘(ℝ, E) ∞
      -- `GroupLieAlgebra I G` is the model space `E` by definition.
      (fun v : TangentBundle I G ↦ show E from rightMaurerCartanMap I v.proj v.snd) := by
  refine ((Lie.contMDiff_adjointContinuousLinearMap.comp
    (Bundle.contMDiff_proj (TangentSpace I))).clm_apply
      (leftMaurerCartanForm I G).contMDiff_apply_tangentBundle).congr fun v ↦ ?_
  exact rightMaurerCartanMap_apply v.proj v.snd

end TauCeti
