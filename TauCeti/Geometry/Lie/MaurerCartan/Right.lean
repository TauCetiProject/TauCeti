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
# Right translation to the identity and the Maurer–Cartan form

Let `G` be a real Lie group with Lie algebra `𝔤`. The inverse of `mulRightInvariantVectorFieldEquiv`
moves a tangent vector `v` at `g` to the identity by a right translation; for a matrix group it is
`v ↦ v g⁻¹`. As a `𝔤`-valued one-form on `G` it is the right Maurer–Cartan form. This file compares
it with the left Maurer–Cartan form `θ` (`TauCeti.leftMaurerCartanForm`).

## Main results

* `TauCeti.mulRightInvariantVectorFieldEquiv_symm_eq_adjoint_leftMaurerCartanForm`: the right
  translate of `v` to the identity is `Ad_g (θ_g v)`.
* `TauCeti.contMDiff_mulRightInvariantVectorFieldEquiv_symm`: it is a smooth function of `v` on the
  tangent bundle of `G`.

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

/-- Right translation to the identity is the left Maurer–Cartan form followed by the adjoint
action. -/
theorem mulRightInvariantVectorFieldEquiv_symm_eq_adjoint_leftMaurerCartanForm (g : G)
    (v : TangentSpace I g) :
    (mulRightInvariantVectorFieldEquiv I g).symm v =
      Lie.adjointContinuousLinearMap (I := I) g ((leftMaurerCartanForm I G).val g ![v]) := by
  obtain ⟨ξ, rfl⟩ := exists_mulInvariantVectorField_eq (I := I) (G := G) (g := g) v
  rw [Lie.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField,
    leftMaurerCartanForm_apply_mulInvariantVectorField]

/-- **Right translation to the identity is a smooth function on the tangent bundle** of the
group. -/
theorem contMDiff_mulRightInvariantVectorFieldEquiv_symm :
    ContMDiff I.tangent 𝓘(ℝ, E) ∞
      -- `GroupLieAlgebra I G` is the model space `E` by definition.
      (fun v : TangentBundle I G ↦
        show E from (mulRightInvariantVectorFieldEquiv I v.proj).symm v.snd) := by
  refine ((Lie.contMDiff_adjointContinuousLinearMap.comp
    (Bundle.contMDiff_proj (TangentSpace I))).clm_apply
      (leftMaurerCartanForm I G).contMDiff_apply_tangentBundle).congr fun v ↦ ?_
  exact mulRightInvariantVectorFieldEquiv_symm_eq_adjoint_leftMaurerCartanForm v.proj v.snd

end TauCeti
