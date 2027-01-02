/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Module
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal

/-!
# The infinitesimal adjoint action

The infinitesimal action of the Lie algebra `𝔤` of a Lie group `G` on `𝔤` itself, induced by the
adjoint action of `G`, is the Lie bracket: `ξ_𝔤 X = ⁅ξ, X⁆`
(`TauCeti.Lie.AdjointModule.fundamentalLinearMap_eq_lie`; `fundamentalLinearMap_of` for a bracket
given as a bilinear map on the model space).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 20.27.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Lie.AdjointModule

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The identification of the Lie algebra of `G` with its adjoint module commutes with the
derivative of a map into the Lie algebra, read in the model space `E` of `G`. -/
theorem mvfderiv_of_apply {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] (f : M → E) (x : M)
    (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ of (I := I) (G := G) (f y)) x v =
      of (I := I) (G := G) (mvfderiv IM f x v) :=
  -- The Lie algebra of `G` has the normed space structure of the model space `E`.
  (show E ≃L[ℝ] AdjointModule I G from of).mvfderiv_comp_apply f x v

/-- **The infinitesimal adjoint action is the Lie bracket**: an element `ξ` of the Lie algebra of
`G` acts on the adjoint module by `X ↦ ⁅ξ, X⁆`. -/
@[simp]
theorem fundamentalLinearMap_eq_lie (ξ : GroupLieAlgebra I G) (X : AdjointModule I G) :
    fundamentalLinearMap I G (AdjointModule I G) ξ X = ⁅of ξ, X⁆ := by
  obtain ⟨X, rfl⟩ := of.surjective X
  have horbit : (fun g : G ↦ g • of (I := I) (G := G) X) = fun g ↦ of (tangentAd (I := I) g X) :=
    funext fun g ↦ by rw [smul_of, tangentAd_apply]
  rw [fundamentalLinearMap_apply, horbit, ← of_lie]
  exact (mvfderiv_of_apply (I := I) (G := G) _ 1 ξ).trans
    (congrArg of (mvfderiv_tangentAd_apply_one ξ X))

/-- The infinitesimal adjoint action in the model space `E` of `G`: if `β` is the Lie bracket, read
as a bilinear map on `E`, then `a` acts on the element `z` of the adjoint module by `β a z`. -/
theorem fundamentalLinearMap_of {β : E →L[ℝ] E →L[ℝ] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) (a z : GroupLieAlgebra I G) :
    fundamentalLinearMap I G (AdjointModule I G) a (of z) = of (I := I) (G := G) (β a z) := by
  rw [fundamentalLinearMap_eq_lie, hβ, of_lie]

end TauCeti.Lie.AdjointModule
