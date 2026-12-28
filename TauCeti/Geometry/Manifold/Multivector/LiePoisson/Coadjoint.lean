/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Module
public import TauCeti.Geometry.Manifold.Multivector.LiePoisson.Basic

/-!
# The coadjoint action preserves the Lie–Poisson structure

Let `G` be a real Lie group with finite-dimensional model and Lie algebra `𝔤 = GroupLieAlgebra I G`.
The coadjoint module `TauCeti.Lie.CoadjointModule I G` is the dual `𝔤*` as a smooth `G`-manifold,
identified with the algebraic dual by `TauCeti.Lie.CoadjointModule.dualEquiv`. So it carries the
positive Lie–Poisson structure `TauCeti.MultivectorField.liePoisson`, whose linear functions satisfy
`{ℓ_ξ, ℓ_η} = ℓ_⁅ξ, η⁆` for the bracket of `GroupLieAlgebra I G`.

The coadjoint action `g • a = a ∘ Ad_{g⁻¹}` is by Poisson diffeomorphisms of this structure
(`TauCeti.Lie.CoadjointModule.liePoisson_poissonBracket_comp_smul`): it is dual to `Ad_{g⁻¹}`, an
automorphism of the Lie algebra.

## References

* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 10.1 and Chapter 14 (the Lie–Poisson bracket and the
  coadjoint action).
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff

namespace TauCeti.Lie.CoadjointModule

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I G) in
/-- The coadjoint module as the algebraic dual of the Lie algebra of `G`. -/
def dualEquiv : CoadjointModule I G ≃ₗ[ℝ] Dual ℝ (GroupLieAlgebra I G) :=
  (of (I := I) (G := G)).symm.toLinearEquiv ≪≫ₗ
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).symm

/-- An element of the coadjoint module, read in the algebraic dual, has the same values. -/
theorem dualEquiv_apply (a : CoadjointModule I G) (ξ : GroupLieAlgebra I G) :
    dualEquiv I G a ξ = of.symm a ξ :=
  (rfl)

variable [LieGroup I ∞ G]

/-- The action on the coadjoint module is the coadjoint representation on the algebraic dual. -/
theorem dualEquiv_smul (g : G) (a : CoadjointModule I G) :
    dualEquiv I G (g • a) = coadjointRepresentation ℝ I G g (dualEquiv I G a) :=
  coe_of_symm_smul g a

/-- **The coadjoint action is by Poisson diffeomorphisms.** For `g ∈ G`, pulling functions on `𝔤*`
back along the coadjoint action of `g` preserves the positive Lie–Poisson bracket. -/
theorem liePoisson_poissonBracket_comp_smul (g : G)
    (f h : C^∞⟮𝓘(ℝ, CoadjointModule I G), CoadjointModule I G; ℝ⟯) :
    (MultivectorField.liePoisson (dualEquiv I G)).poissonBracket
        (f.comp (Diffeomorph.smul I 𝓘(ℝ, CoadjointModule I G) ∞ g).toContMDiffMap)
        (h.comp (Diffeomorph.smul I 𝓘(ℝ, CoadjointModule I G) ∞ g).toContMDiffMap) =
      ((MultivectorField.liePoisson (dualEquiv I G)).poissonBracket f h).comp
        (Diffeomorph.smul I 𝓘(ℝ, CoadjointModule I G) ∞ g).toContMDiffMap := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine MultivectorField.liePoisson_poissonBracket_comp (dualEquiv I G) (dualEquiv I G)
    (tangentAd (I := I) g⁻¹ : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I G) _ (fun a ξ ↦ ?_) f h
  refine (DFunLike.congr_fun (dualEquiv_smul g a) ξ).trans ?_
  rw [coadjointRepresentation_apply]
  exact congrArg _ (tangentAd_apply g⁻¹ ξ).symm

end TauCeti.Lie.CoadjointModule
