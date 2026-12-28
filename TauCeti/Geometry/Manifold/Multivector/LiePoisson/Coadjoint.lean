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
(`TauCeti.Lie.CoadjointModule.isPoissonMap_smul`): it is dual to `Ad_{g⁻¹}`, an automorphism of the
Lie algebra.

## References

* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 10.1 and Chapter 14 (the Lie–Poisson bracket and the
  coadjoint action).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.Lie.CoadjointModule

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The coadjoint action is by Poisson diffeomorphisms.** For `g ∈ G`, the diffeomorphism
`a ↦ g • a` of `𝔤*` is a Poisson map for the positive Lie–Poisson structure. -/
theorem isPoissonMap_smul (g : G) :
    MultivectorField.IsPoissonMap
      (Diffeomorph.smul I 𝓘(ℝ, CoadjointModule I G) ∞ g).toContMDiffMap
      (MultivectorField.liePoisson (dualEquiv I G))
      (MultivectorField.liePoisson (dualEquiv I G)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine MultivectorField.isPoissonMap_liePoisson (dualEquiv I G) (dualEquiv I G)
    (tangentAd (I := I) g⁻¹ : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I G) _ fun a ξ ↦ ?_
  refine (DFunLike.congr_fun (dualEquiv_smul g a) ξ).trans ?_
  rw [coadjointRepresentation_apply]
  exact congrArg _ (tangentAd_apply g⁻¹ ξ).symm

end TauCeti.Lie.CoadjointModule
