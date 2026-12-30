/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField.Character

/-!
# Combinations of weights of characters are fixed by the coadjoint action

The real weight `L_χ = Im (dχ)` of a continuous character `χ : G → U(1)` of a Lie group
(`ContinuousMonoidHom.groupLieAlgebraWeight`) is invariant under the adjoint action, since `χ` is
constant on conjugacy classes. Hence every real linear combination of such weights is a covector
fixed by the coadjoint representation
(`TauCeti.Lie.coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight`). These are the
covectors whose pairing with a curvature form is computed by the first Chern classes of the lines of
the characters.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Combinations of weights of characters are coadjoint-fixed.** If a covector `ν` is a real
combination `∑ᵢ tᵢ L_{χᵢ}` of the real weights of finitely many continuous characters
`χᵢ : G → U(1)`, then every element of `G` fixes `ν` under the coadjoint action. -/
theorem coadjointRepresentation_eq_self_of_eq_sum_groupLieAlgebraWeight
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {ι : Type*} {s : Finset ι} {χ : ι → G →ₜ* Circle}
    {t : ι → ℝ} (hν : (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ) =
      ∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I) (g : G) :
    coadjointRepresentation ℝ I G g ν = ν := by
  have hw (Y : E) : (∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I)
      (adjointContinuousLinearMap (I := I) g⁻¹ Y) =
        (∑ i ∈ s, t i • (χ i).groupLieAlgebraWeight I) Y := by
    -- `Ad(g⁻¹) Y` lies in `GroupLieAlgebra I G`, which is `E` only up to unfolding, so `rw`
    -- cannot rewrite the left side: chain the generic `sum_apply` and `smul_apply` instead.
    refine (sum_apply s _ _).trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (sum_apply s (fun i ↦ t i • (χ i).groupLieAlgebraWeight I) Y).symm)
    exact (smul_apply _ _ _).trans ((congrArg (t i • ·)
      ((χ i).groupLieAlgebraWeight_adjointContinuousLinearMap g⁻¹ Y)).trans
        (smul_apply _ _ _).symm)
  refine LinearMap.ext fun X ↦ ?_
  rw [coadjointRepresentation_apply, ← toContinuousLinearMap_dual_apply,
    ← toContinuousLinearMap_dual_apply ν, hν]
  exact hw X

end TauCeti.Lie
