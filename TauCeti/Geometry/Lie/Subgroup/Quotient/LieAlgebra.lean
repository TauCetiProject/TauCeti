/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra.GroupLieAlgebra
public import TauCeti.Geometry.Lie.Subgroup.Quotient

/-!
# The Lie algebra of `K` as the vertical space of `G → G ⧸ K`

Let `K` be a closed subgroup of a finite-dimensional Lie group `G`, with Lie algebra
`𝔨 = TauCeti.Lie.lieSubalgebraOfSubgroup K` inside the left-invariant derivations, and projection
`π : G → G ⧸ K`. The kernel of `dπ_g` is the left translate `d(L_g)(𝔨)`, where `𝔨` is read in
`T_1 G` by evaluation at the identity. In particular `𝔨 = ker dπ_1`.

## Main results

* `Subgroup.ker_mfderiv_quotientMk_eq_mulInvariantDistribution_map`: `ker dπ_g = d(L_g)(𝔨)`.
* `Subgroup.ker_mfderiv_quotientMk_one`: `ker dπ_1 = 𝔨`, and its elementwise form
  `Subgroup.mfderiv_quotientMk_one_eq_zero_iff`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 21.17
  (the homogeneous space construction theorem).
-/

public section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {K : Subgroup G} (hK : IsClosed (K : Set G))

/-- **The vertical space of `G → G ⧸ K` at `g` is the left translate of the Lie algebra of `K`**,
for the Lie algebra `𝔨` of `K` read in `T_1 G` by evaluation at the identity. -/
theorem ker_mfderiv_quotientMk_eq_mulInvariantDistribution_map (g : G) :
    letI := quotientChartedSpaceOfIsClosed I hK
    (mfderiv I 𝓘(ℝ, QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) g).ker =
      mulInvariantDistribution ((Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) g := by
  refine ker_mfderiv_quotientMk_eq_mulInvariantDistribution hK (fun ξ hξ t ↦ ?_)
    (LinearEquiv.finrank_map_eq _ _) g
  have h := (Lie.mem_lieSubalgebraOfSubgroup hK).1 (Lie.mem_map_lieSubalgebraOfSubgroup_iff.1 hξ) t
  rwa [lieExp_eq_mulInvariantExp, map_smul, ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    LieEquiv.apply_symm_apply] at h

/-- **The Lie algebra of `K` is the vertical space of `G → G ⧸ K` at the identity.** -/
theorem ker_mfderiv_quotientMk_one :
    letI := quotientChartedSpaceOfIsClosed I hK
    (mfderiv I 𝓘(ℝ, QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) 1).ker =
      (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap := by
  rw [ker_mfderiv_quotientMk_eq_mulInvariantDistribution_map hK, mulInvariantDistribution_one]

/-- A left-invariant derivation `X` is in the Lie algebra of `K` exactly when its value at the
identity is vertical for the projection `G → G ⧸ K`. -/
theorem mfderiv_quotientMk_one_eq_zero_iff {X : LeftInvariantDerivation I G} :
    letI := quotientChartedSpaceOfIsClosed I hK
    mfderiv I 𝓘(ℝ, QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) 1
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint X) = 0 ↔
      X ∈ Lie.lieSubalgebraOfSubgroup (I := I) K := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply, ← ContinuousLinearMap.coe_coe,
    ← LinearMap.mem_ker, ker_mfderiv_quotientMk_one hK,
    Lie.mem_map_lieSubalgebraOfSubgroup_iff, LieEquiv.symm_apply_apply]

end Subgroup
