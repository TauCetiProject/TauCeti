/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Prod
public import TauCeti.Geometry.Lie.Subgroup.Immersed.Existence
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.Geometry.Lie.Subgroup.Immersed.Naturality

/-!
# Connected immersed subgroups of a product of Lie groups

Let `G` and `G'` be second-countable finite-dimensional real Lie groups. For a Lie subalgebra `S` of
the Lie algebra of `G` with connected immersed subgroup `K_S`
(`LieSubalgebra.integralLeafSubgroup`), the subgroup `K_S × 1` of `G × G'` is the connected immersed
subgroup of the image of `S` under the inclusion of the first factor, and likewise for the second
factor. For ideals these images are described by `TauCeti.Lie.map_lieMap_inl_eq_comap_prodLieEquiv`
and `TauCeti.Lie.map_lieMap_inr_eq_comap_prodLieEquiv`.

## Main results

* `LieSubalgebra.integralLeafSubgroup_prod_bot`: the subgroup `K_S × 1`.
* `LieSubalgebra.bot_prod_integralLeafSubgroup`: the subgroup `1 × K_S`.
-/

public section

open TauCeti.Lie
open scoped ContDiff Manifold

namespace LieSubalgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe w w'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {G' : Type w'} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  [SecondCountableTopology G']

variable (I' G') in
/-- The subgroup `K_S × 1` of `G × G'` is the integral leaf subgroup of the image of `S` under the
inclusion of the first factor. -/
theorem integralLeafSubgroup_prod_bot (S : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    (S.integralLeafSubgroup (I := I)).prod (⊥ : Subgroup G') =
      (S.map (lieMap (ContMDiffMonoidMorphism.inl (I' := I') (G' := G')))).integralLeafSubgroup
        (I := I.prod I') := by
  rw [← map_integralLeafSubgroup, ContMDiffMonoidMorphism.toMonoidHom_inl, Subgroup.map_inl]

variable (I G) in
/-- The subgroup `1 × K_S` of `G × G'` is the integral leaf subgroup of the image of `S` under the
inclusion of the second factor. -/
theorem bot_prod_integralLeafSubgroup (S : LieSubalgebra ℝ (LeftInvariantDerivation I' G')) :
    (⊥ : Subgroup G).prod (S.integralLeafSubgroup (I := I')) =
      (S.map (lieMap (ContMDiffMonoidMorphism.inr (I := I) (G := G)))).integralLeafSubgroup
        (I := I.prod I') := by
  rw [← map_integralLeafSubgroup, ContMDiffMonoidMorphism.toMonoidHom_inr, Subgroup.map_inr]

end LieSubalgebra
