/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Geometry.Lie.UniversalCover
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.CompactRealForm.Commute
import TauCeti.Geometry.Lie.Adjoint.AdjointGroup
import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.Geometry.Lie.Covering
import TauCeti.Geometry.Lie.Prod

/-!
# The real rank of a Lie group

The *real rank* of a finite-dimensional real Lie group `G` with semisimple Lie algebra is the real
rank `LieAlgebra.realRank` of its Lie algebra: the dimension of a maximal abelian subspace of the
`-1`-eigenspace `𝔭` of a Cartan involution. A group has *higher rank* if its real rank is at least
`2`. If the Lie algebra is not semisimple, it has no Cartan involution and the real rank is `0`.

The real rank only depends on the Lie algebra, so it is the same for two groups related by a
homomorphism that is a local homeomorphism (`TauCeti.Lie.groupRealRank_eq_of_isLocalHomeomorph`).
This covers isomorphisms, coverings such as the universal cover, inclusions of open subgroups, and
quotients by discrete normal subgroups. In each case the manifold structures on the two groups are
arbitrary, since a homomorphism of finite-dimensional real Lie groups that is a local homeomorphism
is a local diffeomorphism. An open subgroup, for instance, may carry the charts of `G` or the
charts of the closed-subgroup theorem. A discrete normal subgroup of a connected group is central,
so for connected groups the quotients are those by discrete central subgroups.

The real rank is additive over products of groups with semisimple Lie algebras, and it is the sum of
the real ranks of the simple ideals of the Lie algebra. For a group with
semisimple Lie algebra it is `0` exactly when the Killing form is negative definite. Every compact
group has real rank `0`, and conversely a connected group with semisimple Lie algebra and real rank
`0` is compact, whatever its centre. Connectedness is needed for the converse: `ℤ × SU(2)` has real
rank `0` and is not compact.

## Main definitions

* `TauCeti.Lie.groupRealRank`: the real rank of a real Lie group.
* `TauCeti.Lie.IsHigherRank`: the real rank is at least `2`.

## Main results

* `TauCeti.Lie.groupRealRank_eq_of_isLocalHomeomorph`: invariance under homomorphisms that are local
  homeomorphisms, with the special cases `TauCeti.Lie.groupRealRank_congr` (isomorphisms),
  `TauCeti.Lie.groupRealRank_eq_of_isCoveringMap` (coverings),
  `TauCeti.Lie.groupRealRank_universalCover` (the universal cover),
  `TauCeti.Lie.groupRealRank_of_isOpen` (open subgroups) and
  `TauCeti.Lie.groupRealRank_quotient` (quotients by discrete normal subgroups).
* `TauCeti.Lie.groupRealRank_prod`: additivity over products.
* `TauCeti.Lie.groupRealRank_eq_sum_atoms`: the real rank is the sum of the real ranks of the simple
  ideals of the Lie algebra.
* `TauCeti.Lie.groupRealRank_eq_zero_iff_killingForm_neg`: for a group with semisimple Lie
  algebra, the real rank is `0` exactly when the Killing form is negative definite.
* `TauCeti.Lie.groupRealRank_eq_zero_of_not_isSemisimple`: the real rank is `0` when the Lie algebra
  is not semisimple.
* `TauCeti.Lie.groupRealRank_eq_zero_of_compactSpace`: a compact group has real rank `0`.
* `TauCeti.Lie.groupRealRank_eq_zero_iff_compactSpace`: a connected group with semisimple Lie
  algebra has real rank `0` exactly when it is compact.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Topology
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable (I G) in
/-- The **real rank** of a real Lie group with semisimple Lie algebra: the real rank of its Lie
algebra. It is `0` when the Lie algebra is not semisimple. -/
noncomputable def groupRealRank : ℕ :=
  realRank (LeftInvariantDerivation I G)

variable (I G) in
/-- The real rank of a real Lie group is the real rank of its Lie algebra. -/
theorem groupRealRank_def : groupRealRank I G = realRank (LeftInvariantDerivation I G) :=
  (rfl)

variable (I G) in
/-- A real Lie group whose Lie algebra is not semisimple has real rank `0`. -/
theorem groupRealRank_eq_zero_of_not_isSemisimple
    (h : ¬IsSemisimple ℝ (LeftInvariantDerivation I G)) : groupRealRank I G = 0 :=
  realRank_eq_zero_of_not_isSemisimple h

variable (I G) in
/-- A real Lie group with semisimple Lie algebra has **higher rank** if its real rank is at
least `2`. -/
def IsHigherRank : Prop :=
  2 ≤ groupRealRank I G

theorem isHigherRank_iff : IsHigherRank I G ↔ 2 ≤ groupRealRank I G :=
  Iff.rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-! ### Invariance -/

variable (I I') in
/-- **The real rank is a local invariant**: two real Lie groups related by a homomorphism that is a
local homeomorphism have the same real rank. -/
theorem groupRealRank_eq_of_isLocalHomeomorph (f : G →* G') (hf : IsLocalHomeomorph f) :
    groupRealRank I G = groupRealRank I' G' :=
  have hd := f.isLocalDiffeomorph_of_isLocalHomeomorph I I' hf
  realRank_congr (lieEquivOfIsLocalDiffeomorphAt
    { f with contMDiff_toFun := hd.contMDiff } (hd 1))

variable (I I') in
/-- Isomorphic real Lie groups have the same real rank. -/
theorem groupRealRank_congr (e : G ≃ₜ* G') : groupRealRank I G = groupRealRank I' G' :=
  groupRealRank_eq_of_isLocalHomeomorph I I' e.toMulEquiv.toMonoidHom
    e.toHomeomorph.isLocalHomeomorph

variable (I I') in
/-- The source and target of a covering homomorphism of real Lie groups have the same real rank. -/
theorem groupRealRank_eq_of_isCoveringMap (f : G →* G') (hf : IsCoveringMap f) :
    groupRealRank I G = groupRealRank I' G' :=
  groupRealRank_eq_of_isLocalHomeomorph I I' f hf.isLocalHomeomorph

variable (I I') in
/-- An open subgroup of a real Lie group has the same real rank as the group, for any Lie group
structure on the subgroup that induces the subspace topology. -/
theorem groupRealRank_of_isOpen {U : Subgroup G} (hU : IsOpen (U : Set G)) [ChartedSpace H' U]
    [LieGroup I' ∞ U] : groupRealRank I' U = groupRealRank I G :=
  groupRealRank_eq_of_isLocalHomeomorph I' I U.subtype
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph

variable (I I') in
/-- The quotient of a real Lie group by a discrete normal subgroup has the same real rank as the
group, for any Lie group structure on the quotient that induces the quotient topology. -/
theorem groupRealRank_quotient (N : Subgroup G) [N.Normal] (hN : IsDiscrete (N : Set G))
    [ChartedSpace H' (G ⧸ N)] [LieGroup I' ∞ (G ⧸ N)] :
    groupRealRank I' (G ⧸ N) = groupRealRank I G :=
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  (groupRealRank_eq_of_isCoveringMap I I' (QuotientGroup.mk' N)
    (N.isQuotientCoveringMap hN).isCoveringMap).symm

variable (I G) in
/-- The universal cover of a real Lie group has the same real rank as the group. -/
@[simp]
theorem groupRealRank_universalCover [IsTopologicalGroup G] [LocallyPathConnectedSpace G]
    [SemilocallySimplyConnectedSpace G] :
    groupRealRank I (UniversalCover (1 : G)) = groupRealRank I G :=
  realRank_congr (UniversalCover.lieEquivProjHom I G)

/-! ### Products -/

variable (I G I' G') in
/-- **The real rank is additive over products** of real Lie groups with semisimple Lie algebras. -/
@[simp]
theorem groupRealRank_prod [IsSemisimple ℝ (LeftInvariantDerivation I G)]
    [IsSemisimple ℝ (LeftInvariantDerivation I' G')] :
    groupRealRank (I.prod I') (G × G') = groupRealRank I G + groupRealRank I' G' :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := I'.t2Space_of_lieGroup ∞ (G := G')
  (realRank_congr prodLieEquiv).trans realRank_prod

/-! ### Simple ideals -/

variable (I G) in
/-- **The real rank of a real Lie group with semisimple Lie algebra is the sum of the real ranks of
the simple ideals of the Lie algebra.** There are finitely many simple ideals
(`LieAlgebra.IsSemisimple.finite_atoms`), so `Fintype.ofFinite` supplies the `Fintype` instance. -/
theorem groupRealRank_eq_sum_atoms [IsSemisimple ℝ (LeftInvariantDerivation I G)]
    [Fintype {J : LieIdeal ℝ (LeftInvariantDerivation I G) // IsAtom J}] :
    groupRealRank I G = ∑ J : {J : LieIdeal ℝ (LeftInvariantDerivation I G) // IsAtom J},
      realRank (J : LieIdeal ℝ (LeftInvariantDerivation I G)) :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  (groupRealRank_def I G).trans realRank_eq_sum_atoms

/-! ### Real rank zero -/

/-- A real Lie group with semisimple Lie algebra has real rank `0` exactly when the Killing form of
its Lie algebra is negative definite. -/
theorem groupRealRank_eq_zero_iff_killingForm_neg
    [IsSemisimple ℝ (LeftInvariantDerivation I G)] :
    groupRealRank I G = 0 ↔ ∀ X : LeftInvariantDerivation I G, X ≠ 0 →
      killingForm ℝ (LeftInvariantDerivation I G) X X < 0 :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  let ⟨_, hθ⟩ := exists_isCartanInvolution (LeftInvariantDerivation I G)
  realRank_eq_zero_iff_of_isCartanInvolution hθ

variable (I G) in
omit [FiniteDimensional ℝ E] in
/-- A compact real Lie group has real rank `0`. The model space need not be assumed
finite-dimensional, since this follows from compactness. -/
@[simp]
theorem groupRealRank_eq_zero_of_compactSpace [CompactSpace G] : groupRealRank I G = 0 := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := FiniteDimensional.of_locallyCompact_manifold (𝕜 := ℝ) G I
  by_cases h : IsSemisimple ℝ (LeftInvariantDerivation I G)
  · exact realRank_eq_zero_of_killingForm_neg fun _ ↦
      LeftInvariantDerivation.killingForm_self_neg_of_center_eq_bot (center_eq_bot ℝ _)
  · exact groupRealRank_eq_zero_of_not_isSemisimple I G h

/-- **A connected real Lie group with semisimple Lie algebra has real rank `0` exactly when it is
compact**, whatever its centre: both conditions say that the Killing form is negative definite. -/
theorem groupRealRank_eq_zero_iff_compactSpace [ConnectedSpace G]
    [IsSemisimple ℝ (LeftInvariantDerivation I G)] :
    groupRealRank I G = 0 ↔ CompactSpace G := by
  rw [groupRealRank_eq_zero_iff_killingForm_neg, compactSpace_iff_killingForm_neg (I := I)]

end TauCeti.Lie
