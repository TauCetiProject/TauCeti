/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TauCeti.Algebra.Lie.Killing.CompactIdeal.NoCompactFactors
public import TauCeti.Geometry.Lie.RealRank
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.NoCompactFactors
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Geometry.Lie.Covering
import TauCeti.Geometry.Lie.Prod

/-!
# Real Lie groups with no compact factors

Let `G` be a finite-dimensional real Lie group with semisimple Lie algebra `𝔤`, and let
`𝔤 = ⨁ 𝔤ᵢ` be the decomposition of `𝔤` into its simple ideals. The real rank of `G` is the sum of
the real ranks of the `𝔤ᵢ`, and a summand is zero exactly when the Killing form of `𝔤ᵢ` is negative
definite. The group has *no compact factors* if this happens for no `i`, that is, if every simple
ideal has positive real rank.

The connected Lie subgroups of `G` with Lie algebras `𝔤ᵢ` are the almost-simple factors of the
identity component of `G`. This file states the condition through the Lie algebras `𝔤ᵢ` and does not
construct these subgroups. Like the real rank, the condition is invariant under homomorphisms that
are local homeomorphisms.

## Main definitions

* `TauCeti.Lie.HasNoCompactFactors`: no simple ideal of the Lie algebra has negative definite
  Killing form.

## Main results

* `TauCeti.Lie.groupRealRank_eq_sum_atoms`: the real rank is the sum of the real ranks of the simple
  ideals of the Lie algebra.
* `TauCeti.Lie.hasNoCompactFactors_iff_forall_realRank_pos`: no compact factors means that every
  simple ideal has positive real rank.
* `TauCeti.Lie.hasNoCompactFactors_iff_of_isLocalHomeomorph`: invariance under homomorphisms that
  are local homeomorphisms, with the special cases `TauCeti.Lie.hasNoCompactFactors_congr`
  (isomorphisms), `TauCeti.Lie.hasNoCompactFactors_iff_of_isCoveringMap` (coverings),
  `TauCeti.Lie.hasNoCompactFactors_universalCover_iff` (the universal cover),
  `TauCeti.Lie.hasNoCompactFactors_iff_of_isOpen` (open subgroups) and
  `TauCeti.Lie.hasNoCompactFactors_quotient_iff` (quotients by discrete normal subgroups).
* `TauCeti.Lie.hasNoCompactFactors_prod_iff`: products.
* `TauCeti.Lie.hasNoCompactFactors_iff_subsingleton_of_compactSpace`: a compact group with
  semisimple Lie algebra has no compact factors only when its Lie algebra is zero.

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
/-- A real Lie group with semisimple Lie algebra has **no compact factors** if no simple ideal of
its Lie algebra has negative definite Killing form (`LieAlgebra.HasNoCompactFactors`). -/
def HasNoCompactFactors : Prop :=
  LieAlgebra.HasNoCompactFactors ℝ (LeftInvariantDerivation I G)

/-- A real Lie group has no compact factors exactly when its Lie algebra has none. -/
theorem hasNoCompactFactors_iff :
    HasNoCompactFactors I G ↔ LieAlgebra.HasNoCompactFactors ℝ (LeftInvariantDerivation I G) :=
  Iff.rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-! ### The simple ideals and the real rank -/

section SimpleIdeals

variable [IsSemisimple ℝ (LeftInvariantDerivation I G)]

variable (I G) in
/-- **The real rank of a real Lie group with semisimple Lie algebra is the sum of the real ranks of
the simple ideals of the Lie algebra.** There are finitely many simple ideals
(`LieAlgebra.IsSemisimple.finite_atoms`), so `Fintype.ofFinite` supplies the `Fintype` instance. -/
theorem groupRealRank_eq_sum_atoms
    [Fintype {J : LieIdeal ℝ (LeftInvariantDerivation I G) // IsAtom J}] :
    groupRealRank I G = ∑ J : {J : LieIdeal ℝ (LeftInvariantDerivation I G) // IsAtom J},
      realRank (J : LieIdeal ℝ (LeftInvariantDerivation I G)) :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  (groupRealRank_def I G).trans realRank_eq_sum_atoms

/-- **A real Lie group with semisimple Lie algebra has no compact factors exactly when every simple
ideal of the Lie algebra has positive real rank.** -/
theorem hasNoCompactFactors_iff_forall_realRank_pos : HasNoCompactFactors I G ↔
    ∀ J : LieIdeal ℝ (LeftInvariantDerivation I G), IsAtom J → 0 < realRank J :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  LieAlgebra.hasNoCompactFactors_iff_forall_realRank_pos

/-- The real rank of a real Lie group with semisimple Lie algebra and no compact factors is at least
the number of simple ideals of the Lie algebra. -/
theorem HasNoCompactFactors.card_atoms_le_groupRealRank (h : HasNoCompactFactors I G) :
    Nat.card {J : LieIdeal ℝ (LeftInvariantDerivation I G) // IsAtom J} ≤ groupRealRank I G :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  groupRealRank_def I G ▸ (hasNoCompactFactors_iff.mp h).card_atoms_le_realRank

/-- A real Lie group with nonzero semisimple Lie algebra and no compact factors has positive real
rank. -/
theorem HasNoCompactFactors.groupRealRank_pos [Nontrivial (LeftInvariantDerivation I G)]
    (h : HasNoCompactFactors I G) : 0 < groupRealRank I G :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  groupRealRank_def I G ▸ (hasNoCompactFactors_iff.mp h).realRank_pos

/-- A compact real Lie group with semisimple Lie algebra has no compact factors exactly when its Lie
algebra is zero. -/
theorem hasNoCompactFactors_iff_subsingleton_of_compactSpace [CompactSpace G] :
    HasNoCompactFactors I G ↔ Subsingleton (LeftInvariantDerivation I G) := by
  refine ⟨fun h ↦ not_nontrivial_iff_subsingleton.mp fun _ ↦
    h.groupRealRank_pos.ne' (groupRealRank_eq_zero_of_compactSpace I G), fun _ ↦ ?_⟩
  exact hasNoCompactFactors_iff.mpr hasNoCompactFactors_of_subsingleton

end SimpleIdeals

/-! ### Invariance -/

variable (I I') in
/-- **Having no compact factors is a local invariant**: of two real Lie groups related by a
homomorphism that is a local homeomorphism, either both or neither have no compact factors. -/
theorem hasNoCompactFactors_iff_of_isLocalHomeomorph (f : G →* G') (hf : IsLocalHomeomorph f) :
    HasNoCompactFactors I G ↔ HasNoCompactFactors I' G' :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have hd := f.isLocalDiffeomorph_of_isLocalHomeomorph I I' hf
  (lieEquivOfIsLocalDiffeomorphAt
    { f with contMDiff_toFun := hd.contMDiff } (hd 1)).hasNoCompactFactors_iff

variable (I I') in
/-- Of two isomorphic real Lie groups, either both or neither have no compact factors. -/
theorem hasNoCompactFactors_congr (e : G ≃ₜ* G') :
    HasNoCompactFactors I G ↔ HasNoCompactFactors I' G' :=
  hasNoCompactFactors_iff_of_isLocalHomeomorph I I' e.toMulEquiv.toMonoidHom
    e.toHomeomorph.isLocalHomeomorph

variable (I I') in
/-- The source of a covering homomorphism of real Lie groups has no compact factors exactly when the
target has none. -/
theorem hasNoCompactFactors_iff_of_isCoveringMap (f : G →* G') (hf : IsCoveringMap f) :
    HasNoCompactFactors I G ↔ HasNoCompactFactors I' G' :=
  hasNoCompactFactors_iff_of_isLocalHomeomorph I I' f hf.isLocalHomeomorph

variable (I I') in
/-- An open subgroup of a real Lie group has no compact factors exactly when the group has none, for
any Lie group structure on the subgroup that induces the subspace topology. -/
theorem hasNoCompactFactors_iff_of_isOpen {U : Subgroup G} (hU : IsOpen (U : Set G))
    [ChartedSpace H' U] [LieGroup I' ∞ U] :
    HasNoCompactFactors I' U ↔ HasNoCompactFactors I G :=
  hasNoCompactFactors_iff_of_isLocalHomeomorph I' I U.subtype
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph

variable (I I') in
/-- The quotient of a real Lie group by a discrete normal subgroup has no compact factors exactly
when the group has none, for any Lie group structure on the quotient that induces the quotient
topology. -/
theorem hasNoCompactFactors_quotient_iff (N : Subgroup G) [N.Normal]
    (hN : IsDiscrete (N : Set G)) [ChartedSpace H' (G ⧸ N)] [LieGroup I' ∞ (G ⧸ N)] :
    HasNoCompactFactors I' (G ⧸ N) ↔ HasNoCompactFactors I G :=
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  (hasNoCompactFactors_iff_of_isCoveringMap I I' (QuotientGroup.mk' N)
    (N.isQuotientCoveringMap hN).isCoveringMap).symm

/-- The universal cover of a real Lie group has no compact factors exactly when the group has
none. -/
@[simp]
theorem hasNoCompactFactors_universalCover_iff [IsTopologicalGroup G] [LocallyPathConnectedSpace G]
    [SemilocallySimplyConnectedSpace G] :
    HasNoCompactFactors I (UniversalCover (1 : G)) ↔ HasNoCompactFactors I G :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  (UniversalCover.lieEquivProjHom I G).symm.hasNoCompactFactors_iff.symm

/-! ### Products -/

/-- **A product of real Lie groups with semisimple Lie algebras has no compact factors exactly when
neither factor has any.** -/
@[simp]
theorem hasNoCompactFactors_prod_iff [IsSemisimple ℝ (LeftInvariantDerivation I G)]
    [IsSemisimple ℝ (LeftInvariantDerivation I' G')] :
    HasNoCompactFactors (I.prod I') (G × G') ↔
      HasNoCompactFactors I G ∧ HasNoCompactFactors I' G' :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := I'.t2Space_of_lieGroup ∞ (G := G')
  prodLieEquiv.symm.hasNoCompactFactors_iff.symm.trans LieAlgebra.hasNoCompactFactors_prod_iff

end TauCeti.Lie
