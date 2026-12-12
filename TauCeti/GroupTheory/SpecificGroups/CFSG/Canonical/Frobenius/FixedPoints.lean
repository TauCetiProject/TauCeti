/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.Frobenius
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius

/-!
# Fixed points of the Frobenius on the canonical ambient group

For a valid Lie-type index `d` with Dynkin type `t`, characteristic `p` and field order
`q = p ^ e`, the canonical ambient group is the group of points of the simply connected Chevalley
group scheme `G_sc(t)` over the algebraic closure `K` of the prime field. This file identifies
the fixed points of its `q`-power Frobenius with the rational points: the chosen embedding of
the field with `q` elements into `K` induces an isomorphism
`G_sc(t)(𝔽_q) ≃* G_sc(t)(K)^{Frob_q}`. This is the finite-field model of the fixed points of an
ordinary index on the canonical carrier. The fixed points of every nontrivial power of the
Frobenius form a finite group.

No comparison with the represented family carriers is made here, and no generation theorem
for the canonical ambient group is used. The fixed points of the canonical Steinberg map of a
graph-twisted index are in `TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.Graph.FixedPoints`.

## Main definitions

* `TauCeti.ValidLieTypeIndex.chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius`: the
  isomorphism `G_sc(t)(𝔽_q) ≃* G_sc(t)(K)^{Frob_q}`.

## Main results

* `TauCeti.ValidLieTypeIndex.finite_fixedSubgroup_canonicalFrobenius`: the fixed points of every
  nontrivial canonical Frobenius form a finite group.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
-/

public section

namespace TauCeti.ValidLieTypeIndex

open DynkinType

noncomputable section

variable (d : ValidLieTypeIndex)

/-- **The fixed points of a nontrivial canonical Frobenius form a finite group.** -/
theorem finite_fixedSubgroup_canonicalFrobenius {k : ℕ} (hk : k ≠ 0) :
    Finite ↥(fixedSubgroup (d.canonicalFrobenius k)) := by
  rw [canonicalFrobenius_def]
  exact (d.dynkinType.scChevalleyDatum
    d.dynkinType_valid).finite_fixedSubgroup_frobenius_of_isDomain
      d.characteristic k d.Closure d.characteristic_prime.ne_one hk

/-- **The rational points are the Frobenius-fixed points of the canonical ambient group.** The
chosen embedding of the field with `q` elements into the closure induces an isomorphism from
`G_sc(t)(𝔽_q)` onto the subgroup of the canonical ambient group fixed by the `q`-power
Frobenius. -/
def chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius :
    d.dynkinType.chevalleyGroup d.dynkinType_valid
        (GaloisField d.characteristic d.fieldExponent) ≃*
      ↥(fixedSubgroup (d.canonicalFrobenius d.fieldExponent)) :=
  ((d.dynkinType.scChevalleyDatum d.dynkinType_valid).pointsMulEquivFixedSubgroupFrobenius
      d.galoisFieldEmbedding.injective d.range_galoisFieldEmbedding_eq_frobeniusFixedSubring).trans
    (MulEquiv.subgroupCongr
      (congrArg fixedSubgroup (d.canonicalFrobenius_def d.fieldExponent).symm))

/-- The isomorphism onto the Frobenius-fixed points applies the chosen embedding of the field
with `q` elements to every matrix entry. -/
@[simp]
theorem coe_chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius_apply
    (g : d.dynkinType.chevalleyGroup d.dynkinType_valid
      (GaloisField d.characteristic d.fieldExponent)) :
    (d.chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius g : d.CanonicalAmbientGroup) =
      ((d.dynkinType.scChevalleyDatum d.dynkinType_valid).pointsPresentation
          (GaloisField d.characteristic d.fieldExponent)).map
        ((d.dynkinType.scChevalleyDatum d.dynkinType_valid).pointsPresentation d.Closure)
        d.galoisFieldEmbedding g := by
  rw [chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius]
  -- Evaluate the composite, drop the relabelling of the fixed subgroup, then apply the datum
  -- evaluation lemma. The canonical ambient group is the datum point group only up to unfolding,
  -- so these are composed as terms rather than rewritten.
  exact (congrArg Subtype.val (MulEquiv.trans_apply _ _ g)).trans
    ((MulEquiv.subgroupCongr_apply _ _).trans
      ((d.dynkinType.scChevalleyDatum
        d.dynkinType_valid).coe_pointsMulEquivFixedSubgroupFrobenius_apply
          d.galoisFieldEmbedding.injective d.range_galoisFieldEmbedding_eq_frobeniusFixedSubring g))

/-- The inverse of the isomorphism reads a Frobenius-fixed point of the canonical ambient group
as a point over the field with `q` elements: applying the chosen embedding to its matrix entries
returns the point one started from. -/
@[simp]
theorem map_chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius_symm_apply
    (y : ↥(fixedSubgroup (d.canonicalFrobenius d.fieldExponent))) :
    ((d.dynkinType.scChevalleyDatum d.dynkinType_valid).pointsPresentation
          (GaloisField d.characteristic d.fieldExponent)).map
        ((d.dynkinType.scChevalleyDatum d.dynkinType_valid).pointsPresentation d.Closure)
        d.galoisFieldEmbedding (d.chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius.symm y) =
      (y : d.CanonicalAmbientGroup) := by
  rw [← d.coe_chevalleyGroupMulEquivFixedSubgroupCanonicalFrobenius_apply,
    MulEquiv.apply_symm_apply]

end

end TauCeti.ValidLieTypeIndex
