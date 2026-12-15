/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.NormalClosure
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.SignChangeCentralizer
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Order

/-!
# Simplicity of the first Conway group

Let `Co₀` be the isometry group of the Leech lattice `Λ` and `Co₁ = Co₀ / {±1}` the first Conway
group. This file proves that a normal subgroup of `Co₀` lies in `{±1}` or is all of `Co₀`, and
deduces that `Co₁` is simple.

The proof combines two facts about the monomial subgroup `N = 2¹² : M₂₄` of `Co₀`, the group of
the isometries that permute the coordinates by an automorphism of the extended binary Golay code
and change the signs on a codeword. Let `K` be a normal subgroup of `Co₀`.

* If `K ⊓ N` lies in `{±1}`, then so does `K`
  (`TauCeti.Sporadic.Co0.le_zpowers_neg_of_inf_monomialSubgroup_le`): a nontrivial normal subgroup
  of `Co₁` contains a nontrivial element centralized by a group of sign changes of index at most
  two in the image of `2¹²`, and such an element is monomial.
* If `K` contains a monomial isometry other than `±1`, then `K` is everything
  (`TauCeti.Sporadic.Co0.eq_top_of_normal_of_mem_monomialSubgroup`): the simplicity of `M₂₄` and
  commutators with sign changes put `N` inside `K`, a braid relation puts Conway's isometry `ξ`
  of the standard sextet inside `K`, and `N` and `ξ` generate `Co₀`.

A normal subgroup of `Co₁` pulls back to a normal subgroup of `Co₀`, so it is trivial or
everything. The group `Co₁` is nontrivial because it has `4157776806543360000` elements
(`TauCeti.Sporadic.card_Co1`).

The group `Co₁` also acts irreducibly on `Λ / 2Λ`
(`TauCeti.Sporadic.Co1.instIsIrreducibleModTwo`). Simplicity and this irreducibility are the two
hypotheses on the quotient in the list of the normal subgroups of an extension of a simple group
by an extraspecial group (`Subgroup.Normal.eq_bot_or_eq_map_center_ker_or_eq_ker_or_eq_top`),
whose motivating case is the centralizer `2^{1+24}.Co₁` of an involution of the Monster.

The results are about the group `Co₁` defined from the Leech lattice. They do not identify it
with a group given by generators and relations.

## Main results

* `TauCeti.Sporadic.Co0.le_zpowers_neg_or_eq_top_of_normal`: a normal subgroup of `Co₀` lies in
  `{±1}` or is `⊤`.
* `TauCeti.Sporadic.isSimpleGroup_Co1`: the first Conway group `Co₁` is simple.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, third edition,
  Springer, 1999, Chapter 10, §3.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice

/-- **The normal subgroups of `Co₀`.** A normal subgroup of the isometry group of the Leech
lattice lies in `{±1}` or is the whole group. -/
theorem Co0.le_zpowers_neg_or_eq_top_of_normal (K : Subgroup Co0) [K.Normal] :
    K ≤ Subgroup.zpowers (Isometry.neg leechLattice) ∨ K = ⊤ := by
  by_cases h : K ⊓ monomialSubgroup ≤ Subgroup.zpowers (Isometry.neg leechLattice)
  · exact Or.inl (le_zpowers_neg_of_inf_monomialSubgroup_le h)
  · obtain ⟨g, ⟨hgK, hgN⟩, hg⟩ := not_le_iff_exists_mem_notMem.mp h
    rw [Isometry.mem_zpowers_neg_iff, not_or] at hg
    exact Or.inr (eq_top_of_normal_of_mem_monomialSubgroup hgK hgN hg.1 hg.2)

/-- **The first Conway group `Co₁` is simple.** Here `Co₁` is the quotient of the isometry group
`Co₀` of the Leech lattice by `{±1}`. -/
instance isSimpleGroup_Co1 : IsSimpleGroup Co1 where
  exists_pair_ne :=
    (Finite.one_lt_card_iff_nontrivial.mp (by rw [card_Co1]; norm_num)).exists_pair_ne
  eq_bot_or_eq_top_of_normal K hK := by
    have hsurj := QuotientGroup.mk'_surjective (Subgroup.zpowers (Isometry.neg leechLattice))
    refine (Co0.le_zpowers_neg_or_eq_top_of_normal (K.comap (QuotientGroup.mk' _))).imp
      (fun h ↦ ?_) fun h ↦ Subgroup.comap_injective hsurj (h.trans (Subgroup.comap_top _).symm)
    rwa [← Subgroup.map_comap_eq_self_of_surjective hsurj K, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']

end TauCeti.Sporadic
