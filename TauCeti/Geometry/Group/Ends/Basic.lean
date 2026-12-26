/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Generators
public import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic
public import TauCeti.Combinatorics.SimpleGraph.Ends.Basic
import TauCeti.Combinatorics.SimpleGraph.Cayley.Constructions
import TauCeti.Combinatorics.SimpleGraph.Ends.BoxProd

/-!
# Ends of a finitely generated group

The number of ends of a group `G` for a generating family `P` is the number of ends of the Cayley
graph of `P`, an element of `ℕ∞`. A group is one-ended if it has exactly one end for some finite
generating set.

For finite families, the number of ends does not depend on the family, since it is a quasi-isometry
invariant. That theorem is not proved here. So `P.numberOfEnds` keeps the family `P` in the
notation, and the results that conclude one-endedness of a group start from one finite family.

## Main definitions

* `Group.Generators.numberOfEnds P`: the number of ends of the Cayley graph of `P`.
* `Group.IsOneEnded G`: the group `G` has one end for some finite generating set.

## Main results

* `Group.Generators.numberOfEnds_eq_iSup`: the number of ends is the supremum of the numbers of
  infinite components of the Cayley graph outside finite sets.
* `Group.Generators.numberOfEnds_eq_zero_iff`: a group has no ends if and only if it is finite.
* `TauCeti.exists_end_apply_eq_of_infinite_mulCayley`: in the Cayley graph of an infinite set, every
  component outside a finite set is chosen by some end.
* `Group.IsOneEnded.prod`: the product of two infinite finitely generated groups is one-ended.
* `MulEquiv.isOneEnded_iff`: one-endedness is invariant under group isomorphisms.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Definitions 9.3, 9.6 and 9.8.
-/

public section

open SimpleGraph

namespace TauCeti

variable {G H : Type*} [Group G] [Group H]

/-- In the Cayley graph of an infinite set, every component outside a finite set is chosen by some
end. -/
@[to_additive /-- In the additive Cayley graph of an infinite set, every component outside a finite
set is chosen by some end. -/]
theorem exists_end_apply_eq_of_infinite_mulCayley {S : Set G} (hS : S.Infinite) {K : Finset G}
    (C : (mulCayley S).ComponentCompl K) : ∃ e : (mulCayley S).end, e.val (.op K) = C := by
  refine exists_end_apply_eq_of_forall_infinite_neighborSet (fun g ↦ Set.encard_eq_top_iff.1 ?_) C
  rw [encard_neighborSet_mulCayley, Set.encard_eq_top_iff]
  exact (hS.mono Set.subset_union_left).sdiff (Set.finite_singleton 1)

/-- The union of the generating sets `S × {1}` and `{1} × T` of `G × H` gives exactly one end, if
`S` and `T` generate the infinite groups `G` and `H`. The generating sets may be infinite. -/
@[to_additive card_end_addCayley_prod_eq_one
/-- The union of the generating sets `S × {0}` and `{0} × T` of `G × H` gives exactly one end, if
`S` and `T` generate the infinite additive groups `G` and `H`. The generating sets may be
infinite. -/]
theorem card_end_mulCayley_prod_eq_one [Infinite G] [Infinite H] {S : Set G} {T : Set H}
    (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤) :
    ENat.card (mulCayley (S ×ˢ {1} ∪ {1} ×ˢ T)).end = 1 := by
  rw [mulCayley_prod_eq_boxProd]
  exact card_end_boxProd_eq_one ((connected_mulCayley_iff S).2 hS).preconnected
    ((connected_mulCayley_iff T).2 hT).preconnected

end TauCeti

namespace Group

variable {G H ι κ : Type*} [Group G] [Group H]

namespace Generators

variable (P : Generators G ι)

/-- The **number of ends** of a group for the generating family `P`: the number of ends of the
Cayley graph of `P`, which is `⊤` if there are infinitely many. -/
@[to_additive /-- The **number of ends** of an additive group for the generating family `P`: the
number of ends of the additive Cayley graph of `P`, which is `⊤` if there are infinitely many. -/]
noncomputable def numberOfEnds : ℕ∞ :=
  ENat.card (mulCayley (Set.range P.val)).end

/-- The number of ends for a generating family is that of its Cayley graph. -/
@[to_additive /-- The number of ends for an additive generating family is that of its Cayley
graph. -/]
theorem numberOfEnds_eq_card_end :
    P.numberOfEnds = ENat.card (mulCayley (Set.range P.val)).end := by
  rw [numberOfEnds]

/-- The number of ends for a generating set is that of its Cayley graph. -/
@[to_additive /-- The number of ends for an additive generating set is that of its Cayley graph. -/]
theorem numberOfEnds_ofSet {S : Set G} (hS : Subgroup.closure S = ⊤) :
    (ofSet hS).numberOfEnds = ENat.card (mulCayley S).end := by
  rw [numberOfEnds_eq_card_end, ofSet_val, Subtype.range_coe]

/-- The number of ends depends only on the set of generators. -/
@[to_additive /-- The number of ends depends only on the set of additive generators. -/]
theorem numberOfEnds_eq_of_range_eq (Q : Generators G κ) (h : Set.range P.val = Set.range Q.val) :
    P.numberOfEnds = Q.numberOfEnds := by
  rw [numberOfEnds_eq_card_end, numberOfEnds_eq_card_end, h]

/-- Reindexing a generating family along a surjection does not change the number of ends. -/
@[to_additive (attr := simp) /-- Reindexing an additive generating family along a surjection does
not change the number of ends. -/]
theorem numberOfEnds_reindex {f : κ → ι} (hf : Function.Surjective f) :
    (P.reindex hf).numberOfEnds = P.numberOfEnds :=
  numberOfEnds_eq_of_range_eq _ _ (by rw [reindex_val, hf.range_comp])

/-- In the Cayley graph of a finite generating family, every finite set of vertices leaves finitely
many components. -/
@[to_additive /-- In the Cayley graph of a finite additive generating family, every finite set of
vertices leaves finitely many components. -/]
instance [Finite (Set.range P.val)] (K : Finset G) :
    Finite ((mulCayley (Set.range P.val)).ComponentCompl K) :=
  finite_componentCompl_of_finite
    ((TauCeti.connected_mulCayley_iff _).2 P.closure_eq_top).preconnected
    (TauCeti.finite_neighborSet_mulCayley (Set.toFinite _)) K.finite_toSet

/-- **The number of ends of a group.** The number of ends is the supremum, over all finite sets `K`
of group elements, of the number of infinite components of the Cayley graph outside `K`. The
generating family may be infinite. -/
@[to_additive /-- **The number of ends of an additive group.** The number of ends is the supremum,
over all finite sets `K` of group elements, of the number of infinite components of the additive
Cayley graph outside `K`. The generating family may be infinite. -/]
theorem numberOfEnds_eq_iSup : P.numberOfEnds =
    ⨆ K : Finset G, ((mulCayley (Set.range P.val)).infiniteComponentCompl K).encard := by
  rw [numberOfEnds_eq_card_end]
  rcases (Set.range P.val).finite_or_infinite with hfin | hinf
  · have := hfin.to_subtype
    exact card_end_eq_iSup _
  · exact (card_end_le_iSup _).antisymm <| iSup_le fun K ↦
      encard_infiniteComponentCompl_le_card_end fun C _ ↦
        TauCeti.exists_end_apply_eq_of_infinite_mulCayley hinf C

/-- **A group has no ends if and only if it is finite.** The generating family may be infinite. -/
@[to_additive (attr := simp) /-- **An additive group has no ends if and only if it is finite.** The
generating family may be infinite. -/]
theorem numberOfEnds_eq_zero_iff : P.numberOfEnds = 0 ↔ Finite G := by
  rw [numberOfEnds_eq_card_end]
  refine ⟨fun h ↦ ?_, fun _ ↦ card_end_eq_zero_of_finite _⟩
  rcases (Set.range P.val).finite_or_infinite with hfin | hinf
  · have := hfin.to_subtype
    exact (card_end_eq_zero_iff _).1 h
  · obtain ⟨e, -⟩ := TauCeti.exists_end_apply_eq_of_infinite_mulCayley hinf (K := ∅)
      (componentComplMk _ (v := 1) (by simp))
    exact ((ENat.card_eq_zero_iff_empty _).1 h).elim e

/-- The number of ends is preserved by a group isomorphism. -/
@[to_additive (attr := simp) /-- The number of ends is preserved by an isomorphism of additive
groups. -/]
theorem numberOfEnds_map_mulEquiv (e : G ≃* H) :
    (P.map (e : G →* H) e.surjective).numberOfEnds = P.numberOfEnds := by
  rw [numberOfEnds_eq_card_end, numberOfEnds_eq_card_end]
  refine (Iso.card_end_eq ⟨e.toEquiv, fun {g h} ↦ ?_⟩).symm
  simp [mulCayley_adj', ← map_mul]

end Generators
end Group

/-- An additive group is *one-ended* if it has exactly one end for some finite generating set. -/
class AddGroup.IsOneEnded (G : Type*) [AddGroup G] : Prop where
  /-- For some finite generating set there is exactly one end. -/
  exists_numberOfEnds_eq (G) : ∃ (S : Set G) (hS : AddSubgroup.closure S = ⊤),
    S.Finite ∧ (AddGroup.Generators.ofSet hS).numberOfEnds = 1

namespace Group

variable {G H ι κ : Type*} [Group G] [Group H]

/-- A group is *one-ended* if it has exactly one end for some finite generating set. -/
@[to_additive AddGroup.IsOneEnded]
class IsOneEnded (G : Type*) [Group G] : Prop where
  /-- For some finite generating set there is exactly one end. -/
  exists_numberOfEnds_eq (G) : ∃ (S : Set G) (hS : Subgroup.closure S = ⊤),
    S.Finite ∧ (Generators.ofSet hS).numberOfEnds = 1

/-- A group that has exactly one end for a finite generating family is one-ended. -/
@[to_additive AddGroup.Generators.isOneEnded
/-- An additive group that has exactly one end for a finite generating family is
one-ended. -/]
theorem Generators.isOneEnded [Finite ι] (P : Generators G ι) (h : P.numberOfEnds = 1) :
    IsOneEnded G where
  exists_numberOfEnds_eq := ⟨_, P.closure_eq_top, Set.finite_range _,
    (P.numberOfEnds_eq_of_range_eq _ Subtype.range_coe.symm).symm.trans h⟩

/-- A group is one-ended if and only if it has a finite generating set whose Cayley graph has
exactly one end. -/
@[to_additive AddGroup.isOneEnded_iff_exists_card_end_eq_one
/-- An additive group is one-ended if and only if it has a finite generating set whose Cayley graph
has exactly one end. -/]
theorem isOneEnded_iff_exists_card_end_eq_one : IsOneEnded G ↔
    ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧ ENat.card (mulCayley S).end = 1 := by
  constructor
  · rintro ⟨S, hS, hfin, h⟩
    exact ⟨S, hfin, hS, Generators.numberOfEnds_ofSet hS ▸ h⟩
  · rintro ⟨S, hfin, hS, h⟩
    exact ⟨S, hS, hfin, (Generators.numberOfEnds_ofSet hS).trans h⟩

/-- One-ended groups are finitely generated. -/
@[to_additive /-- One-ended additive groups are finitely generated. -/]
instance [h : IsOneEnded G] : IsMulFG G := by
  obtain ⟨S, hS, hfin, -⟩ := h.exists_numberOfEnds_eq
  have := hfin.to_subtype
  exact (Generators.ofSet hS).fg

/-- One-ended groups are infinite. -/
@[to_additive /-- One-ended additive groups are infinite. -/]
instance IsOneEnded.infinite [h : IsOneEnded G] : Infinite G := by
  obtain ⟨S, hS, -, h⟩ := h.exists_numberOfEnds_eq
  rw [← not_finite_iff_infinite, ← (Generators.ofSet hS).numberOfEnds_eq_zero_iff, h]
  exact one_ne_zero

/-- **The product of two infinite finitely generated groups is one-ended.** -/
@[to_additive AddGroup.IsOneEnded.prod
/-- **The product of two infinite finitely generated additive groups is one-ended.** -/]
instance IsOneEnded.prod [Infinite G] [Infinite H] [hG : IsMulFG G] [hH : IsMulFG H] :
    IsOneEnded (G × H) := by
  obtain ⟨m, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 hG
  obtain ⟨n, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.1 hH
  refine isOneEnded_iff_exists_card_end_eq_one.2 ⟨_, ?_, ?_,
    TauCeti.card_end_mulCayley_prod_eq_one P.closure_eq_top Q.closure_eq_top⟩
  · exact ((Set.finite_range _).prod (Set.finite_singleton 1)).union
      ((Set.finite_singleton 1).prod (Set.finite_range _))
  · rw [← TauCeti.connected_mulCayley_iff, TauCeti.mulCayley_prod_eq_boxProd]
    exact ((TauCeti.connected_mulCayley_iff _).2 P.closure_eq_top).boxProd
      ((TauCeti.connected_mulCayley_iff _).2 Q.closure_eq_top)

end Group

namespace MulEquiv

variable {G H : Type*} [Group G] [Group H]

open Group

/-- A group isomorphic to a one-ended group is one-ended. -/
@[to_additive AddEquiv.isOneEnded
/-- An additive group isomorphic to a one-ended one is one-ended. -/]
theorem isOneEnded (e : G ≃* H) [h : IsOneEnded G] : IsOneEnded H := by
  obtain ⟨S, hS, hfin, h⟩ := h.exists_numberOfEnds_eq
  have := hfin.to_subtype
  exact ((Generators.ofSet hS).map (e : G →* H) e.surjective).isOneEnded
    ((Generators.numberOfEnds_map_mulEquiv _ e).trans h)

/-- One-endedness is invariant under group isomorphisms. -/
@[to_additive AddEquiv.isOneEnded_iff
/-- One-endedness is invariant under isomorphisms of additive groups. -/]
theorem isOneEnded_iff (e : G ≃* H) : IsOneEnded G ↔ IsOneEnded H :=
  ⟨fun _ ↦ e.isOneEnded, fun _ ↦ e.symm.isOneEnded⟩

end MulEquiv
