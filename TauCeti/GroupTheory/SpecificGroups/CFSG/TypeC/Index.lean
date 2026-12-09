/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index

/-!
# The validated indices of the untwisted family `Cₙ(q)`

The classification list carries the untwisted symplectic family `Cₙ(q)` for `n ≥ 3` and odd
characteristic; the rank-two members and characteristic-two overlaps are kept under the `B` name.
This file cuts `Cₙ(q)` out of `TauCeti.ValidLieTypeIndex` via the constructor selector
`TauCeti.LieTypeIndex.IsTypeC` and the validated subtype `TauCeti.TypeCLieIndex`, together with its
introduction form, eliminator, Cartan matrix, rank bound, and odd-characteristic witness.

This file is diagram-level indexing data only: it attaches no carrier, no endomorphism, and no
group, and nothing here asserts that a named group is finite or simple. The carrier and candidate
group are attached in `TauCeti/GroupTheory/SpecificGroups/CFSG/TypeC/Basic.lean`.

## Main definitions

* `TauCeti.LieTypeIndex.IsTypeC` and `TauCeti.TypeCLieIndex`: the constructor selector and the
  subtype of validated indices it cuts out.
* `TauCeti.TypeCLieIndex.of`: the introduction form for a validated type-`C` index.

## Main results

* `TauCeti.LieTypeIndex.not_usesHalfFrobenius_of_isTypeC`: the family lies in
  `TauCeti.GraphTwistedIndex`.
* `TauCeti.TypeCLieIndex.exists_eq_of`: the eliminator matching `of`.
* `TauCeti.TypeCLieIndex.dynkinType_cartanMatrix_apply`, `TauCeti.TypeCLieIndex.three_le_rank`, and
  `TauCeti.TypeCLieIndex.characteristic_ne_two`: the Cartan matrix, rank lower bound, and odd
  characteristic of every validated type-`C` index.

## References

* D. Gorenstein, R. Lyons and R. Solomon, *The Classification of the Finite Simple Groups*,
  Number 1, §2.2, for the range and characteristic conventions on `Cₙ(q)`.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate III, for the numbering of the
  `Cₙ` diagram.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index belongs to the untwisted family `C_r(q)`.

This is a constructor selector, not a mathematical property of a group. The rank, field, and
preferred-representative restrictions come from the enclosing `TauCeti.ValidLieTypeIndex`. -/
abbrev IsTypeC : LieTypeIndex → Prop
  | .C _ _ => True
  | _ => False

instance : DecidablePred IsTypeC := fun d => by
  cases d <;> infer_instance

/-- The untwisted type-C family does not use a half-Frobenius. -/
theorem not_usesHalfFrobenius_of_isTypeC {d : LieTypeIndex} (h : d.IsTypeC) :
    ¬ d.UsesHalfFrobenius := by
  cases d
  case C => simp only [usesHalfFrobenius_iff, not_false_eq_true]
  all_goals contradiction

end LieTypeIndex

/-- A validated index in the untwisted type-`C` family `C_r(q)`.

In particular, its rank is at least three and its characteristic is not two. -/
abbrev TypeCLieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeC}

namespace TypeCLieIndex

open LieTypeIndex (inStandardRange_iff valid_iff)

/-- Introduce a valid type-`C` index. -/
abbrev of (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.C rank q).Valid) :
    TypeCLieIndex :=
  ⟨⟨.C rank q, hvalid⟩, trivial⟩

/-- Every type-C index is an introduction form `of rank q hvalid`. -/
theorem exists_eq_of (d : TypeCLieIndex) :
    ∃ (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.C rank q).Valid),
      d = of rank q hvalid := by
  obtain ⟨⟨d, hvalid⟩, hC⟩ := d
  revert hvalid hC
  cases d
  case C rank q => exact fun hvalid _ => ⟨rank, q, hvalid, rfl⟩
  all_goals exact fun _ hC => False.elim hC

/-- **The Cartan matrix of the diagram a validated type-`C` index names**, entry by entry: it is
the type-`C` Cartan matrix at the index's rank. This is the projection of the introduction form
`TauCeti.TypeCLieIndex.of` through `TauCeti.DynkinType.cartanMatrix_C`, stated on entries rather
than on matrices because the rank occurs in the index types of the two nodes. -/
theorem dynkinType_cartanMatrix_apply (d : TypeCLieIndex) (i j : Fin d.val.rank) :
    d.val.dynkinType.cartanMatrix i j = CartanMatrix.C d.val.rank i j := by
  obtain ⟨rank, q, hvalid, rfl⟩ := d.exists_eq_of
  exact congrFun₂ (DynkinType.cartanMatrix_C rank) i j

/-- The rank of a validated type-`C` index is at least three. -/
theorem three_le_rank (d : TypeCLieIndex) : 3 ≤ d.val.rank := by
  obtain ⟨rank, q, hvalid, rfl⟩ := d.exists_eq_of
  simpa only [ValidLieTypeIndex.rank, ValidLieTypeIndex.dynkinType,
    LieTypeIndex.dynkinType_C, DynkinType.rank_C] using
      ((inStandardRange_iff _).mp ((valid_iff _).mp hvalid).1).1

/-- A validated type-`C` index has characteristic different from two. -/
theorem characteristic_ne_two (d : TypeCLieIndex) : d.val.characteristic ≠ 2 := by
  obtain ⟨rank, q, hvalid, rfl⟩ := d.exists_eq_of
  simpa only [ValidLieTypeIndex.characteristic, LieTypeIndex.characteristic_C] using
    ((inStandardRange_iff _).mp ((valid_iff _).mp hvalid).1).2

end TypeCLieIndex

end TauCeti
