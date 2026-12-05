/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index

/-!
# The validated indices of the untwisted exceptional family `E₆(q)`

The classification list carries two families on the `E₆` diagram: the untwisted `E₆(q)` and the
graph-twisted `²E₆(q)`. This file cuts the untwisted family out of `TauCeti.ValidLieTypeIndex` via
the constructor selector `TauCeti.LieTypeIndex.IsTypeE6` and the subtype `TauCeti.TypeE6LieIndex`,
and records that every prime-power parameter is valid, its Dynkin type is `E₆`, and its rank is
six.

This file is diagram-level indexing data only: it attaches no carrier, no endomorphism, and no
group, and nothing here asserts that a named group is finite or simple. The minuscule carrier and
candidate group are attached in `TauCeti/GroupTheory/SpecificGroups/CFSG/TypeE6/Basic.lean`, and
the diagram permutation in `TauCeti/GroupTheory/SpecificGroups/CFSG/GraphTwisted.lean`.

## Main definitions

* `TauCeti.LieTypeIndex.IsTypeE6`: the constructor selector for the untwisted family `E₆(q)`.
* `TauCeti.TypeE6LieIndex`: the subtype of validated indices it cuts out, with introduction form
  `TauCeti.TypeE6LieIndex.of`.

## Main results

* `TauCeti.LieTypeIndex.valid_E6`: every `E₆(q)` parameter is valid.
* `TauCeti.LieTypeIndex.not_usesHalfFrobenius_of_isTypeE6`: the family lies in
  `TauCeti.GraphTwistedIndex`.
* `TauCeti.TypeE6LieIndex.exists_eq_of`, `TauCeti.TypeE6LieIndex.dynkinType_eq`, and
  `TauCeti.TypeE6LieIndex.rank_eq_six`: the eliminator, diagram, and rank.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §14, for the classification list this index ranges
  over.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index names the untwisted exceptional family `E₆(q)`.

This is a constructor selector, not a mathematical property of a group. It is false on the
graph-twisted family `²E₆(q)`, which shares the `E₆` diagram but takes a different Steinberg map,
and it asserts no finiteness or simplicity. -/
def IsTypeE6 : LieTypeIndex → Prop
  | .E6 _ => True
  | _ => False

/-- Characterization of the untwisted type-`E₆` constructor. -/
@[simp] theorem isTypeE6_iff (d : LieTypeIndex) : d.IsTypeE6 ↔
    match d with
    | .E6 _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsTypeE6 := fun d => by
  cases d <;> rw [isTypeE6_iff] <;> infer_instance

/-- The untwisted family `E₆(q)` does not use a half-Frobenius, so it carries a diagram
automorphism. -/
theorem not_usesHalfFrobenius_of_isTypeE6 {d : LieTypeIndex} (h : d.IsTypeE6) :
    ¬ d.UsesHalfFrobenius := by
  cases d <;> simp_all [usesHalfFrobenius_iff]

/-- **Every `E₆(q)` index is valid.** The `E₆` row of `InStandardRange` is unrestricted, and no
`E₆` parameter is a duplicate representative, so the family contributes one classification entry
for each prime power. -/
theorem valid_E6 (q : PrimePower) : (E6 q).Valid := by simp

end LieTypeIndex

/-- A validated index in the untwisted exceptional family `E₆(q)`.

Every `E₆(q)` is valid, by `TauCeti.LieTypeIndex.valid_E6`, so the outer subtype excludes nothing
here; it is retained so that this family sits inside `TauCeti.ValidLieTypeIndex`, which the
carrier-valued constructions take. The graph-twisted family `²E₆(q)`, which shares the diagram, is
not of this subtype. -/
abbrev TypeE6LieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeE6}

namespace TypeE6LieIndex

/-- Introduce the index `E₆(q)`. No validity hypothesis is taken: every `E₆` parameter is valid by
`TauCeti.LieTypeIndex.valid_E6`. -/
abbrev of (q : PrimePower) : TypeE6LieIndex :=
  ⟨⟨.E6 q, LieTypeIndex.valid_E6 q⟩, (LieTypeIndex.isTypeE6_iff _).mpr trivial⟩

/-- Every untwisted type-`E₆` index is of the introduction form. This is the eliminator matching
`of`, so a consumer never repeats the case split over the other constructors. -/
theorem exists_eq_of (d : TypeE6LieIndex) : ∃ q : PrimePower, d = of q := by
  obtain ⟨⟨d, hvalid⟩, hd⟩ := d
  revert hvalid hd
  cases d
  case E6 q => exact fun _ _ => ⟨q, rfl⟩
  all_goals exact fun _ hd => ((LieTypeIndex.isTypeE6_iff _).mp hd).elim

/-- The untwisted family `E₆(q)` is built on the diagram `E₆`. -/
@[simp] theorem dynkinType_eq (d : TypeE6LieIndex) : d.val.dynkinType = .E6 := by
  obtain ⟨q, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.dynkinType_E6 q

/-- The untwisted family `E₆(q)` has rank six, that being the rank of `E₆`. -/
@[simp] theorem rank_eq_six (d : TypeE6LieIndex) : d.val.rank = 6 :=
  congrArg DynkinType.rank d.dynkinType_eq

end TypeE6LieIndex

end TauCeti
