/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index

/-!
# The validated indices of the graph-twisted exceptional family `²E₆(q)`

The classification list carries two families on the `E₆` diagram: the untwisted `E₆(q)` and the
graph-twisted `²E₆(q)`. This file cuts the graph-twisted family out of `TauCeti.ValidLieTypeIndex`
via the constructor selector `TauCeti.LieTypeIndex.IsTypeTwistedE6` and the subtype
`TauCeti.TypeTwistedE6LieIndex`, and records that every prime-power parameter is valid, its Dynkin
type is `E₆`, and its rank is six.

This file is diagram-level indexing data only: it attaches no carrier, no endomorphism, and no
group, and nothing here asserts that a named group is finite or simple. The doubled minuscule
carrier and candidate group are attached in
`TauCeti/GroupTheory/SpecificGroups/CFSG/TwistedE6/Basic.lean`, and the diagram permutation in
`TauCeti/GroupTheory/SpecificGroups/CFSG/GraphTwisted.lean`.

## Main definitions

* `TauCeti.LieTypeIndex.IsTypeTwistedE6`: the constructor selector for the graph-twisted family
  `²E₆(q)`.
* `TauCeti.TypeTwistedE6LieIndex`: the subtype of validated indices it cuts out, with introduction
  form `TauCeti.TypeTwistedE6LieIndex.of`.

## Main results

* `TauCeti.LieTypeIndex.valid_twistedE6`: every `²E₆(q)` parameter is valid.
* `TauCeti.LieTypeIndex.not_usesHalfFrobenius_of_isTypeTwistedE6`: the family lies in
  `TauCeti.GraphTwistedIndex`.
* `TauCeti.TypeTwistedE6LieIndex.exists_eq_of`, `TauCeti.TypeTwistedE6LieIndex.dynkinType_eq`, and
  `TauCeti.TypeTwistedE6LieIndex.rank_eq_six`: the eliminator, diagram, and rank.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §14, for the classification list this index ranges
  over.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index names the graph-twisted exceptional family `²E₆(q)`.

This is a constructor selector, not a mathematical property of a group. It is false on the
untwisted family `E₆(q)`, which shares the `E₆` diagram but takes the plain Frobenius as its
Steinberg map, and it asserts no finiteness or simplicity. -/
def IsTypeTwistedE6 : LieTypeIndex → Prop
  | .twistedE6 _ => True
  | _ => False

/-- Characterization of the graph-twisted type-`E₆` constructor. -/
@[simp] theorem isTypeTwistedE6_iff (d : LieTypeIndex) : d.IsTypeTwistedE6 ↔
    match d with
    | .twistedE6 _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsTypeTwistedE6 := fun d => by
  cases d <;> rw [isTypeTwistedE6_iff] <;> infer_instance

/-- The family `²E₆(q)` does not use a half-Frobenius: it twists the Frobenius by a diagram
automorphism instead. -/
theorem not_usesHalfFrobenius_of_isTypeTwistedE6 {d : LieTypeIndex} (h : d.IsTypeTwistedE6) :
    ¬ d.UsesHalfFrobenius := by
  cases d <;> simp_all [usesHalfFrobenius_iff]

/-- **Every `²E₆(q)` index is valid.** The `²E₆` row of `InStandardRange` is unrestricted, and no
`²E₆` parameter is a duplicate representative, so the family contributes one classification entry
for each prime power. -/
theorem valid_twistedE6 (q : PrimePower) : (twistedE6 q).Valid := by simp

end LieTypeIndex

/-- A validated index in the graph-twisted exceptional family `²E₆(q)`.

Every `²E₆(q)` is valid, by `TauCeti.LieTypeIndex.valid_twistedE6`, so the outer subtype excludes
nothing here; it is retained so that this family sits inside `TauCeti.ValidLieTypeIndex`, which the
carrier-valued constructions take. The untwisted family `E₆(q)`, which shares the diagram, is not of
this subtype: the two differ by the diagram automorphism their Steinberg maps compose with, and they
are built on different carriers, since the `E₆` diagram symmetry does not act on the
`27`-dimensional minuscule one. -/
abbrev TypeTwistedE6LieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeTwistedE6}

namespace TypeTwistedE6LieIndex

/-- Introduce the index `²E₆(q)`. No validity hypothesis is taken: every `²E₆` parameter is valid
by `TauCeti.LieTypeIndex.valid_twistedE6`. -/
abbrev of (q : PrimePower) : TypeTwistedE6LieIndex :=
  ⟨⟨.twistedE6 q, LieTypeIndex.valid_twistedE6 q⟩,
    (LieTypeIndex.isTypeTwistedE6_iff _).mpr trivial⟩

/-- Every graph-twisted type-`E₆` index is of the introduction form. This is the eliminator
matching `of`, so a consumer never repeats the case split over the other constructors. -/
theorem exists_eq_of (d : TypeTwistedE6LieIndex) : ∃ q : PrimePower, d = of q := by
  obtain ⟨⟨d, hvalid⟩, hd⟩ := d
  revert hvalid hd
  cases d
  case twistedE6 q => exact fun _ _ => ⟨q, rfl⟩
  all_goals exact fun _ hd => ((LieTypeIndex.isTypeTwistedE6_iff _).mp hd).elim

/-- The graph-twisted family `²E₆(q)` is built on the diagram `E₆`. -/
@[simp] theorem dynkinType_eq (d : TypeTwistedE6LieIndex) : d.val.dynkinType = .E6 := by
  obtain ⟨q, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.dynkinType_twistedE6 q

/-- The graph-twisted family `²E₆(q)` has rank six, that being the rank of `E₆`. -/
@[simp] theorem rank_eq_six (d : TypeTwistedE6LieIndex) : d.val.rank = 6 :=
  congrArg DynkinType.rank d.dynkinType_eq

end TypeTwistedE6LieIndex

end TauCeti
