/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index

/-!
# The validated indices of the type-`A` families

The classification list carries two families on the type-`A` diagram: the untwisted linear family
`Aₙ(q)` and the graph-twisted unitary family `²Aₙ(q)`. This file cuts those two families out of
`TauCeti.ValidLieTypeIndex` via the constructor selector `TauCeti.LieTypeIndex.IsTypeA` and the
validated subtype `TauCeti.TypeALieIndex`, together with its two introduction forms and matching
eliminator.

This file is indexing data only: it attaches no carrier, no endomorphism, and no group, and nothing
here asserts that a named group is finite or simple. The small-field and duplicate-representative
exclusions come from the enclosing `TauCeti.ValidLieTypeIndex`. The carrier and Steinberg maps for
both families are attached in `TauCeti/GroupTheory/SpecificGroups/CFSG/TypeA/Basic.lean`, and their
diagram permutations in `TauCeti/GroupTheory/SpecificGroups/CFSG/GraphTwisted.lean`.

## Main definitions

* `TauCeti.LieTypeIndex.IsTypeA`: the constructor selector for the two type-`A` families.
* `TauCeti.TypeALieIndex`: the subtype of validated indices it cuts out, with introduction forms
  `TauCeti.TypeALieIndex.ofA` and `TauCeti.TypeALieIndex.ofTwistedA`.

## Main results

* `TauCeti.LieTypeIndex.not_usesHalfFrobenius_of_isTypeA`: neither type-`A` family uses a
  half-Frobenius, so both lie in `TauCeti.GraphTwistedIndex`.
* `TauCeti.TypeALieIndex.exists_eq_ofA_or_exists_eq_ofTwistedA`: every validated type-`A` index is
  one of the two introduction forms.

## References

* D. Gorenstein, R. Lyons and R. Solomon, *The Classification of the Finite Simple Groups*,
  Number 1, §2.2, for the family names and small-parameter exclusions.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index belongs to one of the two type-A families, `A_r(q)` or `²A_r(q)`.

This is a constructor selector, not a mathematical property of a group. The small-field and
duplicate-representative restrictions come from the enclosing `TauCeti.ValidLieTypeIndex`; no
finiteness or simplicity is asserted here. -/
def IsTypeA : LieTypeIndex → Prop
  | .A _ _ | .twistedA _ _ => True
  | _ => False

/-- Characterization of the two type-A constructors. -/
@[simp] theorem isTypeA_iff (d : LieTypeIndex) : d.IsTypeA ↔
    match d with
    | .A _ _ | .twistedA _ _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsTypeA := fun d => by
  cases d <;> rw [isTypeA_iff] <;> infer_instance

/-- Neither type-A family uses a half-Frobenius, so both carry a diagram automorphism. -/
theorem not_usesHalfFrobenius_of_isTypeA {d : LieTypeIndex} (h : d.IsTypeA) :
    ¬ d.UsesHalfFrobenius := by
  cases d <;> simp_all [usesHalfFrobenius_iff]

end LieTypeIndex

/-- A validated index in one of the two type-A families `A_r(q)` and `²A_r(q)`.

The outer subtype is important: a raw type-A constructor with an excluded rank or field parameter
is not a `TypeALieIndex`. -/
abbrev TypeALieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeA}

namespace TypeALieIndex

/-- Introduce a valid untwisted type-A index. -/
abbrev ofA (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.A rank q).Valid) :
    TypeALieIndex :=
  ⟨⟨.A rank q, hvalid⟩, (LieTypeIndex.isTypeA_iff _).mpr trivial⟩

/-- Introduce a valid graph-twisted type-A index. -/
abbrev ofTwistedA (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.twistedA rank q).Valid) :
    TypeALieIndex :=
  ⟨⟨.twistedA rank q, hvalid⟩, (LieTypeIndex.isTypeA_iff _).mpr trivial⟩

/-- Every type-A index is one of the two introduction forms. This is the eliminator matching `ofA`
and `ofTwistedA`, so a consumer never repeats the case split over the other constructors. -/
theorem exists_eq_ofA_or_exists_eq_ofTwistedA (d : TypeALieIndex) :
    (∃ (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.A rank q).Valid),
        d = ofA rank q hvalid) ∨
      ∃ (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.twistedA rank q).Valid),
        d = ofTwistedA rank q hvalid := by
  obtain ⟨⟨d, hvalid⟩, hA⟩ := d
  revert hvalid hA
  cases d
  case A rank q => exact fun hvalid _ => .inl ⟨rank, q, hvalid, rfl⟩
  case twistedA rank q => exact fun hvalid _ => .inr ⟨rank, q, hvalid, rfl⟩
  all_goals exact fun _ hA => ((LieTypeIndex.isTypeA_iff _).mp hA).elim

end TypeALieIndex

end TauCeti
