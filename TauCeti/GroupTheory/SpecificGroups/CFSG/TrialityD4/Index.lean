/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.Index

/-!
# The validated indices of the triality-twisted family `³D₄(q)`

The classification list carries the triality-twisted family `³D₄(q)` on the `D₄` diagram, whose
Steinberg map composes the `q`-power Frobenius with the order-three diagram symmetry. Every
prime-power parameter is valid, so the family contributes one classification entry for each prime
power.

This file cuts that family out of `TauCeti.ValidLieTypeIndex` via the constructor selector
`TauCeti.LieTypeIndex.IsTypeTrialityD4` and the subtype `TauCeti.TypeTrialityD4LieIndex`, embeds it
into `TauCeti.TypeDDiagramLieIndex`, and records its diagram (`D₄`) and rank (`4`).

This file is diagram-level indexing data only: it attaches no carrier, no endomorphism, and no
group, and nothing here asserts that a named group is finite or simple. The tripled carrier and
candidate group are attached in `TauCeti/GroupTheory/SpecificGroups/CFSG/TrialityD4/Basic.lean`,
and the diagram permutation in `TauCeti/GroupTheory/SpecificGroups/CFSG/GraphTwisted.lean`.

## Main definitions

* `TauCeti.LieTypeIndex.IsTypeTrialityD4` and `TauCeti.TypeTrialityD4LieIndex`: the constructor
  selector and the subtype of validated indices it cuts out.
* `TauCeti.TypeTrialityD4LieIndex.of` and `TauCeti.TypeTrialityD4LieIndex.toTypeDDiagramLieIndex`:
  the introduction form and the embedding into the shared type-`D` diagram index subtype.

## Main results

* `TauCeti.LieTypeIndex.valid_trialityD4`: every `³D₄(q)` parameter is valid.
* `TauCeti.TypeTrialityD4LieIndex.exists_eq_of`, `TauCeti.TypeTrialityD4LieIndex.dynkinType_eq`,
  and `TauCeti.TypeTrialityD4LieIndex.rank_eq_four`: the eliminator, diagram, and rank.

## References

* D. Gorenstein, R. Lyons and R. Solomon, *The Classification of the Finite Simple Groups*,
  Number 1, §2.2, for the family name and small-field parameter convention.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index names the triality-twisted family `³D₄(q)`.

This is a constructor selector, not a mathematical property of a group. Its matrix realization is
over `𝔽_(q³)`, `q` again being the small field parameter. -/
def IsTypeTrialityD4 : LieTypeIndex → Prop
  | .trialityD4 _ => True
  | _ => False

/-- Characterization of the triality-twisted constructor. -/
@[simp] theorem isTypeTrialityD4_iff (d : LieTypeIndex) : d.IsTypeTrialityD4 ↔
    match d with
    | .trialityD4 _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsTypeTrialityD4 := fun d => by
  cases d <;> rw [isTypeTrialityD4_iff] <;> infer_instance

/-- **Every `³D₄(q)` index is valid.** The triality row of `InStandardRange` is unrestricted, and
no triality parameter is a duplicate representative, so the family contributes one classification
entry for each prime power. -/
theorem valid_trialityD4 (q : PrimePower) : (trialityD4 q).Valid := by simp

/-- The triality-twisted family `³D₄(q)` is built on a type-`D` diagram. -/
theorem hasTypeDDiagram_of_isTypeTrialityD4 {d : LieTypeIndex} (h : d.IsTypeTrialityD4) :
    d.HasTypeDDiagram := by
  cases d <;> simp_all

end LieTypeIndex

/-- A validated index in the triality-twisted family `³D₄(q)`, whose Steinberg map twists by the
order-three symmetry of the `D₄` diagram. Every `³D₄(q)` is valid, by
`TauCeti.LieTypeIndex.valid_trialityD4`. -/
abbrev TypeTrialityD4LieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeTrialityD4}

namespace TypeTrialityD4LieIndex

/-- Introduce the index `³D₄(q)`. No validity hypothesis is taken: every triality parameter is
valid by `TauCeti.LieTypeIndex.valid_trialityD4`. -/
abbrev of (q : PrimePower) : TypeTrialityD4LieIndex :=
  ⟨⟨.trialityD4 q, LieTypeIndex.valid_trialityD4 q⟩,
    (LieTypeIndex.isTypeTrialityD4_iff _).mpr trivial⟩

/-- Every triality-twisted index is of the introduction form. -/
theorem exists_eq_of (d : TypeTrialityD4LieIndex) : ∃ q : PrimePower, d = of q := by
  obtain ⟨⟨d, hvalid⟩, hd⟩ := d
  revert hvalid hd
  cases d
  case trialityD4 q => exact fun _ _ => ⟨q, rfl⟩
  all_goals exact fun _ hd => ((LieTypeIndex.isTypeTrialityD4_iff _).mp hd).elim

/-- The triality-twisted family `³D₄(q)`, regarded as a family on a type-`D` diagram. -/
abbrev toTypeDDiagramLieIndex (d : TypeTrialityD4LieIndex) : TypeDDiagramLieIndex :=
  ⟨d.val, LieTypeIndex.hasTypeDDiagram_of_isTypeTrialityD4 d.property⟩

/-- The triality-twisted family `³D₄(q)` is built on the diagram `D₄`. -/
@[simp] theorem dynkinType_eq (d : TypeTrialityD4LieIndex) : d.val.dynkinType = .D 4 := by
  obtain ⟨q, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.dynkinType_trialityD4 q

/-- The triality-twisted family `³D₄(q)` has rank four, that being the rank of `D₄`. -/
@[simp] theorem rank_eq_four (d : TypeTrialityD4LieIndex) : d.val.rank = 4 :=
  congrArg DynkinType.rank d.dynkinType_eq

end TypeTrialityD4LieIndex

end TauCeti
