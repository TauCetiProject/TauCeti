/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Simple.FDRepClasses
public import TauCeti.RingTheory.Semisimple.CenterDimension

/-!
# A finite group has at most as many irreducibles as conjugacy classes

Over a **splitting** field the irreducible representations of a finite group are exactly as many as
its conjugacy classes, and that equality is proved in
`TauCeti/RepresentationTheory/CharacterTable/Completeness.lean` over an algebraically closed field.
This file records the inequality, which holds over **every** field for which the group algebra is
semisimple, with no algebraic closure and no character theory:

`Nat.card (SimpleSubmoduleClasses k[G] k[G]) ≤ Nat.card (ConjClasses G)`.

Two facts meet. The class sums are a basis of the center of `k[G]`
(`TauCeti.finrank_center_monoidAlgebra`), so the center has dimension the number of conjugacy
classes; and the center of a semisimple algebra has dimension at least the number of isomorphism
classes of simple modules (`TauCeti.card_isotypicComponents_le_finrank_center`).

The inequality is what turns a *supply* of pairwise non-isomorphic simple modules, as many as there
are conjugacy classes, into a *classification*: there can be no others. That is how the Specht
modules are shown to exhaust the simple `ℚ[Sₙ]`-modules in
`TauCeti/RepresentationTheory/Symmetric/Specht/Completeness.lean`, over `ℚ`, which is not
algebraically closed.

The two `bijective_of_injective_of_card_conjClasses_le` lemmas package that step once and for all,
in the module language and in the language of `FDRep k G`, so that a classification only has to
supply the injection and the count of conjugacy classes.

## Main results

* `TauCeti.card_simpleSubmoduleClasses_le_card_conjClasses`: over a field with `k[G]` semisimple,
  the isomorphism classes of simple `k[G]`-modules are at most the conjugacy classes of `G`.
* `TauCeti.SimpleSubmoduleClasses.bijective_of_injective_of_card_conjClasses_le` and
  `TauCeti.SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le`: an injection into the
  isomorphism classes of simple modules, resp. of simple objects of `FDRep k G`, from a type with
  at least as many elements as `G` has conjugacy classes, is a bijection.
* `TauCeti.finite_irreducibleCharacters`: over a field with `k[G]` semisimple, `G` has finitely many
  irreducible characters.

## References

* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §25 and §41.
-/

public section

namespace TauCeti

open scoped MonoidAlgebra

variable (k G : Type*) [Field k] [Group G] [Finite G] [IsSemisimpleRing k[G]]

/-- **A finite group has at most as many irreducibles as conjugacy classes.** Over any field whose
group algebra is semisimple, the isomorphism classes of simple `k[G]`-modules are at most as many
as the conjugacy classes of `G`.

Equality is a splitting-field statement, and fails over `ℝ` already for a cyclic group of order
three, where the two nontrivial complex characters combine into a single two-dimensional real
irreducible. -/
theorem card_simpleSubmoduleClasses_le_card_conjClasses :
    Nat.card (SimpleSubmoduleClasses k[G] k[G]) ≤ Nat.card (ConjClasses G) := by
  rw [Nat.card_congr (simpleSubmoduleClassesEquiv k[G] k[G]), ← finrank_center_monoidAlgebra k G]
  exact card_isotypicComponents_le_finrank_center k k[G]

variable {k G}

/-- **Enough pairwise non-isomorphic simple modules are all of them.** An injection into the
isomorphism classes of simple `k[G]`-modules, from a type with at least as many elements as `G` has
conjugacy classes, is a bijection: by `TauCeti.card_simpleSubmoduleClasses_le_card_conjClasses`
there is no room left for a class outside the image. -/
theorem SimpleSubmoduleClasses.bijective_of_injective_of_card_conjClasses_le {ι : Type*}
    {f : ι → SimpleSubmoduleClasses k[G] k[G]} (hf : Function.Injective f)
    (h : Nat.card (ConjClasses G) ≤ Nat.card ι) : Function.Bijective f :=
  hf.bijective_of_nat_card_le ((card_simpleSubmoduleClasses_le_card_conjClasses k G).trans h)

/-- **Enough pairwise non-isomorphic simple objects are all of them**, the same count read in
`FDRep k G`: the isomorphism classes of simple objects inject into the isomorphism classes of the
`k[G]`-modules they carry (`TauCeti.SimpleFDRepClasses.toSimpleSubmoduleClasses_injective`), so the
conjugacy classes bound them too. -/
theorem SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le {ι : Type*}
    {f : ι → SimpleFDRepClasses k G} (hf : Function.Injective f)
    (h : Nat.card (ConjClasses G) ≤ Nat.card ι) : Function.Bijective f :=
  have : Finite (SimpleFDRepClasses k G) :=
    .of_injective _ SimpleFDRepClasses.toSimpleSubmoduleClasses_injective
  hf.bijective_of_nat_card_le
    (((Nat.card_le_card_of_injective _
      SimpleFDRepClasses.toSimpleSubmoduleClasses_injective).trans
        (card_simpleSubmoduleClasses_le_card_conjClasses k G)).trans h)

variable (k G) in
omit [Finite G] in
/-- **There are finitely many irreducible characters** over any field `k`, algebraically closed or
not, for which `k[G]` is semisimple: a semisimple ring has finitely many simple modules up to
isomorphism. -/
theorem finite_irreducibleCharacters : (irreducibleCharacters k G).Finite := by
  choose n ρ hρ hχ using fun χ : irreducibleCharacters k G ↦
    mem_irreducibleCharacters_iff.mp χ.property
  have (χ : irreducibleCharacters k G) : IsSimpleModule k[G] (ρ χ).asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule _).mp (hρ χ)
  -- Isomorphic simple modules have the same character.
  refine Set.finite_coe_iff.mp <| .of_injective (fun χ ↦ simpleModuleClass k[G] (ρ χ).asModule)
    fun χ ψ h ↦ Subtype.ext ?_
  obtain ⟨φ⟩ := Representation.nonempty_equiv_iff.mpr (simpleModuleClass_eq_iff.mp h)
  rw [← hχ, ← hχ, _root_.Representation.char_iso φ]

end TauCeti
