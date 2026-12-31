/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
public import TauCeti.RepresentationTheory.Simple.FDRepClasses
public import TauCeti.RingTheory.Semisimple.CenterDimension
import TauCeti.RepresentationTheory.Augmentation.Semisimple
import TauCeti.SetTheory.Cardinal.Finite

/-!
# A finite group has at most as many irreducibles as conjugacy classes

Over a **splitting** field of nonmodular characteristic the irreducible representations of a
finite group are exactly as many as its conjugacy classes. That equality is proved in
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

For a family of representations on carriers in any universe,
`TauCeti.Representation.simpleModuleClass_asModule_injective` supplies the injection. No
enumeration of the family is needed to prove exhaustion: a lower bound on its cardinality
suffices. Semisimplicity of `k[G]` itself forces `G` to be finite, since the regular
representation of an infinite group is not semisimple.

## Main results

* `TauCeti.card_simpleSubmoduleClasses_le_card_conjClasses`: over a field with `k[G]` semisimple,
  the isomorphism classes of simple `k[G]`-modules are at most the conjugacy classes of `G`.
* `TauCeti.SimpleSubmoduleClasses.bijective_of_injective_of_card_conjClasses_le` and
  `TauCeti.SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le`: an injection into the
  isomorphism classes of simple modules, resp. of simple objects of `FDRep k G`, from a type with
  at least as many elements as `G` has conjugacy classes, is a bijection.
* `TauCeti.ClassFunction.card_le_card_conjClasses` and
  `TauCeti.ClassFunction.card_le_card_conjClasses_fdRep`: the bound for pairwise inequivalent
  irreducible representations and pairwise non-isomorphic simple objects of `FDRep k G`.
* `TauCeti.ClassFunction.exists_nonempty_equiv` and
  `TauCeti.ClassFunction.exists_equiv_nonempty_equiv`: a supplied family attaining the bound
  exhausts the irreducibles, and any two such families differ only by a relabelling.

## References

* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §25 and §41.
-/

public section

namespace TauCeti

open scoped MonoidAlgebra

variable (k G : Type*) [Field k] [Group G] [IsSemisimpleRing k[G]]

/-- **A finite group has at most as many irreducibles as conjugacy classes.** Over any field whose
group algebra is semisimple, the isomorphism classes of simple `k[G]`-modules are at most as many
as the conjugacy classes of `G`.

Equality is a splitting-field statement, and fails over `ℝ` already for a cyclic group of order
three, where the two nontrivial complex characters combine into a single two-dimensional real
irreducible. -/
theorem card_simpleSubmoduleClasses_le_card_conjClasses :
    Nat.card (SimpleSubmoduleClasses k[G] k[G]) ≤ Nat.card (ConjClasses G) := by
  have : Finite G := finite_of_natCast_card_ne_zero (R := k) fun h =>
    _root_.Representation.not_isSemisimpleRepresentation_leftRegular h
      ((_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
        inferInstance)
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

namespace ClassFunction

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- **There are at most as many pairwise inequivalent irreducible representations as there are
conjugacy classes** over a field with semisimple group algebra. The corresponding simple module
classes are bounded in number by the dimension of the center of `k[G]`. -/
theorem card_le_card_conjClasses [Fintype ι] (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j))) :
    Fintype.card ι ≤ Nat.card (ConjClasses G) := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective _
    (Representation.simpleModuleClass_asModule_injective ρ h)).trans
      (card_simpleSubmoduleClasses_le_card_conjClasses k G)

/-- There are at most as many pairwise non-isomorphic simple objects of `FDRep k G` as there are
conjugacy classes of `G` when the group algebra is semisimple. -/
theorem card_le_card_conjClasses_fdRep [Fintype ι] (X : ι → FDRep k G)
    [∀ i, CategoryTheory.Simple (X i)] (h : Pairwise fun i j => IsEmpty (X i ≅ X j)) :
    Fintype.card ι ≤ Nat.card (ConjClasses G) := by
  have (i : ι) : _root_.Representation.IsIrreducible (X i).ρ := FDRep.isIrreducible_of_simple _
  apply card_le_card_conjClasses (fun i => (X i).ρ)
  simpa only [← not_nonempty_iff, nonempty_fdRepIso_iff] using h

variable (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card (ConjClasses G) ≤ Nat.card ι)

include hind hcard

/-- **A large enough family exhausts the irreducibles**: a pairwise inequivalent family of
irreducibles with at least as many members as there are conjugacy classes represents every
simple module class. The representation being classified may have its carrier in any universe. -/
theorem exists_nonempty_equiv {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k G W) [σ.IsIrreducible] : ∃ i, Nonempty (σ.Equiv (ρ i)) := by
  have hbij := SimpleSubmoduleClasses.bijective_of_injective_of_card_conjClasses_le
    (Representation.simpleModuleClass_asModule_injective ρ hind) hcard
  obtain ⟨i, hi⟩ := hbij.surjective (simpleModuleClass k[G] σ.asModule)
  exact ⟨i, Representation.nonempty_equiv_iff.mpr (simpleModuleClass_eq_iff.mp hi.symm)⟩

/-- **Two complete families of irreducibles are relabellings of each other**: there is a bijection
between their indices matching each member of the first family with an equivalent member of the
second. -/
theorem exists_equiv_nonempty_equiv {κ : Type*} {W : κ → Type*} [∀ j, AddCommGroup (W j)]
    [∀ j, Module k (W j)] (σ : ∀ j, Representation k G (W j)) [∀ j, (σ j).IsIrreducible]
    (hind' : Pairwise fun i j => IsEmpty ((σ i).Equiv (σ j)))
    (hcard' : Nat.card (ConjClasses G) ≤ Nat.card κ) :
    ∃ e : ι ≃ κ, ∀ i, Nonempty ((ρ i).Equiv (σ (e i))) := by
  choose e he using fun i => exists_nonempty_equiv σ hind' hcard' (ρ i)
  refine ⟨Equiv.ofBijective e ⟨?_, ?_⟩, he⟩
  · intro i j hij
    exact (Representation.nonempty_equiv_iff_eq ρ hind).mp
      ⟨(he i).some.trans (hij ▸ (he j).some).symm⟩
  · intro j
    obtain ⟨i, ⟨f⟩⟩ := exists_nonempty_equiv ρ hind hcard (σ j)
    exact ⟨i, (Representation.nonempty_equiv_iff_eq σ hind').mp ⟨(f.trans (he i).some).symm⟩⟩

end ClassFunction

end TauCeti
