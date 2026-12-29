/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.CharacterTable.SimpleModuleCount
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RepresentationTheory.Maschke
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Irreducible characters are linearly independent

Let `G` be a finite group and `k` an algebraically closed field in which `|G|` is invertible.
The characters of pairwise inequivalent irreducible representations of `G` are orthonormal for
`TauCeti.ClassFunction.characterPairing`, by Mathlib's first orthogonality relation. A family
that is orthogonal for a bilinear form and has nonzero self-pairings is linearly independent, so
those characters are linearly independent over `k` as class functions.

In particular, an irreducible representation is determined by its character: two irreducibles
with the same character are equivalent, since otherwise a self pairing of `1` would also have to
be the cross pairing `0`.

The bound on the size of a pairwise inequivalent family needs **no algebraic closure**. Maschke's
theorem makes `k[G]` semisimple, so the family injects into the isomorphism classes of simple
`k[G]`-modules. The dimension of the center bounds their number by the number of conjugacy classes.

Over an algebraically closed field with `|G|` invertible this bound is attained by the Wedderburn
blocks (`TauCeti/RepresentationTheory/CharacterTable/BlockRepresentation.lean`). The resulting
basis of class functions and the second orthogonality relation are proved in
`TauCeti/RepresentationTheory/CharacterTable/Completeness.lean`.

## Main results

* `TauCeti.ClassFunction.linearIndependent_ofCharacter`: **the characters of pairwise
  inequivalent irreducible representations are linearly independent** as class functions;
  `TauCeti.ClassFunction.linearIndependent_ofFDRep` is the `FDRep` mirror. As functions on `G`
  the characters are linearly independent in every characteristic
  (`TauCeti.linearIndependent_character`, proved by a density argument).
* `Representation.nonempty_equiv_of_character_eq_of_isIrreducible` and
  `FDRep.nonempty_iso_of_character_eq_of_simple`: **an irreducible representation is
  determined by its character**.
* `TauCeti.Representation.simpleModuleClass_asModule_injective`: pairwise inequivalent
  irreducibles give distinct simple module classes over a semisimple monoid algebra.
* `TauCeti.ClassFunction.card_le_card_conjClasses` and
  `TauCeti.ClassFunction.card_le_card_conjClasses_fdRep`: **there are at most as many pairwise
  inequivalent irreducibles as there are conjugacy classes**.
* `TauCeti.Representation.nonempty_equiv_iff_eq`: inside a pairwise inequivalent family, two
  members are equivalent exactly when they are the same member. This one needs neither
  irreducibility nor any hypothesis on `k` and `G`; it is the form in which the
  pairwise-inequivalence hypothesis is used downstream.

## Implementation notes

The pairing enters only through the split orthonormality lemmas of
`TauCeti/RepresentationTheory/CharacterTable/Pairing.lean`, so the proofs derive `Finite G` from
the invertibility of `Nat.card G` (which is `0` for an infinite group) and produce the `Fintype`
inside.

## References

* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Theorem 2.8 and Corollary 2.9.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

universe u v w

namespace ClassFunction

variable {k : Type u} {G : Type v} [Field k] [Group G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)]

/-! ### Linear independence -/

section Independence

variable {ι : Type*} {V : ι → Type w} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)]

/-- **The characters of pairwise inequivalent irreducible representations are linearly
independent** as class functions: they are orthogonal for the character pairing, and each pairs
to `1` with itself. -/
theorem linearIndependent_ofCharacter (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent k fun i => ofCharacter (ρ i) := by
  have : Finite G :=
    TauCeti.finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  let _ := Fintype.ofFinite G
  refine LinearMap.BilinForm.linearIndependent_of_iIsOrtho
    (LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij =>
      characterPairing_ofCharacter_eq_zero (ρ i) (ρ j) (h (Ne.symm hij))) fun i => ?_
  rw [characterPairing_ofCharacter_self (ρ i)]
  exact one_ne_zero

/-- **The characters of pairwise non-isomorphic simple objects of `FDRep k G` are linearly
independent** as class functions. -/
theorem linearIndependent_ofFDRep (X : ι → FDRep k G) [∀ i, CategoryTheory.Simple (X i)]
    (h : Pairwise fun i j => IsEmpty (X i ≅ X j)) :
    LinearIndependent k fun i => ofFDRep (X i) := by
  have : Finite G :=
    TauCeti.finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  let _ := Fintype.ofFinite G
  refine LinearMap.BilinForm.linearIndependent_of_iIsOrtho
    (LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij =>
      characterPairing_ofFDRep_eq_zero (X i) (X j) (h hij)) fun i => ?_
  rw [characterPairing_ofFDRep_self (X i)]
  exact one_ne_zero

end Independence

end ClassFunction

/-! ### An irreducible representation is determined by its character -/

namespace Representation

variable {k : Type u} {G : Type v} [Field k] [Group G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- **An irreducible representation is determined by its character**: two irreducible
representations with the same character are equivalent. -/
theorem _root_.Representation.nonempty_equiv_of_character_eq_of_isIrreducible
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (h : ρ.character = σ.character) :
    Nonempty (σ.Equiv ρ) := by
  have : Finite G :=
    TauCeti.finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  let _ := Fintype.ofFinite G
  rw [← not_isEmpty_iff]
  intro hempty
  have hσρ : ClassFunction.ofCharacter σ = ClassFunction.ofCharacter ρ :=
    Subtype.ext <| funext fun g ↦ by simp only [ClassFunction.ofCharacter_apply, h]
  have h0 := ClassFunction.characterPairing_ofCharacter_eq_zero ρ σ hempty
  rw [hσρ, ClassFunction.characterPairing_ofCharacter_self ρ] at h0
  exact one_ne_zero h0

/-! ### Members of a pairwise inequivalent family -/

section Pairwise

variable {k : Type u} {G : Type v} [Semiring k] [Monoid G] {ι : Type*} {V : ι → Type w}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
  (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))

include hind

/-- Inside a family of pairwise inequivalent representations, two members are equivalent exactly
when they are the same member. -/
@[simp]
theorem nonempty_equiv_iff_eq {i j : ι} : Nonempty ((ρ i).Equiv (ρ j)) ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ ⟨_root_.Representation.Equiv.refl (ρ i)⟩⟩
  by_contra hij
  exact (hind hij).elim' h.some

end Pairwise

end Representation

section FDRep

section Simple

variable {k : Type u} {G : Type v} [Field k] [Group G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)]

/-- **A simple object of `FDRep k G` is determined by its character**: two simple objects with
the same character are isomorphic. -/
theorem _root_.FDRep.nonempty_iso_of_character_eq_of_simple (X Y : FDRep k G)
    [CategoryTheory.Simple X] [CategoryTheory.Simple Y]
    (h : X.character = Y.character) : Nonempty (X ≅ Y) := by
  have : Finite G :=
    TauCeti.finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  let _ := Fintype.ofFinite G
  rw [← not_isEmpty_iff]
  intro hempty
  have hXY : ClassFunction.ofFDRep Y = ClassFunction.ofFDRep X :=
    Subtype.ext <| funext fun g ↦ by simp only [ClassFunction.ofFDRep_apply, h]
  have h0 := ClassFunction.characterPairing_ofFDRep_eq_zero X Y hempty
  rw [hXY, ClassFunction.characterPairing_ofFDRep_self X] at h0
  exact one_ne_zero h0

end Simple

end FDRep

/-! ### Counting irreducibles against conjugacy classes -/

section Counting

variable {k : Type u} {G : Type v} [Field k] {ι : Type*} {V : ι → Type w}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Pairwise inequivalent irreducible representations give distinct simple module classes.
The carriers need not lie in the universe of the monoid algebra. -/
theorem Representation.simpleModuleClass_asModule_injective [Monoid G] [IsSemisimpleRing k[G]]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j))) :
    Function.Injective fun i => simpleModuleClass k[G] (ρ i).asModule :=
  fun _ _ hij => (Representation.nonempty_equiv_iff_eq ρ h).mp
    (Representation.nonempty_equiv_iff.mpr (simpleModuleClass_eq_iff.mp hij))

namespace ClassFunction

variable [Group G] [NeZero (Nat.card G : k)] [Fintype ι]

/-- **There are at most as many pairwise inequivalent irreducible representations as there are
conjugacy classes** over any field in which the order of `G` is nonzero. The corresponding
simple module classes are bounded in number by the dimension of the center of `k[G]`. -/
theorem card_le_card_conjClasses (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j))) :
    Fintype.card ι ≤ Nat.card (ConjClasses G) := by
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective _
    (Representation.simpleModuleClass_asModule_injective ρ h)).trans
      (card_simpleSubmoduleClasses_le_card_conjClasses k G)

/-- There are at most as many pairwise non-isomorphic simple objects of `FDRep k G` as there are
conjugacy classes of `G`. -/
theorem card_le_card_conjClasses_fdRep (X : ι → FDRep k G) [∀ i, CategoryTheory.Simple (X i)]
    (h : Pairwise fun i j => IsEmpty (X i ≅ X j)) :
    Fintype.card ι ≤ Nat.card (ConjClasses G) := by
  have (i : ι) : _root_.Representation.IsIrreducible (X i).ρ := FDRep.isIrreducible_of_simple _
  apply card_le_card_conjClasses (fun i => (X i).ρ)
  simpa only [← not_nonempty_iff, nonempty_fdRepIso_iff] using h

end ClassFunction

end Counting

end TauCeti
