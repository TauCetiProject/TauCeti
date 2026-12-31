/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Pairing
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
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

The bound on the size of a pairwise inequivalent family by the number of conjugacy classes needs
no algebraic closure or orthogonality (`TauCeti.ClassFunction.card_le_card_conjClasses` in
`TauCeti/RepresentationTheory/CharacterTable/SimpleModuleCount.lean`). Under the hypotheses of
this file the bound is attained by the Wedderburn blocks
(`TauCeti/RepresentationTheory/CharacterTable/BlockRepresentation.lean`). The resulting basis of
class functions and the second orthogonality relation are proved in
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

## Implementation notes

The pairing enters only through the split orthonormality lemmas of
`TauCeti/RepresentationTheory/CharacterTable/Pairing.lean`, so the proofs derive `Finite G` from
the invertibility of `Nat.card G` (which is `0` for an infinite group) and produce the `Fintype`
inside.

## References

* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Theorem 2.8 and Corollary 2.9.
-/

public section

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

end TauCeti
