/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Objects resolved by a property of objects

Let `P` be a property of objects of a category with zero morphisms. An object `M` is resolved by `P`
when it has an infinite resolution `⋯ ⟶ X₁ ⟶ X₀ ⟶ M ⟶ 0` by objects of `P`. The resolution is given
by its syzygies, as a sequence of short exact sequences.

The relative syzygies of `TauCeti/CategoryTheory/ObjectProperty/Syzygy.lean` are the first terms of
finite exact sequences of objects of `P`. Here the object is the last term, and the sequence is
infinite.

## Main definitions

* `CategoryTheory.ObjectProperty.IsResolved`: the objects resolved by `P`.

## Main results

* `CategoryTheory.ObjectProperty.IsResolved.of_forall_shortExact`: a sequence of short exact
  sequences gives a resolved object.
* `CategoryTheory.ObjectProperty.isResolved_iff_exists_shortExact`: an object is resolved exactly
  when it is the quotient of an object of `P` by a resolved object.
* `CategoryTheory.ObjectProperty.IsResolved.mono`: a larger class resolves more objects.

The class of resolved objects is closed under isomorphisms.
-/

public section

universe v u

namespace CategoryTheory.ObjectProperty

open Limits

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

/-- An object `M` is resolved by a class `P` of objects if there are short exact sequences
`0 ⟶ Z (n + 1) ⟶ X n ⟶ Z n ⟶ 0` for all `n`, with `X n` in `P` and `Z 0 = M`. Splicing them gives
a resolution `⋯ ⟶ X 1 ⟶ X 0 ⟶ M ⟶ 0` by objects of `P`. -/
def IsResolved (P : ObjectProperty A) : ObjectProperty A := fun M ↦
  ∃ Z : ℕ → A, Z 0 = M ∧ ∀ n, ∃ (X : A) (f : Z (n + 1) ⟶ X) (g : X ⟶ Z n) (w : f ≫ g = 0),
    P X ∧ (ShortComplex.mk f g w).ShortExact

variable {P : ObjectProperty A}

/-- Short exact sequences `0 ⟶ Z (n + 1) ⟶ X ⟶ Z n ⟶ 0` for all `n`, with `X` in `P`, give a
resolution of `Z 0`. -/
lemma IsResolved.of_forall_shortExact (Z : ℕ → A)
    (hZ : ∀ n, ∃ (X : A) (f : Z (n + 1) ⟶ X) (g : X ⟶ Z n) (w : f ≫ g = 0),
      P X ∧ (ShortComplex.mk f g w).ShortExact) : P.IsResolved (Z 0) :=
  ⟨Z, rfl, hZ⟩

/-- A resolved object is a quotient of an object of `P` by a resolved object. -/
lemma IsResolved.exists_shortExact {M : A} (hM : P.IsResolved M) :
    ∃ (N X : A) (f : N ⟶ X) (g : X ⟶ M) (w : f ≫ g = 0),
      P.IsResolved N ∧ P X ∧ (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨Z, rfl, hZ⟩ := hM
  obtain ⟨X, f, g, w, hX, hS⟩ := hZ 0
  exact ⟨Z 1, X, f, g, w, .of_forall_shortExact (fun n ↦ Z (n + 1)) fun n ↦ hZ (n + 1), hX, hS⟩

/-- The quotient of an object of `P` by a resolved object is resolved. -/
lemma IsResolved.of_shortExact {N X M : A} {f : N ⟶ X} {g : X ⟶ M} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hN : P.IsResolved N) (hX : P X) :
    P.IsResolved M := by
  obtain ⟨Z, rfl, hZ⟩ := hN
  refine ⟨fun n ↦ Nat.casesOn n M Z, rfl, fun n ↦ ?_⟩
  cases n with
  | zero => exact ⟨X, f, g, w, hX, hS⟩
  | succ n => exact hZ n

/-- An object is resolved exactly when it is the quotient of an object of `P` by a resolved
object. -/
lemma isResolved_iff_exists_shortExact {M : A} :
    P.IsResolved M ↔ ∃ (N X : A) (f : N ⟶ X) (g : X ⟶ M) (w : f ≫ g = 0),
      P.IsResolved N ∧ P X ∧ (ShortComplex.mk f g w).ShortExact :=
  ⟨IsResolved.exists_shortExact, fun ⟨_, _, _, _, _, hN, hX, hS⟩ ↦ .of_shortExact hS hN hX⟩

/-- An object resolved by `P` is resolved by every class which contains `P`. -/
lemma IsResolved.mono {Q : ObjectProperty A} (h : P ≤ Q) {M : A} (hM : P.IsResolved M) :
    Q.IsResolved M := by
  obtain ⟨Z, rfl, hZ⟩ := hM
  refine .of_forall_shortExact Z fun n ↦ ?_
  obtain ⟨X, f, g, w, hX, hS⟩ := hZ n
  exact ⟨X, f, g, w, h _ hX, hS⟩

instance : P.IsResolved.IsClosedUnderIsomorphisms where
  of_iso {M M'} e hM := by
    obtain ⟨N, X, f, g, w, hN, hX, hS⟩ := hM.exists_shortExact
    have w' : f ≫ g ≫ e.hom = 0 := by rw [reassoc_of% w, zero_comp]
    let i : ShortComplex.mk f g w ≅ ShortComplex.mk f (g ≫ e.hom) w' :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    exact .of_shortExact (ShortComplex.shortExact_of_iso i hS) hN hX

end CategoryTheory.ObjectProperty
