/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.BigOperators.Pi

/-!
# Underlying morphisms of endomorphism powers

We express powers of bundled endomorphisms as categorical composites and show that an
intertwining morphism also intertwines their powers.

A finite family of commuting endomorphisms of an object is an action of the monoid of tuples of
natural numbers. A morphism commutes with two such actions if it commutes with the endomorphisms of
the families (`CategoryTheory.End.asHom_comp_eq_comp_asHom_of_mulSingle`).
-/

public section

namespace CategoryTheory.End

variable {C : Type*} [Category* C] {X X' : C}

/-- The underlying morphism of the zeroth power is the identity. -/
lemma pow_zero_asHom (f : End X) : (f ^ 0).asHom = 𝟙 X := by
  simp

/-- The successor power applies the endomorphism first, then the preceding power. -/
lemma pow_succ_asHom (f : End X) (n : ℕ) :
    (f ^ (n + 1)).asHom = f.asHom ≫ (f ^ n).asHom := by
  rw [pow_succ, End.mul_asHom]

/-- A morphism intertwining two endomorphisms also intertwines their corresponding powers. -/
lemma pow_asHom_comm_of_comp_eq (f : End X) (g : End X') {h : X' ⟶ X}
    (hcomm : h ≫ f.asHom = g.asHom ≫ h) (n : ℕ) :
    h ≫ (f ^ n).asHom = (g ^ n).asHom ≫ h := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ_asHom, Category.assoc, reassoc_of% hcomm, ih]

/-- A morphism which commutes with the generators of two actions of the monoid of tuples of natural
numbers, for tuples indexed by a finite type, commutes with the actions of all tuples. -/
theorem asHom_comp_eq_comp_asHom_of_mulSingle {ι : Type*} [Finite ι] [DecidableEq ι]
    (A : (ι → Multiplicative ℕ) →* End X) (B : (ι → Multiplicative ℕ) →* End X') (v : X ⟶ X')
    (h : ∀ i, (A (Pi.mulSingle i (.ofAdd 1))).asHom ≫ v =
      v ≫ (B (Pi.mulSingle i (.ofAdd 1))).asHom) (n : ι → Multiplicative ℕ) :
    (A n).asHom ≫ v = v ≫ (B n).asHom := by
  induction n using Pi.mulSingle_induction with
  | one => simp
  | mul m n hm hn => simp only [map_mul, End.mul_asHom, Category.assoc, hm, reassoc_of% hn]
  | mulSingle i m =>
    have hm : m = .ofAdd 1 ^ m.toAdd := by simp [← ofAdd_nsmul]
    rw [hm, Pi.mulSingle_pow, map_pow, map_pow]
    exact (pow_asHom_comm_of_comp_eq _ _ (h i).symm _).symm

end CategoryTheory.End
