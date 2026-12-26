/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism

/-!
# Underlying morphisms of endomorphism powers

We express powers of bundled endomorphisms as categorical composites and show that an
intertwining morphism also intertwines their powers.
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

end CategoryTheory.End
