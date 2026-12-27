/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Almost.Module.Object

/-!
# Examples of modules over almost algebras

These examples test the equivalence `TauCeti.Almost.Algebra.moduleEquiv` between modules over an
almost algebra `A` and almost modules over its algebra `A_*` of almost elements:

* for the zero setup, the image of every `A`-module is zero, and `A_*` is the zero ring;
* the almost elements of `A`, regarded as a module over itself, are `A_*` with the action of `A_*`
  by multiplication;
* if `A_*` is not the zero ring, the almost module corresponding to `A` over itself is not zero.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.2.
-/

open CategoryTheory Limits TauCeti.Almost TauCeti.Almost.BasicSetup TauCeti.Almost.Algebra
open scoped MonObj

universe u

variable {V : Type u} [CommRing V]

/-! ### The zero setup -/

example (A : Algebra (zero V)) (M : Mod (Module (zero V)) A.X) :
    IsZero ((moduleEquiv (zero V) A).functor.obj M) :=
  Module.isZero_of_ideal_eq_bot _ (by rw [baseChange_ideal, zero_ideal, Ideal.map_bot]) _

example (A : Algebra (zero V)) : Subsingleton ((elements (zero V)).obj A) :=
  ⟨fun _ _ ↦ (Module.isZero_of_ideal_eq_bot _ zero_ideal A.X).eq_of_tgt _ _⟩

/-! ### The regular module -/

-- On `A` as a module over itself, `A_*` acts by its multiplication.
example (S : BasicSetup V) (A : Algebra S) (a x : (elements S).obj A) :
    (a • (show (moduleElements S A).obj (Mod.regular A.X) from x) :
      (moduleElements S A).obj (Mod.regular A.X)) = (a * x : (elements S).obj A) :=
  (moduleElements_obj_smul S A (Mod.regular A.X) a x).trans (elements_mul S A a x).symm

-- If `A_*` is not the zero ring, the regular module does not correspond to zero.
example (S : BasicSetup V) (A : Algebra S) [Nontrivial ((elements S).obj A)] :
    ¬ IsZero ((moduleEquiv S A).functor.obj (Mod.regular A.X)) := by
  intro h
  have h' : IsZero ((moduleElements S A).obj (Mod.regular A.X)) :=
    ((Module.elements _).map_isZero h).of_iso ((moduleEquivElementsIso S A).app _).symm
  exact not_subsingleton ((elements S).obj A)
    (ModuleCat.subsingleton_of_isZero (M := (moduleElements S A).obj (Mod.regular A.X)) h')
