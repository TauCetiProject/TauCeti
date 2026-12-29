/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom

/-!
# Units and algebra homomorphisms

An algebra homomorphism induces a homomorphism on units through `Units.map`. This file records how
commutative squares of algebra homomorphisms act on units.

## Main results

* `AlgHom.units_map_units_map_of_comp_eq`: a commutative square of algebra homomorphisms
  induces a commutative square on units.
-/

public section

/-- A commutative square of algebra homomorphisms induces a commutative square on units. -/
theorem AlgHom.units_map_units_map_of_comp_eq {R A B C D : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Semiring C] [Semiring D] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]
    {f : B →ₐ[R] D} {g : A →ₐ[R] B} {f' : C →ₐ[R] D} {g' : A →ₐ[R] C} (h : f.comp g = f'.comp g')
    (u : Aˣ) : Units.map f.toMonoidHom (Units.map g.toMonoidHom u) =
      Units.map f'.toMonoidHom (Units.map g'.toMonoidHom u) :=
  Units.ext (DFunLike.congr_fun h (u : A))
