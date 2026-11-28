/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom

/-!
# Algebra homomorphisms into semirings and differences of scalars

An `R`-algebra homomorphism `f : A →ₐ[R] B` out of a ring `A` into a semiring `B` need not
preserve subtraction in any stated form, because `B` has no subtraction. When the operands of a
difference are sent to scalars, however, the image of the difference is the difference of the
scalars: `f (a - b) = algebraMap R B (y - c)` whenever `f a = algebraMap R B y` and
`f b = algebraMap R B c` (`AlgHom.map_sub_of_eq_algebraMap`). For a ring `B` this is `map_sub`.
-/

public section

namespace AlgHom

variable {R A B : Type*} [CommRing R] [Ring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- An algebra homomorphism into a semiring sends a difference of elements with scalar images to
the difference of the scalars. -/
theorem map_sub_of_eq_algebraMap (f : A →ₐ[R] B) {a b : A} {y c : R}
    (ha : f a = algebraMap R B y) (hb : f b = algebraMap R B c) :
    f (a - b) = algebraMap R B (y - c) := by
  rw [sub_eq_add_neg, ← neg_one_smul R b, map_add, map_smul, ha, hb, Algebra.smul_def, ← map_mul,
    ← map_add, neg_one_mul, ← sub_eq_add_neg]

end AlgHom
