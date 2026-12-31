/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.OverClass
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Powers of endomorphisms over a base

If an endomorphism `e` of `X` is a morphism over `S`, so are its powers `e ^ n` in the monoid
`CategoryTheory.End X`. For schemes this is the instance `(e ^ n).asHom.IsOver S`, since
`AlgebraicGeometry.Scheme.Hom.IsOver` abbreviates `CategoryTheory.HomIsOver`.
-/

public section

namespace CategoryTheory.End

/-- The powers of an endomorphism over `S` are endomorphisms over `S`. -/
instance homIsOver_asHom_pow {C : Type*} [Category* C] {X S : C} [OverClass X S] (e : End X)
    [HomIsOver e.asHom S] (n : ℕ) : HomIsOver (e ^ n).asHom S := by
  induction n with
  | zero => rw [pow_zero, one_asHom]; infer_instance
  | succ n ih => rw [pow_succ, mul_asHom]; infer_instance

end CategoryTheory.End
