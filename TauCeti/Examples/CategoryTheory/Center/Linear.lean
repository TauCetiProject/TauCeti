/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Center.Linear

/-!
# Examples for the centre of a linear category

The scalar action of `R` on the centre of an `R`-linear category comes from Mathlib's `R`-algebra
structure on endomorphisms, so Mathlib's module lemmas apply to it directly.
-/

public section

open CategoryTheory

namespace TauCeti

variable {R C : Type*} [CommRing R] [Category C] [Preadditive C] [Linear R C]

/-- For a fixed element of the centre, the scalar action is additive in the scalar. -/
example (a b : R) (x : CatCenter C) : (a + b) • x = a • x + b • x :=
  add_smul a b x

/-- Scalar multiplication distributes over addition in the centre. -/
example (a : R) (x y : CatCenter C) : a • (x + y) = a • x + a • y := by
  rw [smul_add]

/-- An `R`-linear endomorphism of the centre commutes with scalars. -/
example (f : CatCenter C →ₗ[R] CatCenter C) (a : R) (x : CatCenter C) : f (a • x) = a • f x :=
  map_smul f a x

end TauCeti
