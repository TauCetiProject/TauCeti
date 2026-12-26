/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Perfect

/-!
# Perfect algebras over the prime field

The full subcategory `TauCeti.PerfAlg p` consists of perfect commutative rings in which `p = 0`.
In particular it contains the zero ring. We use its opposite as the category of perfect affine
schemes in characteristic `p`.
-/

public section

universe u

namespace TauCeti

variable {p : ℕ}

/-- The category of perfect commutative rings in which `p = 0`, including the zero ring. -/
abbrev PerfAlg (p : ℕ) := (isPerfectFpAlgebra.{u} p).FullSubcategory

namespace PerfAlg

/-- An object of `TauCeti.PerfAlg p` is a perfect ring. -/
instance perfectRing (A : PerfAlg.{u} p) : PerfectRing A.obj p :=
  (isPerfectFpAlgebra_iff.mp A.property).1

/-- In an object of `TauCeti.PerfAlg p` we have `p = 0`. -/
theorem natCast_eq_zero (A : PerfAlg.{u} p) : (p : A.obj) = 0 :=
  (isPerfectFpAlgebra_iff.mp A.property).2

end PerfAlg

end TauCeti
