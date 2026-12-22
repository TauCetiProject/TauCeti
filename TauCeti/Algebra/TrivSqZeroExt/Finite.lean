/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Finiteness of trivial square-zero extensions

The underlying module is a product, so the scalar semiring may be independent of
the multiplication on the first summand.
-/

public section

namespace TrivSqZeroExt

/-- A trivial square-zero extension is finite over any common scalar semiring
over which both summands are finite. -/
instance {k A M : Type*} [Semiring k] [AddCommMonoid A] [AddCommMonoid M]
    [Module k A] [Module k M] [Module.Finite k A] [Module.Finite k M] :
    Module.Finite k (TrivSqZeroExt A M) :=
  inferInstanceAs (Module.Finite k (A × M))

end TrivSqZeroExt
