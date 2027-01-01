/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Evaluation of the absolute value homomorphism

Mathlib's `absHom` is the absolute value of a linearly ordered ring as a homomorphism of monoids
with zero. Its value at `x` is `|x|` (`TauCeti.absHom_apply`).
-/

public section

namespace TauCeti

@[simp]
theorem absHom_apply {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (x : R) :
    absHom x = |x| := rfl

end TauCeti
