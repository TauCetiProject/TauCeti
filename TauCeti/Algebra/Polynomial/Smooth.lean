/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic

/-!
# Smoothness of polynomial algebras in one variable

The polynomial algebra `R[X]` is formally smooth and of finite presentation over every commutative
ring `R`, so it is smooth: the affine line is a smooth affine scheme.
-/

public section

open scoped Polynomial

namespace Polynomial

variable (R : Type*) [CommRing R]

/-- The polynomial algebra `R[X]` is smooth over `R`. -/
instance instSmooth : Algebra.Smooth R R[X] := ⟨inferInstance, inferInstance⟩

end Polynomial
