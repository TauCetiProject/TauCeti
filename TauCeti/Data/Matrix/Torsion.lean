/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Torsion
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Matrix.Basic

/-!
# Torsion-freeness of matrices

This file provides the `Module.IsTorsionFree` instance for `Matrix m n M` over a semiring `R`
whenever `M` is a torsion-free `R`-module, and the `IsAddTorsionFree` instance whenever `M` is a
torsion-free additive monoid. Both are inferred from the corresponding `Pi` instances.
-/

public section

/-- Matrices over a torsion-free `R`-module are torsion-free over `R`. -/
instance Matrix.instIsTorsionFree {R M m n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (Matrix m n M) :=
  inferInstanceAs (Module.IsTorsionFree R (m → n → M))

/-- Matrices over a torsion-free additive monoid are a torsion-free additive monoid. -/
instance Matrix.instIsAddTorsionFree {M m n : Type*} [AddMonoid M] [IsAddTorsionFree M] :
    IsAddTorsionFree (Matrix m n M) :=
  inferInstanceAs (IsAddTorsionFree (m → n → M))
