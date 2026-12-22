/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finiteness of matrices

This file provides the `Module.Finite` instance for `Matrix m n M` over a semiring `R` whenever
`m` and `n` are finite and `M` is a finite `R`-module, inferred from the corresponding `Pi`
instance without requiring `Module.Free R M`.
-/

public section

/-- Matrices of finite size over a finite `R`-module form a finite `R`-module. -/
instance Matrix.instModuleFinite {R M m n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Finite m] [Finite n] [Module.Finite R M] : Module.Finite R (Matrix m n M) :=
  inferInstanceAs (Module.Finite R (m → n → M))
