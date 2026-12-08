/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Independent families with a prescribed first member

In a vector space of dimension greater than `k`, every nonzero vector `x` is the first member of a
linearly independent family of `k + 1` vectors: there are `v₁, …, vₖ` with `x, v₁, …, vₖ` linearly
independent (`exists_linearIndependent_cons_of_ne_zero`). The family is built from `x` by appending
one vector at a time with Mathlib's `exists_linearIndependent_snoc_of_lt_finrank`.

Such families give nonzero decomposable elements `x ∧ v₁ ∧ ⋯ ∧ vₖ` of exterior powers which
exterior multiplication by `x` kills.
-/

public section

open Module

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **A nonzero vector starts an independent family of any length up to the dimension.** If
`x ≠ 0` and `k < dim V`, there are vectors `v₁, …, vₖ` such that `x, v₁, …, vₖ` are linearly
independent. -/
theorem exists_linearIndependent_cons_of_ne_zero {x : V} (hx : x ≠ 0) {k : ℕ}
    (hk : k < finrank K V) : ∃ v : Fin k → V, LinearIndependent K (Fin.cons x v) := by
  induction k with
  | zero => exact ⟨Fin.elim0, show LinearIndependent K ![x] from .of_subsingleton 0 hx⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih (by omega)
    obtain ⟨y, hy⟩ := exists_linearIndependent_snoc_of_lt_finrank hv hk
    exact ⟨Fin.snoc v y, by rwa [Fin.cons_snoc_eq_snoc_cons]⟩
