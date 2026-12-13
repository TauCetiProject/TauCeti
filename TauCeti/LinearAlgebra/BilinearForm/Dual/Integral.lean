/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-!
# Integrality of a bilinear form on a subgroup and its dual

For a bilinear form `B` on a vector space `V` over a field `K` and an additive subgroup `L` of `V`,
the dual `B.dualSubmodule L` consists of the `a` with `B (a, l) ∈ ℤ` for all `l ∈ L`. This file
records that membership as an existence statement for an integer.

## Main results

* `LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule`: `B (a, l)` is an integer for
  `a ∈ B.dualSubmodule L` and `l ∈ L`.
-/

public section

/-- `B (a, l)` is an integer for `a` in the dual of a subgroup `L` for a bilinear form `B` and
`l ∈ L`. -/
theorem LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {L : Submodule ℤ V} {a l : V}
    (ha : a ∈ B.dualSubmodule L) (hl : l ∈ L) : ∃ k : ℤ, B a l = k := by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (ha l hl)
  exact ⟨k, by rw [← hk, algebraMap_int_eq, eq_intCast]⟩
