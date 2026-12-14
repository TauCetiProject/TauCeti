/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Membership in the pointwise image of the whole module

For a scalar `a` acting on a module `M` compatibly with the `R`-module structure, the pointwise
image `a • (⊤ : Submodule R M)` consists of the multiples `a • y`
(`Submodule.mem_smul_top_iff_exists`). This is `Submodule.mem_smul_pointwise_iff_exists` for
`⊤`, with the trivial condition `y ∈ ⊤` removed.

## Main results

* `Submodule.mem_smul_top_iff_exists`: `x ∈ a • ⊤` if and only if `x = a • y` for some `y`.
-/

public section

open Pointwise

namespace Submodule

/-- An element `x` lies in the pointwise image `a • ⊤` of the whole module exactly when
`x = a • y` for some `y`. -/
@[simp]
theorem mem_smul_top_iff_exists {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Monoid α] [DistribMulAction α M] [SMulCommClass α R M] {a : α} {x : M} :
    x ∈ a • (⊤ : Submodule R M) ↔ ∃ y, a • y = x := by
  simp only [mem_smul_pointwise_iff_exists, mem_top, true_and]

end Submodule
