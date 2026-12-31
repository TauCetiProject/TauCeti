/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# Exact sequences of quotient modules

For any `f : M → P` and a submodule `N` of `f(M)`, the sequence `M / f⁻¹(N) → P / N → P / f(M)` is
exact (`Submodule.exact_mapQ_comap_factor`).
-/

public section

namespace Submodule

open LinearMap in
/-- For `N ≤ range f`, the sequence `M ⧸ f⁻¹(N) → P ⧸ N → P ⧸ range f` is exact in the middle.
The first map is injective by `Submodule.mapQ_injective_iff`, and the second is surjective by
`Submodule.factor_surjective`. -/
theorem exact_mapQ_comap_factor {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] P} {N : Submodule R P} (h : N ≤ range f) :
    Function.Exact ((N.comap f).mapQ N f le_rfl) (factor h) := by
  rw [LinearMap.exact_iff, factor, ker_mapQ, range_mapQ, comap_id]

end Submodule
