/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# The range of the coercion of finitely supported functions

A function `α → M` lies in the range of the linear coercion
`Finsupp.lcoeFun : (α →₀ M) →ₗ[R] α → M` exactly when its support is finite
(`Finsupp.mem_range_lcoeFun_iff`).
-/

public section

namespace Finsupp

variable {α M R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A function lies in the range of `Finsupp.lcoeFun` exactly when its support is finite. -/
theorem mem_range_lcoeFun_iff {x : α → M} :
    x ∈ LinearMap.range (lcoeFun (R := R)) ↔ x.support.Finite := by
  refine ⟨?_, fun h ↦ ⟨ofSupportFinite x h, rfl⟩⟩
  rintro ⟨f, rfl⟩
  simp [fun_support_eq]

end Finsupp
