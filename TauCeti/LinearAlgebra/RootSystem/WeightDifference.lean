/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs

/-!
# Roots which are differences of two weights

If a root `α` of a root pairing is the difference `μ₀ - μ₁` of two weights, then the pairings of
its coroot with `μ₀` and `μ₁` differ by `2`.

## Main results

* `RootPairing.toLinearMap_coroot_eq_sub_two_of_root_eq_sub`: the pairing of the coroot with `μ₁` is
  its pairing with `μ₀` minus `2`.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **The coroot of a difference of two weights.** If a root is the difference `μ₀ - μ₁`, then
the pairing of its coroot with `μ₁` is the pairing with `μ₀` minus `2`. -/
theorem toLinearMap_coroot_eq_sub_two_of_root_eq_sub (P : RootPairing ι R M N) {i : ι} {μ₀ μ₁ : M}
    (h : P.root i = μ₀ - μ₁) :
    P.toLinearMap μ₁ (P.coroot i) = P.toLinearMap μ₀ (P.coroot i) - 2 := by
  have h2 := P.root_coroot_two i
  rw [h, map_sub, LinearMap.sub_apply] at h2
  linear_combination -h2

end RootPairing
