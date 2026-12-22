/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Locally nilpotent endomorphisms of tensor products

An endomorphism is locally nilpotent if every vector is killed by some power of it. For an
endomorphism of a tensor product it is enough to check this on pure tensors.

## Main results

* `Module.End.exists_pow_apply_eq_zero_of_tmul`.
-/

public section

open scoped TensorProduct

namespace Module.End

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- An endomorphism of a tensor product is locally nilpotent as soon as every pure tensor is killed
by some power of it. -/
theorem exists_pow_apply_eq_zero_of_tmul {D : Module.End R (M ⊗[R] N)}
    (h : ∀ x y, ∃ n, (D ^ n) (x ⊗ₜ[R] y) = 0) (z : M ⊗[R] N) : ∃ n, (D ^ n) z = 0 := by
  induction z with
  | tmul x y => exact h x y
  | add z w hz hw =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    exact ⟨max n m, by rw [map_add, pow_map_zero_of_le (le_max_left n m) hn,
      pow_map_zero_of_le (le_max_right n m) hm, add_zero]⟩

end Module.End
