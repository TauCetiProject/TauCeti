/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The last basis vector occurring in a vector

Let `b` be a basis of a module indexed by a linear order, and let `φ j` be linear maps with
`φ j (b m) = 0` for `m < j`. If `x ≠ 0` and `b j` is the last basis vector occurring in `x`, with
coefficient `c ≠ 0`, then `φ j x = c φ j (b j)`. So, if the `φ j` are endomorphisms, every
nonzero submodule that is stable under them contains `c φ j (b j)` for some `j` and some scalar
`c ≠ 0`.

This is one step in proofs that a module over an algebra over a field is simple. Such a proof also
needs that the `φ j` are given by elements of the algebra, that every `φ j (b j)` is a nonzero
multiple of one vector, and that this vector generates the module.

## Main results

* `Module.Basis.exists_repr_ne_zero_and_apply_eq_smul`: the index `j` and the formula for `φ j x`.
-/

public section

namespace Module.Basis

variable {ι R M N : Type*} [LinearOrder ι] [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- If the linear map `φ j` kills the basis vectors before `b j`, for every `j`, then every `x ≠ 0`
has a nonzero coordinate `b.repr x j` with `φ j x = b.repr x j • φ j (b j)`: take the last nonzero
coordinate. -/
theorem exists_repr_ne_zero_and_apply_eq_smul (b : Basis ι R M) (φ : ι → M →ₗ[R] N)
    (hφ : ∀ j, ∀ m < j, φ j (b m) = 0) {x : M} (hx : x ≠ 0) :
    ∃ j, b.repr x j ≠ 0 ∧ φ j x = b.repr x j • φ j (b j) := by
  have hs : (b.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (b.repr.map_ne_zero_iff.mpr hx)
  obtain ⟨j, hj, hmax⟩ : ∃ j ∈ (b.repr x).support, ∀ m ∈ (b.repr x).support, m ≤ j :=
    ⟨_, Finset.max'_mem _ hs, Finset.le_max' _⟩
  refine ⟨j, Finsupp.mem_support_iff.mp hj, ?_⟩
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine (Finset.sum_eq_single_of_mem _ hj fun m hm hmj => ?_).trans (map_smul _ _ _)
  rw [map_smul, hφ j m (lt_of_le_of_ne (hmax m hm) hmj), smul_zero]

end Module.Basis
