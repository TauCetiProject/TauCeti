/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Coordinates in a non-unital subring

Let `b` be a basis of a module over a ring `A`, and let `N` be a non-unital subring of `A`. If each
vector `c j` differs from `b j` by a vector whose coordinates lie in `N`, then the coordinates of a
combination of the `c j` with coefficients in `N` lie in `N`.

## Main results

* `Module.Basis.repr_linearCombination_mem`: the statement above.
-/

public section

namespace Module.Basis

/-- If the coordinates of each `c j - b j` lie in a non-unital subring `N`, then so do those of a
combination of the `c j` with coefficients in `N`. -/
theorem repr_linearCombination_mem {ι A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (b : Basis ι A E) {N : NonUnitalSubring A} {c : ι → E}
    (hc : ∀ j k, b.repr (c j - b j) k ∈ N) {p : ι →₀ A} (hp : ∀ j, p j ∈ N) (k : ι) :
    b.repr (Finsupp.linearCombination A c p) k ∈ N := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, sum_apply]
  refine sum_mem fun j _ ↦ ?_
  have h : b.repr (p j • c j) k = p j * b.repr (c j - b j) k + p j * Finsupp.single j 1 k := by
    simp [mul_sub]
  rw [h]
  refine add_mem (mul_mem (hp j) (hc j k)) ?_
  rcases eq_or_ne j k with rfl | hjk
  · simpa using hp j
  · simp [Finsupp.single_eq_of_ne hjk.symm]

end Module.Basis
