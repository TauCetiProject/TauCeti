/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
import TauCeti.Algebra.DirectSum.Internal

/-!
# The components of a finite sum of homogeneous elements

In an additive monoid with a decomposition `ℳ`, a finite sum of homogeneous elements of distinct
degrees determines its terms: they are its homogeneous components
(`DirectSum.coe_decompose_sum_of_mem`).
-/

public section

namespace DirectSum

/-- If each term `u j` of a finite sum over `s` lies in the summand of degree `j`, then the
component of the sum in a degree `i ∈ s` is the term `u i`. -/
theorem coe_decompose_sum_of_mem {ι M σ : Type*} [DecidableEq ι] [AddCommMonoid M] [SetLike σ M]
    [AddSubmonoidClass σ M] (ℳ : ι → σ) [Decomposition ℳ] {s : Finset ι} {u : ι → M}
    (hu : ∀ j ∈ s, u j ∈ ℳ j) {i : ι} (hi : i ∈ s) :
    (decompose ℳ (∑ j ∈ s, u j) i : M) = u i := by
  rw [coe_decompose_sum,
    Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ decompose_of_mem_ne ℳ (hu j hj) hji,
    decompose_of_mem_same ℳ (hu i hi)]

end DirectSum
