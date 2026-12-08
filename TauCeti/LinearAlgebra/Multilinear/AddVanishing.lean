/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Adding arguments on which a multilinear map vanishes

Let `f` be a multilinear map in finitely many arguments which vanishes as soon as one of its
arguments `v i` lies in a set `s i`, for instance the null directions of a differential form. Then
adding to every argument `b i` a vector `a i` of `s i` does not change the value of `f`:
`f (a + b) = f b` (`MultilinearMap.map_add_eq_right_of_forall_mem`). Expanding `f (a + b)` by
multilinearity, every term other than `f b` has an argument `a i` from `s i`.
-/

public section

namespace MultilinearMap

variable {R S ι N : Type*} {M : ι → Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module S N] [Finite ι]

/-- If a multilinear map `f` vanishes as soon as one of its arguments `v i` lies in `s i`, then
adding a vector of `s i` to every argument `b i` does not change its value: `f (a + b) = f b` when
`a i ∈ s i` for every `i`. -/
theorem map_add_eq_right_of_forall_mem (f : (Π i, M i) →ₘₛₗ[σ] N) {s : ∀ i, Set (M i)}
    (hf : ∀ (v : Π i, M i) (i : ι), v i ∈ s i → f v = 0) {a : Π i, M i} (ha : ∀ i, a i ∈ s i)
    (b : Π i, M i) : f (a + b) = f b := by
  classical
  have := Fintype.ofFinite ι
  rw [f.map_add_univ, Finset.sum_eq_single (∅ : Finset ι)]
  · simp
  · -- A nonempty set of indices puts some `a i` in an argument.
    intro t _ ht
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 ht
    exact hf _ i (by rw [Finset.piecewise_eq_of_mem _ _ _ hi]; exact ha i)
  · simp

end MultilinearMap
