/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Left kernels and singularity

A square matrix `Z` over a field with `q` elements and `det Z = 0` has a nonzero vector `y` with
`y ᵥ* Z = 0` (Mathlib's `Matrix.exists_vecMul_eq_zero_iff`), and then all `q` multiples of `y`
lie in the left kernel. So the left kernel has at least `q` elements. A row relation also
passes to a square submatrix of a product when the product has zero rows outside that
submatrix.

## Main results

* `Matrix.card_le_card_filter_vecMul_eq_zero`: `q ≤ #{y | y ᵥ* Z = 0}` when `det Z = 0`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/New/Spanning/SecondMoment/PositiveType.lean`,
declaration `New.card_le_card_filter_vecMul_eq_zero`.
-/

public section

open Finset

namespace Matrix

variable {k m : Type*} [Field k] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]

/-- A singular square matrix over a field with `q` elements has at least `q` vectors in its left
kernel. -/
theorem card_le_card_filter_vecMul_eq_zero {Z : Matrix m m k} (hZ : Z.det = 0) :
    Fintype.card k ≤ #{y : m → k | y ᵥ* Z = 0} := by
  -- The left kernel holds the `q` multiples of some `y ≠ 0`.
  obtain ⟨y, hy, hyZ⟩ : ∃ y : m → k, y ≠ 0 ∧ y ᵥ* Z = 0 := exists_vecMul_eq_zero_iff.2 hZ
  exact card_le_card_of_injOn (fun t : k ↦ t • y) (by simp [smul_vecMul, hyZ])
    (smul_left_injective k hy).injOn

/-- A row relation of `A` gives a row relation on the indicated square minor of `A * B`,
provided `A * B` has no other nonzero rows and some selected coefficient is nonzero. -/
theorem det_submatrix_mul_eq_zero_of_vecMul_eq_zero {R ι κ j : Type*} [CommRing R]
    [NoZeroDivisors R] [Fintype ι] [Fintype κ] [Fintype j] [DecidableEq j]
    {A : Matrix ι κ R} {B : Matrix κ j R} (e : j ↪ ι) {x : ι → R}
    (hx : x ᵥ* A = 0) (hne : x ∘ e ≠ 0)
    (hs : ∀ i ∉ Set.range e, ∀ k, (A * B) i k = 0) :
    ((A * B).submatrix e id).det = 0 := by
  have hzero : x ᵥ* (A * B) = 0 := by rw [← vecMul_vecMul, hx, zero_vecMul]
  by_contra hdet
  apply hne (eq_zero_of_vecMul_eq_zero hdet ?_)
  funext k
  simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply, id_eq]
  rw [Fintype.sum_of_injective e e.injective _ (fun i ↦ x i * (A * B) i k)
    (fun i hi ↦ mul_eq_zero_of_right _ (hs i hi k)) (fun _ ↦ rfl)]
  exact congrFun hzero k

end Matrix
