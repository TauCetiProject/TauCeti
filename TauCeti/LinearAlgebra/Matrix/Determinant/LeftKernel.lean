/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Left kernels and singularity

This file collects criteria and size bounds for the left kernel `{y | y ᵥ* Z = 0}`:

* Over a finite field `k` with `q` elements, if `det Z = 0` then `Z` has a nonzero left kernel
  vector `y` (Mathlib's `Matrix.exists_vecMul_eq_zero_iff`), and all `q` scalar multiples of `y`
  lie in the left kernel, so the left kernel has at least `q` elements.
* Over a `z`-adically separated commutative ring `A` (`IsHausdorff (Ideal.span {z}) A`), if
  `t ∈ nonZeroDivisors A` and `z ^ n ∣ l ⬝ᵥ (t • x)` for all `x` and `n`, then `l = 0`; applying
  this to left kernel vectors of `Q` yields `Q.det ≠ 0` when `A` is an integral domain.

## Main results

* `Matrix.card_le_card_filter_vecMul_eq_zero`: `q ≤ #{y | y ᵥ* Z = 0}` when `det Z = 0`.
* `Matrix.det_submatrix_notMem_nonZeroDivisors_of_vecMul_eq_zero`: a row relation with a nonzero
  selected coefficient makes the determinant of the selected square minor a zero divisor when
  the other rows contribute zero to the relation. `Matrix.det_submatrix_eq_zero_of_vecMul_eq_zero`
  gives vanishing over a ring without zero divisors.
* `TauCeti.eq_zero_of_forall_pow_dvd_dotProduct_smul`: vanishing of `l` from `z`-adic divisibility
  of `l ⬝ᵥ (t • x)` for all `x`.
* `Matrix.det_ne_zero_of_forall_pow_dvd`: nonsingularity (`Q.det ≠ 0`) over an integral domain from
  `z`-adic divisibility of dot products for left kernel vectors.

## Provenance

* `Matrix.card_le_card_filter_vecMul_eq_zero`: adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/New/Spanning/SecondMoment/PositiveType.lean`, declaration
  `New.card_le_card_filter_vecMul_eq_zero`.
* `TauCeti.eq_zero_of_forall_pow_dvd_dotProduct_smul` and `Matrix.det_ne_zero_of_forall_pow_dvd`:
  adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`exists_basis`), generalized from `A_inf` to
  arbitrary `z`-adically separated commutative rings.
-/

public section

open Finset

namespace Matrix

section FiniteField

variable {k m : Type*} [Field k] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]

/-- A singular square matrix over a field with `q` elements has at least `q` vectors in its left
kernel. -/
theorem card_le_card_filter_vecMul_eq_zero {Z : Matrix m m k} (hZ : Z.det = 0) :
    Fintype.card k ≤ #{y : m → k | y ᵥ* Z = 0} := by
  -- The left kernel holds the `q` multiples of some `y ≠ 0`.
  obtain ⟨y, hy, hyZ⟩ : ∃ y : m → k, y ≠ 0 ∧ y ᵥ* Z = 0 := exists_vecMul_eq_zero_iff.2 hZ
  exact card_le_card_of_injOn (fun t : k ↦ t • y) (by simp [smul_vecMul, hyZ])
    (smul_left_injective k hy).injOn

end FiniteField

/-- A row relation with a nonzero selected coefficient forces the selected square minor's
determinant to be a zero divisor, provided each unselected row contributes zero to the relation. -/
theorem det_submatrix_notMem_nonZeroDivisors_of_vecMul_eq_zero {R ι j : Type*} [CommRing R]
    [Fintype ι] [Fintype j] [DecidableEq j]
    {M : Matrix ι j R} (e : j ↪ ι) {x : ι → R}
    (hx : x ᵥ* M = 0) (hne : x ∘ e ≠ 0)
    (hs : ∀ i ∉ Set.range e, ∀ k, x i * M i k = 0) :
    (M.submatrix e id).det ∉ nonZeroDivisors R := by
  intro hdet
  apply hne (eq_zero_of_det_mem_nonZeroDivisors_of_vecMul_eq_zero hdet ?_)
  funext k
  simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply, id_eq]
  rw [Fintype.sum_of_injective e e.injective _ (fun i ↦ x i * M i k)
    (fun i hi ↦ hs i hi k) (fun _ ↦ rfl)]
  exact congrFun hx k

/-- Over a ring without zero divisors, a row relation with a nonzero selected coefficient makes
the selected square minor singular when each unselected row contributes zero to the relation. -/
theorem det_submatrix_eq_zero_of_vecMul_eq_zero {R ι j : Type*} [CommRing R]
    [NoZeroDivisors R] [Fintype ι] [Fintype j] [DecidableEq j]
    {M : Matrix ι j R} (e : j ↪ ι) {x : ι → R}
    (hx : x ᵥ* M = 0) (hne : x ∘ e ≠ 0)
    (hs : ∀ i ∉ Set.range e, ∀ k, x i * M i k = 0) :
    (M.submatrix e id).det = 0 := by
  by_contra hdet
  exact det_submatrix_notMem_nonZeroDivisors_of_vecMul_eq_zero e hx hne hs
    (mem_nonZeroDivisors_of_ne_zero hdet)

end Matrix

namespace TauCeti

/-- Over a `z`-adically separated commutative ring `A`, if `t ∈ nonZeroDivisors A` and
`z ^ n ∣ l ⬝ᵥ (t • x)` for all `x` and `n`, then `l = 0`. -/
theorem eq_zero_of_forall_pow_dvd_dotProduct_smul {d A : Type*} [Fintype d] [CommRing A]
    {z t : A} [IsHausdorff (Ideal.span {z}) A] (ht : t ∈ nonZeroDivisors A)
    {l : d → A} (hdvd : ∀ (x : d → A) (n : ℕ), z ^ n ∣ l ⬝ᵥ (t • x)) :
    l = 0 := by
  classical
  funext i
  have h0 : l ⬝ᵥ (t • Pi.single i 1) = 0 :=
    IsHausdorff.eq_zero_of_forall_pow_dvd z (hdvd (Pi.single i 1))
  rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at h0
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff ht).mp h0

end TauCeti

namespace Matrix

/-- Over a `z`-adically separated integral domain `A`, if `t ≠ 0` and every left kernel vector `l`
of `Q` satisfies `z ^ n ∣ l ⬝ᵥ (t • x)` for all `x` and `n`, then `Q.det ≠ 0`. -/
theorem det_ne_zero_of_forall_pow_dvd {d A : Type*} [Fintype d] [DecidableEq d] [CommRing A]
    [IsDomain A] {Q : Matrix d d A} {z t : A} [IsHausdorff (Ideal.span {z}) A] (ht : t ≠ 0)
    (hdvd : ∀ l : d → A, l ᵥ* Q = 0 → ∀ (x : d → A) (n : ℕ), z ^ n ∣ l ⬝ᵥ (t • x)) :
    Q.det ≠ 0 := by
  rw [Ne, ← exists_vecMul_eq_zero_iff]
  rintro ⟨l, hl_ne, hl⟩
  exact hl_ne (TauCeti.eq_zero_of_forall_pow_dvd_dotProduct_smul
    (mem_nonZeroDivisors_of_ne_zero ht) (hdvd l hl))

end Matrix
