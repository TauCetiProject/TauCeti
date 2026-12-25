/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Permutation
import Mathlib.MeasureTheory.Integral.Pi

/-!
# De Bruijn's integration formula for paired columns

Let `φ i`, `ψ i`, for `i < 2 N`, be functions on a sigma-finite measure space. For points
`x 0, …, x (N - 1)`, consider the determinant of size `2 N` whose row `i` is

`φ i (x 0), ψ i (x 0), φ i (x 1), ψ i (x 1), …, φ i (x (N - 1)), ψ i (x (N - 1))`.

Its integral over all `N` points is `N!` times the Pfaffian of the `2 N × 2 N` alternating matrix of
the integrals `∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ`. Only the integrability of these skew
products is needed, not that of the single products `φ i * ψ k`. With `ψ i` the derivative of `φ i`
this is the integral that turns the partition function of a symplectic random matrix ensemble into
a Pfaffian, as Andréief's identity turns that of a unitary ensemble into a determinant.

## Main results

* `MeasureTheory.integrable_det_fromCols_interleave`: the determinant is integrable.
* `MeasureTheory.integral_det_fromCols_interleave`: de Bruijn's formula.

## References

* N. G. de Bruijn, *On some multiple integrals involving determinants*, J. Indian Math. Soc. 19
  (1955), 133–151.
-/

public section

open Finset Matrix TauCeti

namespace MeasureTheory

variable {N : ℕ} {E 𝕜 : Type*} [RCLike 𝕜] {φ ψ : Fin (2 * N) → E → 𝕜}

/-- The determinant with columns `φ (x j), ψ (x j)` is, up to the factor `2 ^ N`, a signed sum of
products of functions of one variable. -/
private theorem det_eq_inv_two_pow_mul_sum (x : Fin N → E) :
    ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det =
      (2 ^ N)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * N)), ((σ.sign : ℤ) : 𝕜) *
        ∏ j, (φ (σ (finSumFinInterleaveEquiv N (.inl j))) (x j) *
            ψ (σ (finSumFinInterleaveEquiv N (.inr j))) (x j) -
          φ (σ (finSumFinInterleaveEquiv N (.inr j))) (x j) *
            ψ (σ (finSumFinInterleaveEquiv N (.inl j))) (x j)) := by
  rw [eq_inv_mul_iff_mul_eq₀ (by positivity),
    two_pow_mul_det_fromCols_submatrix_finSumFinInterleaveEquiv]
  simp only [of_apply]

variable [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]

/-- If the skew products `φ i * ψ k - φ k * ψ i` are integrable, then the determinant of size `2 N`
with columns `φ · (x 0), ψ · (x 0), …, φ · (x (N - 1)), ψ · (x (N - 1))` is integrable in
`x : Fin N → E`. -/
theorem integrable_det_fromCols_interleave
    (h : ∀ i k, Integrable (fun x ↦ φ i x * ψ k x - φ k x * ψ i x) μ) :
    Integrable (fun x : Fin N → E ↦
      ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det) (Measure.pi fun _ ↦ μ) := by
  simp only [det_eq_inv_two_pow_mul_sum]
  exact (integrable_finsetSum _ fun σ _ ↦
    (Integrable.fintype_prod fun j ↦ h (σ (finSumFinInterleaveEquiv N (.inl j)))
      (σ (finSumFinInterleaveEquiv N (.inr j)))).const_mul _).const_mul _

/-- **De Bruijn's formula.** If the skew products `φ i * ψ k - φ k * ψ i` are integrable, then the
integral over `x : Fin N → E` of the determinant of size `2 N` with columns
`φ · (x 0), ψ · (x 0), …, φ · (x (N - 1)), ψ · (x (N - 1))` is `N!` times the Pfaffian of the matrix
of the integrals `∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ`. -/
theorem integral_det_fromCols_interleave
    (h : ∀ i k, Integrable (fun x ↦ φ i x * ψ k x - φ k x * ψ i x) μ) :
    ∫ x : Fin N → E, ((fromCols (of fun i j ↦ φ i (x j)) (of fun i j ↦ ψ i (x j))).submatrix id
        (finSumFinInterleaveEquiv N).symm).det ∂Measure.pi (fun _ ↦ μ) =
      N.factorial * (of fun i k ↦ ∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ).pfaffian := by
  set A : Matrix (Fin (2 * N)) (Fin (2 * N)) 𝕜 :=
    of fun i k ↦ ∫ x, φ i x * ψ k x - φ k x * ψ i x ∂μ with hA
  have hAt : Aᵀ = -A := by
    ext i k
    simp only [hA, transpose_apply, Matrix.neg_apply, of_apply, ← integral_neg, neg_sub]
  simp only [det_eq_inv_two_pow_mul_sum]
  rw [integral_const_mul, inv_mul_eq_iff_eq_mul₀ (by positivity), ← mul_assoc,
    ← sum_sign_mul_prod_eq_two_pow_mul_factorial_mul_pfaffian hAt,
    integral_finsetSum _ fun σ _ ↦ (Integrable.fintype_prod fun j ↦
      h (σ (finSumFinInterleaveEquiv N (.inl j)))
        (σ (finSumFinInterleaveEquiv N (.inr j)))).const_mul _]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun j y ↦
    φ (σ (finSumFinInterleaveEquiv N (.inl j))) y * ψ (σ (finSumFinInterleaveEquiv N (.inr j))) y -
      φ (σ (finSumFinInterleaveEquiv N (.inr j))) y * ψ (σ (finSumFinInterleaveEquiv N (.inl j))) y]
  simp only [hA, of_apply]

end MeasureTheory
