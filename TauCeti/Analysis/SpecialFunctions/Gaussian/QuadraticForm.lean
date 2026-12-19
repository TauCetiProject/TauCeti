/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gaussian integral of a positive-definite quadratic form with a complex linear term

Let `ι` be a finite type, `H : Matrix ι ι ℝ` a positive-definite matrix and `c : ι → ℂ`. Then
`x ↦ exp (-xᵀHx/2 + ∑ i, c i * x i)` is integrable on `ι → ℝ` with respect to Lebesgue measure,
and, with `n` the cardinality of `ι`,
`∫ exp (-xᵀHx/2 + ∑ i, c i * x i) dx = (2π) ^ (n/2) * (det H) ^ (-1/2) * exp (cᵀ H⁻¹ c / 2)`,
where `H⁻¹` is the inverse of `H` viewed as a complex matrix and `cᵀ H⁻¹ c` has no complex
conjugation.

## Main results

* `Matrix.PosDef.integrable_cexp_neg_half_quadratic`: integrability of the Gaussian integrand.
* `Matrix.PosDef.integral_cexp_neg_half_quadratic`: the value of the Gaussian integral.

The orthogonal eigenvector matrix `U` of `H` diagonalises the quadratic form, and `y ↦ U y`
preserves Lebesgue measure (`Matrix.measurePreserving_mulVecLin_of_mem_orthogonalGroup`), so the
integral factors into one-dimensional Gaussian integrals with complex linear terms, evaluated by
Mathlib's `GaussianFourier.integral_cexp_neg_sum_mul_add`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Grundlehren 256,
  Springer, 1983, (3.4.1) (p. 85) and Theorem 7.6.1 (p. 206).
* M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, AMS, 2012,
  Theorem 3.1 (p. 28).
-/

public section

open MeasureTheory Matrix Complex Finset
open scoped Real

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}

/-- The exponent `-xᵀHx/2 + cᵀx` at `x = U y`, for a real matrix `U` with `Uᵀ H U` diagonal. -/
private theorem exponent_mulVec_eq {U : Matrix ι ι ℝ} {d : ι → ℝ}
    (hD : Uᵀ * H * U = diagonal d) (c : ι → ℂ) (y : ι → ℝ) :
    -(((U *ᵥ y) ⬝ᵥ (H *ᵥ (U *ᵥ y)) : ℝ) : ℂ) / 2 + ∑ i, c i * ((U *ᵥ y) i : ℂ) =
      -∑ i, ((d i / 2 : ℝ) : ℂ) * (y i : ℂ) ^ 2 +
        ∑ i, ((U.map ((↑) : ℝ → ℂ))ᵀ *ᵥ c) i * y i := by
  have hq : (U *ᵥ y) ⬝ᵥ (H *ᵥ (U *ᵥ y)) = ∑ i, d i * y i ^ 2 := by
    rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hD, dotProduct]
    simp [Matrix.mulVec_diagonal, sq, mul_left_comm]
  have hl : ∑ i, c i * ((U *ᵥ y) i : ℂ) = ∑ i, ((U.map ((↑) : ℝ → ℂ))ᵀ *ᵥ c) i * y i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hq, hl]
  congr 1
  rw [Complex.ofReal_sum, neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- The orthogonal eigenvector matrix `U` of a real symmetric `H` gives `Uᵀ H U` diagonal. -/
private theorem transpose_eigenvectorUnitary_mul_mul (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * H * hH.eigenvectorUnitary =
      diagonal hH.eigenvalues := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hH.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary

/-- In the eigenbasis `U` of a real symmetric `H`, the Gaussian integrand becomes a product of
one-dimensional Gaussians, and `y ↦ U y` preserves Lebesgue measure. -/
private theorem map_eigenvectorUnitary (hH : H.IsHermitian) (c : ι → ℂ) :
    MeasurePreserving (fun y ↦ (hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) ∧
      ∀ y : ι → ℝ, cexp (-((((hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
          (H *ᵥ ((hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y)) : ℝ) : ℂ) / 2 +
          ∑ i, c i * (((hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) i : ℂ)) =
        cexp (-∑ i, ((hH.eigenvalues i / 2 : ℝ) : ℂ) * (y i : ℂ) ^ 2 +
          ∑ i, (((hH.eigenvectorUnitary : Matrix ι ι ℝ).map ((↑) : ℝ → ℂ))ᵀ *ᵥ c) i * y i) := by
  refine ⟨?_, fun y ↦ by rw [exponent_mulVec_eq (transpose_eigenvectorUnitary_mul_mul hH)]⟩
  have h := measurePreserving_mulVecLin_of_mem_orthogonalGroup hH.eigenvectorUnitary.property
  rwa [Matrix.coe_mulVecLin] at h

omit [DecidableEq ι] in
/-- For a positive-definite real matrix `H` and `c : ι → ℂ`, the Gaussian
`x ↦ exp (-xᵀHx/2 + ∑ i, c i * x i)` is integrable on `ι → ℝ`. -/
theorem integrable_cexp_neg_half_quadratic (hH : H.PosDef) (c : ι → ℂ) :
    Integrable (fun x : ι → ℝ ↦ cexp (-((x ⬝ᵥ (H *ᵥ x) : ℝ) : ℂ) / 2 + ∑ i, c i * x i)) := by
  classical
  obtain ⟨hmp, hcomp⟩ := map_eigenvectorUnitary hH.isHermitian c
  rw [← hmp.map_eq, integrable_map_measure (by fun_prop) hmp.aemeasurable, Function.comp_def]
  simp only [hcomp]
  exact GaussianFourier.integrable_cexp_neg_sum_mul_add
    (fun i ↦ by simpa using hH.eigenvalues_pos i) _

/-- The quadratic form of the complexified inverse of a nonsingular real symmetric `H`, in the
eigenbasis of `H`. -/
private theorem dotProduct_inv_map_mulVec (hH : H.IsHermitian) (hd : ∀ i, hH.eigenvalues i ≠ 0)
    (c : ι → ℂ) :
    c ⬝ᵥ ((H.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ c) =
      ∑ i, (((hH.eigenvectorUnitary : Matrix ι ι ℝ).map ((↑) : ℝ → ℂ))ᵀ *ᵥ c) i ^ 2 /
        hH.eigenvalues i := by
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  set V : Matrix ι ι ℂ := U.map ((↑) : ℝ → ℂ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hHU : H * U = U * diagonal hH.eigenvalues := by
    rw [← transpose_eigenvectorUnitary_mul_mul hH, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul]
  have hinv : (H.map ((↑) : ℝ → ℂ))⁻¹ = V * diagonal (fun i ↦ ((hH.eigenvalues i : ℂ))⁻¹) * Vᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    have hmul (A B : Matrix ι ι ℝ) : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) := by
      rw [← funext Complex.ofRealHom_eq_coe]
      exact Matrix.map_mul
    have hHV : H.map ((↑) : ℝ → ℂ) * V = V * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
      rw [← hmul, hHU, hmul, Matrix.diagonal_map Complex.ofReal_zero]
    have hdd : (fun i ↦ (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ)⁻¹) = 1 :=
      funext fun i ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i))
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hHV, Matrix.mul_assoc V, diagonal_mul_diagonal,
      hdd, diagonal_one', Matrix.mul_one, ← Matrix.transpose_map, ← hmul, hUU,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The normalising constant as a product over the eigenvalues of a real symmetric `H` with
nonnegative eigenvalues. -/
private theorem prod_rpow_eigenvalues (hH : H.IsHermitian) (hd : ∀ i, 0 ≤ hH.eigenvalues i) :
    ∏ i, (2 * π / hH.eigenvalues i) ^ (2⁻¹ : ℝ) =
      (2 * π) ^ ((Fintype.card ι : ℝ) / 2) * H.det ^ (-(1 / 2 : ℝ)) := by
  simp_rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 2 * π) (hd _)]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), Real.finsetProd_rpow _ _ (fun i _ ↦ hd i),
    hH.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [Real.rpow_neg (Finset.prod_nonneg fun i _ ↦ hd i), div_eq_mul_inv]
  congr 2
  · ring
  · norm_num

/-- **Gaussian integral of a positive-definite quadratic form with a complex linear term.** For a
positive-definite real matrix `H` and `c : ι → ℂ`,
`∫ exp (-xᵀHx/2 + ∑ i, c i * x i) dx = (2π) ^ (n/2) * (det H) ^ (-1/2) * exp (cᵀ H⁻¹ c / 2)`
on `ι → ℝ`, where `n` is the cardinality of `ι` and `H⁻¹` is the inverse of `H` as a complex
matrix (no complex conjugation in `cᵀ H⁻¹ c`). -/
theorem integral_cexp_neg_half_quadratic (hH : H.PosDef) (c : ι → ℂ) :
    ∫ x : ι → ℝ, cexp (-((x ⬝ᵥ (H *ᵥ x) : ℝ) : ℂ) / 2 + ∑ i, c i * x i) =
      (((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * H.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (c ⬝ᵥ ((H.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ c) / 2) := by
  obtain ⟨hmp, hcomp⟩ := map_eigenvectorUnitary hH.isHermitian c
  rw [← hmp.map_eq, integral_map hmp.aemeasurable (by fun_prop)]
  simp only [hcomp]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add (fun i ↦ by simpa using hH.eigenvalues_pos i),
    Finset.prod_mul_distrib,
    dotProduct_inv_map_mulVec hH.isHermitian fun i ↦ (hH.eigenvalues_pos i).ne',
    ← prod_rpow_eigenvalues hH.isHermitian fun i ↦ (hH.eigenvalues_pos i).le,
    Complex.ofReal_prod, Finset.sum_div, Complex.exp_sum]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · rw [Complex.ofReal_cpow (div_nonneg (by positivity) (hH.eigenvalues_pos i).le)]
    push_cast
    congr 1 <;> ring
  · push_cast
    congr 1
    ring

end Matrix.PosDef
