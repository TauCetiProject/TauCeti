/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion
-- Proof-only: the determinant of a triangular matrix.
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Toeplitz determinants of the moments of a measure on the circle

For a measure `μ` on the unit circle, the transpose of the Toeplitz section
`toeplitzSection μ.circleMoment n` is the Gram matrix of the monomials `1, z, …, zⁿ⁻¹` in `L²(μ)`.
The change of basis from these monomials to the monic orthogonal polynomials `Φ₀, …, Φₙ₋₁` is
unitriangular, so the Toeplitz determinant is the determinant of the diagonal Gram matrix of the
`Φⱼ`, which is `∏_{j<n} ‖Φⱼ‖²`. This holds for every measure, with the conventions of
`TauCeti.monicOP`. For a nontrivial probability measure, `‖Φⱼ‖² = ∏_{i<j} (1 - |αᵢ|²)`, so the
determinant is `∏_{j<n} ∏_{i<j} (1 - |αᵢ|²)` in terms of the Verblunsky coefficients `αᵢ`.

## Main statements

* `TauCeti.conjTranspose_mul_transpose_toeplitzSection_circleMoment_mul`: the Gram matrix of
  `Φ₀, …, Φₙ₋₁` is `Wᴴ (Tₙ)ᵀ W` with `W` the unitriangular coefficient matrix, and it is diagonal.
* `TauCeti.det_toeplitzSection_circleMoment_eq_prod_polyInner`: for every measure `μ` on the
  circle, `det (toeplitzSection μ.circleMoment n) = ∏_{j<n} ‖Φⱼ‖²`.
* `TauCeti.det_toeplitzSection_circleMoment`: for a nontrivial probability measure,
  `det (toeplitzSection μ.circleMoment n) = ∏_{j<n} verblunskyProd μ j`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), (8.1), §8 of the preprint
  arXiv:math/0502485v1.
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; §9.3, p. 207.
* S. Khrushchev, *Orthogonal Polynomials and Continued Fractions*, Cambridge University Press,
  2008; (8.61), p. 339, and (8.71), p. 341.
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate
open scoped Matrix

namespace TauCeti

/-- The Gram matrix `(⟨Φₐ, Φ_b⟩)` of the first `n` monic orthogonal polynomials of a measure on the
circle is `Wᴴ (Tₙ)ᵀ W`, with `Tₙ` the Toeplitz section of the moments and `W` the matrix whose
column `b` holds the coefficients of `Φ_b`; by orthogonality it is diagonal. -/
theorem conjTranspose_mul_transpose_toeplitzSection_circleMoment_mul (μ : Measure Circle)
    (n : ℕ) :
    (Matrix.of fun (k b : Fin n) ↦ (monicOP μ b).coeff k)ᴴ *
        (toeplitzSection μ.circleMoment n)ᵀ *
          Matrix.of (fun (k b : Fin n) ↦ (monicOP μ b).coeff k) =
      Matrix.diagonal fun a : Fin n ↦ polyInner μ (monicOP μ a) (monicOP μ a) := by
  ext a b
  rw [Matrix.diagonal_apply]
  by_cases hμ : IsFiniteMeasure μ
  swap
  · -- For a measure of infinite mass every moment is `0`, and `Φₐ = Xᵃ` has norm `0`.
    simp [Matrix.mul_apply, Measure.circleMoment_eq_zero_of_not_isFiniteMeasure hμ,
      monicOP_eq_X_pow_of_not_isFiniteMeasure hμ,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hμ]
  have hdeg : ∀ c : Fin n, (monicOP μ c).natDegree < n := fun c ↦ by
    rw [natDegree_monicOP]
    exact c.isLt
  have hentry : ((Matrix.of fun (k b : Fin n) ↦ (monicOP μ b).coeff k)ᴴ *
      (toeplitzSection μ.circleMoment n)ᵀ *
        Matrix.of (fun (k b : Fin n) ↦ (monicOP μ b).coeff k)) a b =
      polyInner μ (monicOP μ a) (monicOP μ b) := by
    rw [polyInner_eq_sum_sum_coeff (hdeg a) (hdeg b)]
    simp only [Finset.sum_range, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.of_apply, toeplitzSection_apply, Finset.sum_mul,
      RCLike.star_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hentry]
  split_ifs with hab
  · rw [hab]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact polyInner_monicOP_monicOP_eq_zero h
  · rw [← polyInner_conj_symm, polyInner_monicOP_monicOP_eq_zero h, map_zero]

/-- **Toeplitz determinants and orthogonal polynomials.** For every measure `μ` on the unit
circle, the determinant of the `n × n` Toeplitz section of the moments is `∏_{j<n} ‖Φⱼ‖²`, the
product of the squared `L²(μ)` norms of the monic orthogonal polynomials `Φⱼ = monicOP μ j`. -/
theorem det_toeplitzSection_circleMoment_eq_prod_polyInner (μ : Measure Circle) (n : ℕ) :
    (toeplitzSection μ.circleMoment n).det =
      ∏ j ∈ Finset.range n, polyInner μ (monicOP μ j) (monicOP μ j) := by
  have hW : (Matrix.of fun (k b : Fin n) ↦ (monicOP μ b).coeff k).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun k b (hbk : b < k) ↦ by
      rw [Matrix.of_apply]
      exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_monicOP]; exact hbk)]
    exact Finset.prod_eq_one fun c _ ↦ by rw [Matrix.of_apply, coeff_monicOP_self]
  have h := congr_arg Matrix.det (conjTranspose_mul_transpose_toeplitzSection_circleMoment_mul μ n)
  rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose, hW,
    star_one, one_mul, mul_one, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun j ↦ polyInner μ (monicOP μ j) (monicOP μ j))] at h

/-- **Toeplitz determinants.** For a nontrivial probability measure on the unit circle, the
determinant of the `n × n` Toeplitz section of the moments is `∏_{j<n} ∏_{i<j} (1 - |αᵢ|²)`, in
terms of the Verblunsky coefficients `αᵢ = verblunsky μ i`. -/
theorem det_toeplitzSection_circleMoment (μ : Measure Circle) [IsProbabilityMeasure μ]
    (hμ : IsNontrivial μ) (n : ℕ) :
    (toeplitzSection μ.circleMoment n).det =
      ((∏ j ∈ Finset.range n, verblunskyProd μ j : ℝ) : ℂ) := by
  rw [det_toeplitzSection_circleMoment_eq_prod_polyInner, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [polyInner_monicOP_self hμ, probReal_univ, one_mul]

end TauCeti
