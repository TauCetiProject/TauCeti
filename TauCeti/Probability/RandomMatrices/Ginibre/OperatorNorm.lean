/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.RowMajor.Integrable
public import TauCeti.Probability.RandomMatrices.Ginibre.Chevet
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# The operator norm of a Gaussian matrix

Under the standard Gaussian measure on `EuclideanSpace ℝ (m × n)`, the entries of the reshaped
matrix `EuclideanSpace.toMatrix x` are independent standard Gaussians. This file bounds the
expectation of its `ℓ²` operator norm (the norm of the scope `Matrix.Norms.L2Operator`):
`E ‖G‖ ≤ E ‖h‖ + E ‖g‖ ≤ √m + √n`, where `h` and `g` are standard Gaussian vectors of `ℝᵐ`
and `ℝⁿ`.

## Main results

* `TauCeti.Probability.integral_sup'_inner_toEuclideanLin_toMatrix_le`: for finitely many pairs
  `(uₚ, vₚ)` with `uₚ ∈ ℝⁿ` of norm at most `1` and `vₚ ∈ ℝᵐ` a unit vector,
  `E maxₚ ⟪vₚ, G uₚ⟫ ≤ E maxₚ ⟪uₚ, g⟫ + E maxₚ ⟪vₚ, h⟫`.
* `TauCeti.Probability.integral_l2_opNorm_toMatrix_le_integral_norm_add_integral_norm`:
  `E ‖G‖ ≤ E ‖h‖ + E ‖g‖`.
* `TauCeti.Probability.integral_l2_opNorm_toMatrix_le`: `E ‖G‖ ≤ √m + √n`.

The finite comparison is the unweighted case of
`TauCeti.Probability.integral_sup'_inner_toEuclideanLin_toMatrix_le_of_increment_le`.
The operator-norm expectation bound is Chevet's inequality with identity factors.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  Theorem 7.3.1 and Exercise 7.3.2.
* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Handbook of the Geometry of Banach Spaces, vol. 1, 2001, Theorem II.13.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

open EuclideanSpace

namespace TauCeti.Probability

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- **Gaussian comparison for the bilinear process of a Gaussian matrix** (Vershynin, proof of
Theorem 7.3.1). For finitely many pairs of `uₚ ∈ ℝⁿ` with `‖uₚ‖ ≤ 1` and unit vectors `vₚ ∈ ℝᵐ`,
the expected maximum of `⟪vₚ, G uₚ⟫` over `p`, for `G` with independent standard Gaussian
entries, is at most the expected maximum of `⟪uₚ, g⟫` plus that of `⟪vₚ, h⟫`, for standard
Gaussian vectors `g` of `ℝⁿ` and `h` of `ℝᵐ`. -/
theorem integral_sup'_inner_toEuclideanLin_toMatrix_le [Nonempty ι] [DecidableEq n]
    (u : ι → EuclideanSpace ℝ n) (v : ι → EuclideanSpace ℝ m) (hu : ∀ p, ‖u p‖ ≤ 1)
    (hv : ∀ p, ‖v p‖ = 1) :
    ∫ x, univ.sup' univ_nonempty (fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ g, univ.sup' univ_nonempty (fun p ↦ ⟪u p, g⟫) ∂stdGaussian (EuclideanSpace ℝ n)) +
        ∫ h, univ.sup' univ_nonempty (fun p ↦ ⟪v p, h⟫) ∂stdGaussian (EuclideanSpace ℝ m) :=
  integral_sup'_inner_toEuclideanLin_toMatrix_le_of_increment_le u u v v
    (Matrix.gram_hadamard_gram_increment_le_gram_add_gram_increment hu hv)

/-- **Operator norm of a Gaussian matrix**, sharper form (Vershynin, Theorem 7.3.1). For `G` with
independent standard Gaussian entries, `E ‖G‖ ≤ E ‖h‖ + E ‖g‖`, where `h` and `g` are standard
Gaussian vectors of `ℝᵐ` and `ℝⁿ`; the norm is the `ℓ²` operator norm. -/
theorem integral_l2_opNorm_toMatrix_le_integral_norm_add_integral_norm [DecidableEq n] :
    ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
        ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ n) := by
  classical
  calc
    _ ≤ ‖(1 : Matrix n n ℝ)‖ * (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
        ‖(1 : Matrix m m ℝ)‖ * (∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ n)) := by
      simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] using
        integral_opNorm_mul_toMatrix_mul_le_integral_norm (1 : Matrix m m ℝ) (1 : Matrix n n ℝ)
    _ ≤ _ := add_le_add
      (mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _) Matrix.l2_opNorm_one_le)
      (mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _) Matrix.l2_opNorm_one_le)

/-- **Operator norm of a Gaussian matrix** (Vershynin, Theorem 7.3.1; Davidson–Szarek,
Theorem II.13). An `m × n` matrix `G` with independent standard Gaussian entries has
`E ‖G‖ ≤ √m + √n` for its `ℓ²` operator norm. -/
theorem integral_l2_opNorm_toMatrix_le [DecidableEq n] :
    ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      √(Fintype.card m) + √(Fintype.card n) := by
  refine integral_l2_opNorm_toMatrix_le_integral_norm_add_integral_norm.trans (add_le_add ?_ ?_)
  · simpa using integral_norm_stdGaussian_le (EuclideanSpace ℝ m)
  · simpa using integral_norm_stdGaussian_le (EuclideanSpace ℝ n)

end TauCeti.Probability
