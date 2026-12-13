/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Normed

/-!
# Hadamard bounds for leading-minor products on Gram matrices

A leading-minor product evaluated on a Gram matrix is a product of Gram determinants of initial
segments of the vector family. Its absolute value is bounded by the product of squared vector
norms, each raised to its weight in the leading-minor product. The bound also applies to the
columns of a matrix, whether or not they are independent. This controls the diagonal of the Weyl
evaluation kernel (the product of leading minors of the matrix of pairings). We also give the
bound after applying a matrix to the columns and multiplying by a squared determinant, as needed
for short Weyl coefficients.

The latter application is the Gram-minor estimate behind
`New.weylNormSq_det_smul_weylRep_mulVec_weylEval_le` in [grh-lean][short-columns].
Here the estimate is obtained directly by Hadamard's inequality.

[short-columns]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open Finset Matrix MvPolynomial

namespace TauCeti

variable {ι 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [RCLike 𝕜]

/-- The norm of `leadingMinorProd 𝕜 m` evaluated on `gram 𝕜 v` is bounded by the product of
squared norms of the vectors `v j`, with exponents `leadingMinorWeight m j`. -/
theorem norm_eval_leadingMinorProd_gram_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (m : ι → ℕ) (v : ι → E) :
    ‖eval (fun ij ↦ gram 𝕜 v ij.1 ij.2) (leadingMinorProd 𝕜 m)‖ ≤
      ∏ j, (‖v j‖ ^ 2) ^ leadingMinorWeight m j := by
  classical
  simp only [← aeval_eq_eval, leadingMinorProd_def, map_prod, map_pow, aeval_mvPolynomialMinor,
    norm_prod, norm_pow]
  calc
    _ ≤ ∏ a : ι, (∏ j : {j // j ≤ a}, ‖v j‖ ^ 2) ^ m a := by
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦ ?_
      rw [submatrix_gram]
      gcongr
      rw [← ofReal_re_det_gram, RCLike.norm_of_nonneg (re_det_gram_nonneg _)]
      exact re_det_gram_le_prod_norm_sq (𝕜 := 𝕜) (v ∘ Subtype.val)
    _ = ∏ a : ι, (∏ j with j ≤ a, ‖v j‖ ^ 2) ^ m a := by
      refine prod_congr rfl fun a _ ↦ ?_
      rw [← prod_subtype_eq_prod_filter, subtype_univ]
    _ = _ := prod_prod_le_pow_eq_prod_pow_leadingMinorWeight (fun j ↦ ‖v j‖ ^ 2) m

/-- The norm of `leadingMinorProd 𝕜 m` evaluated on the Gram matrix `Aᴴ * A` is bounded by
the product of the squared Euclidean column norms, with exponents `leadingMinorWeight m j`. -/
theorem norm_eval_leadingMinorProd_conjTranspose_mul_self_le {J : Type*} [Fintype J]
    (m : ι → ℕ) (A : Matrix J ι 𝕜) :
    ‖eval (fun ij ↦ (Aᴴ * A) ij.1 ij.2) (leadingMinorProd 𝕜 m)‖ ≤
      ∏ j, (∑ i, ‖A i j‖ ^ 2) ^ leadingMinorWeight m j := by
  simpa only [conjTranspose_mul_self_eq_gram, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp]
    using norm_eval_leadingMinorProd_gram_le m (fun j ↦ WithLp.toLp 2 fun i ↦ A i j)

/-- A bound on `‖D.det‖ ^ 2` times the norm of `leadingMinorProd 𝕜 m` evaluated on the Gram
matrix `(Y * Z)ᴴ * (Y * Z)`. The entry norms of `Y` and `D` and the matrix size are at most `R`,
and the entry norms of `Z` are at most `1`. The exponent counts one full determinant and the
total weight of the leading-minor product. -/
theorem norm_det_sq_mul_norm_eval_leadingMinorProd_conjTranspose_mul_self_le (m : ι → ℕ)
    (D Y Z : Matrix ι ι 𝕜) {R : ℝ} (hR : (Fintype.card ι : ℝ) ≤ R)
    (hD : ∀ i j, ‖D i j‖ ≤ R) (hY : ∀ i j, ‖Y i j‖ ≤ R) (hZ : ∀ i j, ‖Z i j‖ ≤ 1) :
    ‖D.det‖ ^ 2 * ‖eval (fun ij ↦ ((Y * Z)ᴴ * (Y * Z)) ij.1 ij.2)
        (leadingMinorProd 𝕜 m)‖ ≤ R ^ (6 * (Fintype.card ι + ∑ j, leadingMinorWeight m j)) := by
  cases isEmpty_or_nonempty ι with
  | inl hi => simp [leadingMinorProd_def]
  | inr hi =>
    have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have h₁ : 1 ≤ R := hn.trans hR
    have hb (i j) : ‖(Y * Z) i j‖ ≤ R ^ 2 := calc
      _ ≤ Fintype.card ι * (R * 1) := Y.norm_mul_apply_le_of_le Z i j (hY i) (fun k ↦ hZ k j)
      _ ≤ R ^ 2 := by simpa only [mul_one, sq] using mul_le_mul_of_nonneg_right hR (by positivity)
    have hcol (j) : ∑ i, ‖(Y * Z) i j‖ ^ 2 ≤ R ^ 6 := calc
      _ ≤ ∑ _i : ι, (R ^ 2) ^ 2 := sum_le_sum fun i _ ↦ by gcongr; exact hb i j
      _ ≤ R * (R ^ 2) ^ 2 := by simp only [sum_const, card_univ, nsmul_eq_mul]; gcongr
      _ = R ^ 5 := by ring
      _ ≤ R ^ 6 := pow_le_pow_right₀ h₁ (by decide)
    have hrow (i) : ‖WithLp.toLp 2 (D i)‖ ^ 2 ≤ R ^ 6 := calc
      _ = ∑ j, ‖D i j‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ _j : ι, R ^ 2 := sum_le_sum fun j _ ↦ by gcongr; exact hD i j
      _ ≤ R * R ^ 2 := by simp only [sum_const, card_univ, nsmul_eq_mul]; gcongr
      _ = R ^ 3 := by ring
      _ ≤ R ^ 6 := pow_le_pow_right₀ h₁ (by decide)
    have hd : ‖D.det‖ ^ 2 ≤ (R ^ 6) ^ Fintype.card ι := by
      simpa only [det_gram_toLp_eq_norm_det_sq, ← RCLike.ofReal_pow, RCLike.ofReal_re] using
        re_det_gram_le_pow (𝕜 := 𝕜) (v := fun i ↦ WithLp.toLp 2 (D i)) hrow
    calc
      _ ≤ (R ^ 6) ^ Fintype.card ι * ∏ j, (R ^ 6) ^ leadingMinorWeight m j := by
        refine mul_le_mul hd
          ((norm_eval_leadingMinorProd_conjTranspose_mul_self_le m (Y * Z)).trans ?_)
          (norm_nonneg _) (by positivity)
        exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by gcongr; exact hcol j
      _ = _ := by rw [prod_pow_eq_pow_sum, ← pow_add, ← pow_mul]

end TauCeti
