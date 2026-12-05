/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.Normed

/-!
# Hadamard bounds for leading-minor products on Gram matrices

A leading-minor product evaluated on a Gram matrix is a product of Gram determinants of initial
segments of the columns. Its absolute value is bounded by the product of squared column norms,
each raised to its weight in the leading-minor product. This controls the diagonal of the Weyl
evaluation kernel (the product of leading minors of the matrix of pairings). The bound remains
valid when the columns are dependent. We also give the bound after applying a matrix to the
columns and multiplying by a squared determinant, as needed for short Weyl coefficients.

The latter application is the Gram-minor estimate behind
`New.weylNormSq_det_smul_weylRep_mulVec_weylEval_le` in [grh-lean][short-columns].
Here the estimate is obtained directly by Hadamard's inequality.

[short-columns]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open Finset Matrix MvPolynomial
open scoped InnerProductSpace

namespace TauCeti

variable {ι J 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [Fintype J] [RCLike 𝕜]

/-- The diagonal Weyl kernel on the columns of `A` is bounded by the product of their squared
Euclidean norms, with multiplicities given by the leading-minor weight. -/
theorem norm_eval_leadingMinorProd_gram_le (m : ι → ℕ) (A : Matrix J ι 𝕜) :
    ‖eval (fun ij ↦ (Aᴴ * A) ij.1 ij.2) (leadingMinorProd 𝕜 m)‖ ≤
      ∏ j, (∑ i, ‖A i j‖ ^ 2) ^ leadingMinorWeight m j := by
  classical
  let c (j : ι) := ∑ i, ‖A i j‖ ^ 2
  simp only [← aeval_eq_eval, leadingMinorProd_def, map_prod, map_pow, aeval_mvPolynomialMinor,
    norm_prod, norm_pow]
  calc
    _ ≤ ∏ a : ι, (∏ j : {j // j ≤ a}, c j) ^ m a := by
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦ ?_
      let v (j : {j // j ≤ a}) : EuclideanSpace 𝕜 J := WithLp.toLp 2 fun i ↦ A i j
      have hg : (Aᴴ * A).submatrix (fun j : {j // j ≤ a} ↦ j.val) Subtype.val = gram 𝕜 v := by
        ext j k
        simp [v, Matrix.mul_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, RCLike.star_def,
          mul_comm]
      rw [hg]
      gcongr
      rw [← ofReal_re_det_gram, RCLike.norm_of_nonneg (re_det_gram_nonneg v)]
      simpa only [v, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, c] using
        (re_det_gram_le_prod_norm_sq (𝕜 := 𝕜) v)
    _ = _ := by
      -- Transpose the incidence product: a column j contributes once in each minor a ≥ j.
      calc
        _ = ∏ a : ι, ∏ j with j ≤ a, c j ^ m a := by
          refine prod_congr rfl fun a _ ↦ ?_
          rw [← prod_pow]
          simpa only [Finset.subtype_univ] using
            (prod_subtype_eq_prod_filter (s := univ) (p := (· ≤ a)) (fun j ↦ c j ^ m a))
        _ = ∏ j : ι, ∏ a with j ≤ a, c j ^ m a :=
          Finset.prod_comm' (by simp)
        _ = _ := by
          simp only [prod_pow_eq_pow_sum, leadingMinorWeight_def]
          rfl

/-- Archimedean bound for the diagonal kernel on the transformed columns `Y * Z`, with the
additional squared determinant of `D`. Here `Y` and `D` have entry norms at most `R`, `Z` has
entry norms at most `1`, and the rank is at most `R`. The exponent counts one full determinant
and the total weight of the leading-minor product. -/
theorem norm_det_sq_mul_norm_eval_leadingMinorProd_gram_mul_le (m : ι → ℕ)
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
    have hd : ‖D.det‖ ^ 2 ≤ (R ^ 6) ^ Fintype.card ι := calc
      _ ≤ (∏ i, ‖WithLp.toLp 2 (D i)‖) ^ 2 := by gcongr; exact D.norm_det_le_prod_norm_toLp
      _ = ∏ i, ‖WithLp.toLp 2 (D i)‖ ^ 2 := by rw [prod_pow]
      _ ≤ ∏ _i : ι, R ^ 6 := prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hrow i
      _ = _ := by simp
    calc
      _ ≤ (R ^ 6) ^ Fintype.card ι * ∏ j, (R ^ 6) ^ leadingMinorWeight m j := by
        refine mul_le_mul hd ((norm_eval_leadingMinorProd_gram_le m (Y * Z)).trans ?_)
          (norm_nonneg _) (by positivity)
        exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by gcongr; exact hcol j
      _ = _ := by rw [prod_pow_eq_pow_sum, ← pow_add, ← pow_mul]

end TauCeti
