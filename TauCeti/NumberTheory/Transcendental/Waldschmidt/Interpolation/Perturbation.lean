/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Matrix

/-!
# The perturbation of Waldschmidt's analytic interpolation matrix

The analytic interpolation matrix has entries obtained by applying the column's differential
operator to the row's auxiliary function at the column's grid point. Its algebraic counterpart
is `TauCeti.waldschmidtInterpolationMatrix`. The entry identity says that the analytic entry is
the algebraic entry times `exp(t sₘ Λ)`, where `Λ` is the normalized linear form.

This file reverses that identity and proves the bounded perturbation decomposition
`G = A + Λ • R`. Here `G` is the algebraic matrix after a complex embedding and `A` is the
analytic matrix. If `|t| ≤ T`, `|sₘ| ≤ S`, `T S |Λ| ≤ 1`, and entry `(r, c)` of `A` is bounded by
`M r c`, then that entry of `R` is bounded by `2 T S M r c`. The bound uses the analytic entries,
so estimates for the auxiliary functions and their derivatives apply directly. The decomposition
also holds when `Λ = 0`, with zero remainder.

This supplies the perturbation `exp(t sₘ Λ) - 1` in the analytic determinant estimate: Laurent's
expansion of `det (A + Λ • R)` can use Schwarz estimates for the rows from `A` and these entry
bounds for the rows from `R`.

## Main results

* `TauCeti.waldschmidtInterpolationMatrix_map_apply_eq_mul_exp_neg`: the reverse entry identity.
* `TauCeti.exists_waldschmidtInterpolationMatrix_map_eq_add_smul`: the bounded remainder matrix.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §9.2.2, Proposition 9.13, and §9.3.2, Step 4.
-/

public section

open Function

namespace TauCeti

variable {n : ℕ} {ι κ : Type*}

/-- The analytic interpolation matrix: column `c` applies the operator `P c` in the coordinate
`z₀` to the auxiliary function associated to `(F r, t r)` at the grid point `s c · y`.
The operators act by ordinary derivatives, including their factorials. -/
noncomputable def waldschmidtAnalyticInterpolationMatrix (l b : Fin (n + 1) → ℂ)
    (F : ι → MvPolynomial (Fin (n + 1)) ℂ) (t : ι → ℤ) (P : κ → Polynomial ℂ)
    (s : κ → Fin (n + 1) → ℤ) : Matrix ι κ ℂ :=
  Matrix.of fun r c ↦ (P c).sum fun k a ↦ a * iteratedDeriv k
    (fun w ↦ waldschmidtFunction l (F r) (t r) (update (waldschmidtPoint b (s c)) 0 w))
    (waldschmidtPoint b (s c) 0)

@[simp]
theorem waldschmidtAnalyticInterpolationMatrix_apply (l b : Fin (n + 1) → ℂ)
    (F : ι → MvPolynomial (Fin (n + 1)) ℂ) (t : ι → ℤ) (P : κ → Polynomial ℂ)
    (s : κ → Fin (n + 1) → ℤ) (r : ι) (c : κ) :
    waldschmidtAnalyticInterpolationMatrix l b F t P s r c =
      (P c).sum fun k a ↦ a * iteratedDeriv k
        (fun w ↦ waldschmidtFunction l (F r) (t r) (update (waldschmidtPoint b (s c)) 0 w))
        (waldschmidtPoint b (s c) 0) :=
  (rfl)

variable {K : Type*} [Field K]

/-- The analytic matrix entry is the embedded algebraic entry times `exp(t sₘ Λ)`.
This applies to arbitrary polynomial rows and polynomial differential operators. -/
theorem waldschmidtAnalyticInterpolationMatrix_apply_eq_mul_exp (φ : K →+* ℂ)
    {l : Fin (n + 1) → ℂ} {α : Fin (n + 1) → K} (hα : ∀ j, φ (α j) = Complex.exp (l j))
    (b : Fin (n + 1) → K) (F : ι → MvPolynomial (Fin (n + 1)) K) (t : ι → ℤ)
    (P : κ → Polynomial K) (s : κ → Fin (n + 1) → ℤ) (r : ι) (c : κ) :
    waldschmidtAnalyticInterpolationMatrix l (fun j ↦ φ (b j)) (fun r ↦ (F r).map φ) t
        (fun c ↦ (P c).map φ) s r c =
      φ (waldschmidtInterpolationMatrix α b F t P s r c) *
        Complex.exp (t r * s c (Fin.last n) * waldschmidtLinearForm l fun j ↦ φ (b j)) := by
  rw [waldschmidtAnalyticInterpolationMatrix_apply, waldschmidtInterpolationMatrix_apply]
  simpa only [Polynomial.sum_def, Polynomial.support_map_of_injective _ φ.injective,
    Polynomial.coeff_map] using
    sum_mul_iteratedDeriv_waldschmidtFunction φ hα b (F r) (t r) (P c) (s c)

/-- The embedded algebraic entry is the analytic entry times `exp(-t sₘ Λ)`.
In this direction, the perturbation can be bounded using the analytic entry alone. -/
theorem waldschmidtInterpolationMatrix_map_apply_eq_mul_exp_neg (φ : K →+* ℂ)
    {l : Fin (n + 1) → ℂ} {α : Fin (n + 1) → K} (hα : ∀ j, φ (α j) = Complex.exp (l j))
    (b : Fin (n + 1) → K) (F : ι → MvPolynomial (Fin (n + 1)) K) (t : ι → ℤ)
    (P : κ → Polynomial K) (s : κ → Fin (n + 1) → ℤ) (r : ι) (c : κ) :
    φ (waldschmidtInterpolationMatrix α b F t P s r c) =
      waldschmidtAnalyticInterpolationMatrix l (fun j ↦ φ (b j)) (fun r ↦ (F r).map φ) t
        (fun c ↦ (P c).map φ) s r c *
        Complex.exp (-(t r * s c (Fin.last n) * waldschmidtLinearForm l fun j ↦ φ (b j))) := by
  rw [waldschmidtAnalyticInterpolationMatrix_apply_eq_mul_exp φ hα, mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- **The bounded perturbation of Waldschmidt's interpolation matrix.** Suppose the row
exponents satisfy `|t r| ≤ T`, the last coordinates of the grid indices satisfy `|s c m| ≤ S`,
and `T S |Λ| ≤ 1`. If each entry `(r, c)` of the analytic matrix `A` is bounded by `M r c`, then the
embedded algebraic matrix is `A + Λ • R` for a matrix with `‖R r c‖ ≤ 2 T S M r c`.
This retains row or column bounds. No nonvanishing assumption on `Λ`, or finiteness of the indices,
is needed. -/
theorem exists_waldschmidtInterpolationMatrix_map_eq_add_smul (φ : K →+* ℂ)
    {l : Fin (n + 1) → ℂ} {α : Fin (n + 1) → K} (hα : ∀ j, φ (α j) = Complex.exp (l j))
    (b : Fin (n + 1) → K) (F : ι → MvPolynomial (Fin (n + 1)) K) (t : ι → ℤ)
    (P : κ → Polynomial K) (s : κ → Fin (n + 1) → ℤ) {T S : ℝ}
    (ht : ∀ r, |(t r : ℝ)| ≤ T) (hs : ∀ c, |(s c (Fin.last n) : ℝ)| ≤ S)
    (hsmall : T * S * ‖waldschmidtLinearForm l (fun j ↦ φ (b j))‖ ≤ 1) {M : ι → κ → ℝ}
    (hM : ∀ r c, ‖waldschmidtAnalyticInterpolationMatrix l (fun j ↦ φ (b j))
      (fun r ↦ (F r).map φ) t (fun c ↦ (P c).map φ) s r c‖ ≤ M r c) :
    ∃ R : Matrix ι κ ℂ,
      (waldschmidtInterpolationMatrix α b F t P s).map φ =
        waldschmidtAnalyticInterpolationMatrix l (fun j ↦ φ (b j))
          (fun r ↦ (F r).map φ) t (fun c ↦ (P c).map φ) s +
          waldschmidtLinearForm l (fun j ↦ φ (b j)) • R ∧
      ∀ r c, ‖R r c‖ ≤ 2 * T * S * M r c := by
  let Λ := waldschmidtLinearForm l (fun j ↦ φ (b j))
  let A := waldschmidtAnalyticInterpolationMatrix l (fun j ↦ φ (b j))
    (fun r ↦ (F r).map φ) t (fun c ↦ (P c).map φ) s
  let G := (waldschmidtInterpolationMatrix α b F t P s).map φ
  have hentry (r : ι) (c : κ) : G r c = A r c * Complex.exp (-(t r * s c (Fin.last n) * Λ)) :=
    waldschmidtInterpolationMatrix_map_apply_eq_mul_exp_neg φ hα b F t P s r c
  by_cases hΛ : Λ = 0
  · refine ⟨0, ?_, fun r c ↦ ?_⟩
    · ext r c
      simpa only [hΛ, mul_zero, neg_zero, Complex.exp_zero, mul_one,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, add_zero] using
        hentry r c
    · simp only [Matrix.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        ((abs_nonneg _).trans (ht r))) ((abs_nonneg _).trans (hs c)))
        ((norm_nonneg _).trans (hM r c))
  refine ⟨Matrix.of (fun r c ↦ (G r c - A r c) / Λ), ?_, ?_⟩
  · ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [mul_div_cancel₀ _ hΛ]
    ring
  · intro r c
    have hT : 0 ≤ T := (abs_nonneg _).trans (ht r)
    have htS : ‖(t r : ℂ) * s c (Fin.last n)‖ ≤ T * S := by
      rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
      exact mul_le_mul (ht r) (hs c) (abs_nonneg _) hT
    have hz : ‖-((t r : ℂ) * s c (Fin.last n) * Λ)‖ ≤ T * S * ‖Λ‖ := by
      rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_right htS (norm_nonneg _)
    have hdiff : ‖G r c - A r c‖ ≤ (2 * T * S * M r c) * ‖Λ‖ := by
      rw [hentry, ← mul_sub_one, norm_mul]
      calc
        _ ≤ M r c * (2 * (T * S * ‖Λ‖)) :=
          mul_le_mul (hM r c)
            ((Complex.norm_exp_sub_one_le (hz.trans hsmall)).trans
              (mul_le_mul_of_nonneg_left hz (by norm_num)))
            (norm_nonneg _) ((norm_nonneg _).trans (hM r c))
        _ = _ := by ring
    simpa only [Matrix.of_apply, norm_div] using (div_le_iff₀ (norm_pos_iff.mpr hΛ)).2 hdiff

end TauCeti
