/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Matrix
import TauCeti.Analysis.Matrix.DeterminantBound.Perturbation

/-!
# The perturbation of Waldschmidt's analytic interpolation matrix

The analytic interpolation matrix has entries obtained by applying the column's differential
operator to the row's auxiliary function at the column's grid point. Its algebraic counterpart
is `TauCeti.waldschmidtInterpolationMatrix`. Assume the complex embedding `φ` satisfies
`φ (α j) = exp (l j)` for every `j`. The entry identity then says that the analytic entry is
the embedded algebraic entry times `exp(t sₘ Λ)`, where `Λ` is the normalized linear form.

This file reverses that identity and proves the bounded perturbation decomposition
`G = A + Λ • R` under the same compatibility hypothesis. Here `G` is the algebraic matrix
after the complex embedding `φ` and `A` is the analytic matrix. If `|t| ≤ T`, `|sₘ| ≤ S`,
`T S |Λ| ≤ 1`, and entry `(r, c)` of `A` is bounded by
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

/-- If `φ (α j) = exp (l j)` for every `j`, the analytic matrix entry is the embedded
algebraic entry times `exp(t sₘ Λ)`.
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

/-- If `φ (α j) = exp (l j)` for every `j`, the embedded algebraic entry is the analytic
entry times `exp(-t sₘ Λ)`.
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

/-- **The bounded perturbation of Waldschmidt's interpolation matrix.** Suppose the complex
embedding `φ` satisfies `φ (α j) = exp (l j)` for every `j`. Suppose the row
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
  have hentry (r : ι) (c : κ) :=
    waldschmidtInterpolationMatrix_map_apply_eq_mul_exp_neg φ hα b F t P s r c
  have hu (r : ι) (c : κ) : ‖-((t r : ℂ) * s c (Fin.last n))‖ ≤ T * S := by
    rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    exact mul_le_mul (ht r) (hs c) (abs_nonneg _) ((abs_nonneg _).trans (ht r))
  simpa only [mul_assoc] using Matrix.exists_eq_add_smul_of_eq_mul_exp
    (u := fun r c ↦ -((t r : ℂ) * s c (Fin.last n)))
    (by simpa only [Matrix.map_apply, neg_mul] using hentry) hu hsmall hM

end TauCeti
