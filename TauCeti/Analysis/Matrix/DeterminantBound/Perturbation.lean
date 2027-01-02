/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Powerset
import TauCeti.LinearAlgebra.Matrix.Determinant.Perturbation

/-!
# Laurent's bound for the determinant of a small perturbation

Let `A` and `B` be square matrices of size `L` over a seminormed commutative ring, such as `ℂ`,
and let `c` be a scalar with `‖c‖ ≤ exp (-V)`. For a set `I` of rows write `Δ_I` for the
determinant of the matrix whose rows in `I` are those of `A` and whose other rows are those of
`B`. Expanding `det (A + c • B)` over the sets of rows (`Matrix.det_add_smul_eq_sum`) writes it as
`∑_I c ^ (L - #I) Δ_I`. Hence if every `Δ_I` is at most `exp (M - V #I)` in norm, the
perturbed determinant is at most `2 ^ L exp (M - L V)` (`Matrix.norm_det_add_smul_le`): each of
the `2 ^ L` terms is at most `exp (M - L V)`.

In interpolation determinant proofs of transcendence measures, `A` collects the values of
auxiliary functions at the interpolation points with the unknown linear form `Λ` replaced by `0`,
`c = Λ` is small, and the `Δ_I` are bounded by Schwarz's lemma through a lower bound for their
order of vanishing that is quadratic in `#I`. The bound then takes Waldschmidt's form
(`Matrix.norm_det_add_smul_le_of_sq`): if
`‖Δ_I‖ ≤ exp (-χ₀ #I ^ 2 + (χ₁ - V) #I + χ₂)` for every `I`, with `χ₀ > 0`, then
`‖det (A + c • B)‖ ≤ exp (-L V + χ₁ ^ 2 / (4 χ₀) + χ₂ + L log 2)`, the maximum of
`χ₁ x - χ₀ x ^ 2` being `χ₁ ^ 2 / (4 χ₀)`.

Waldschmidt states his Lemma 7.4 with `χ₀ #I ^ (1 + 1 / r)` for a real `r > 0`, and the bound
`(r / χ₀) ^ r (χ₁ / (r + 1)) ^ (r + 1)` for the maximum; its applications in his book (the
proofs of Proposition 7.6, Proposition 9.13 and §10.7) take `r = 1`, which is the form proved
here. Any other exponent is covered by `Matrix.norm_det_add_smul_le` once the maximum is bounded.
He also states the hypotheses and the conclusion with `log |Δ_I|` and `log |Δ|`; the bounds here
are on norms, so that a vanishing `Δ_I` or `Δ` needs no separate treatment.

For entrywise exponential perturbations `G r c = A r c * exp (u r c * Λ)`, the lemma
`Matrix.exists_eq_add_smul_of_eq_mul_exp` supplies the remainder matrix in `G = A + Λ • R`.
If `‖u r c‖ ≤ B`, `B * ‖Λ‖ ≤ 1` and `‖A r c‖ ≤ M r c`, its entries satisfy
`‖R r c‖ ≤ 2 * B * M r c`, including when `Λ = 0` and for arbitrary rectangular index types.

## Main results

* `Matrix.exists_eq_add_smul_of_eq_mul_exp`: a bounded remainder for entrywise exponential
  perturbations.
* `Matrix.norm_det_add_smul_le`: if `‖c‖ ≤ exp (-V)` and `‖Δ_I‖ ≤ exp (M - V #I)` for every set
  `I` of rows, then `‖det (A + c • B)‖ ≤ 2 ^ L exp (M - L V)`.
* `Matrix.norm_det_add_smul_le_of_sq`: Waldschmidt's Lemma 7.4 for `r = 1`.

## References

* M. Laurent, *Linear forms in two logarithms and interpolation determinants*, Acta Arith. 66
  (1994), 181–199.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  Lemma 7.4.
-/

public section

open Finset Real

namespace Matrix

/-- An entrywise exponential perturbation `G r c = A r c * exp (u r c * Λ)`, with
`‖u r c‖ ≤ B`, `B * ‖Λ‖ ≤ 1` and `‖A r c‖ ≤ M r c`, admits a bounded remainder:
`G = A + Λ • R` with `‖R r c‖ ≤ 2 * B * M r c`. The entry bounds may depend on both indices;
neither finiteness of the indices nor nonvanishing of `Λ` is required. -/
theorem exists_eq_add_smul_of_eq_mul_exp {ι κ : Type*} {A G : Matrix ι κ ℂ} {Λ : ℂ}
    {u : ι → κ → ℂ} {B : ℝ} {M : ι → κ → ℝ}
    (hG : ∀ r c, G r c = A r c * Complex.exp (u r c * Λ))
    (hu : ∀ r c, ‖u r c‖ ≤ B) (hB : B * ‖Λ‖ ≤ 1)
    (hM : ∀ r c, ‖A r c‖ ≤ M r c) :
    ∃ R : Matrix ι κ ℂ, G = A + Λ • R ∧ ∀ r c, ‖R r c‖ ≤ 2 * B * M r c := by
  by_cases hΛ : Λ = 0
  · refine ⟨0, ?_, fun r c ↦ ?_⟩
    · ext r c
      simpa only [hΛ, mul_zero, Complex.exp_zero, mul_one,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, add_zero] using hG r c
    · simp only [Matrix.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hu r c)))
        ((norm_nonneg _).trans (hM r c))
  refine ⟨Matrix.of (fun r c ↦ (G r c - A r c) / Λ), ?_, ?_⟩
  · ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [mul_div_cancel₀ _ hΛ]
    ring
  · intro r c
    have hz : ‖u r c * Λ‖ ≤ B * ‖Λ‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hu r c) (norm_nonneg _)
    have hdiff : ‖G r c - A r c‖ ≤ (2 * B * M r c) * ‖Λ‖ := by
      rw [hG, ← mul_sub_one, norm_mul]
      calc
        _ ≤ M r c * (2 * (B * ‖Λ‖)) :=
          mul_le_mul (hM r c)
            ((Complex.norm_exp_sub_one_le (hz.trans hB)).trans
              (mul_le_mul_of_nonneg_left hz (by norm_num)))
            (norm_nonneg _) ((norm_nonneg _).trans (hM r c))
        _ = _ := by ring
    simpa only [Matrix.of_apply, norm_div] using (div_le_iff₀ (norm_pos_iff.mpr hΛ)).2 hdiff

variable {n R : Type*} [Fintype n] [DecidableEq n] [SeminormedCommRing R]

/-- **Laurent's bound for the determinant of a small perturbation.** Let `L` be the number of
rows, `‖c‖ ≤ exp (-V)`, and suppose that for every set `I` of rows the determinant `Δ_I` of the
matrix whose rows in `I` are those of `A` and whose other rows are those of `B` satisfies
`‖Δ_I‖ ≤ exp (M - V #I)`. Then `‖det (A + c • B)‖ ≤ 2 ^ L exp (M - L V)`. -/
theorem norm_det_add_smul_le (A B : Matrix n n R) {c : R} {V M : ℝ} (hc : ‖c‖ ≤ exp (-V))
    (h : ∀ I : Finset n, ‖(of fun i ↦ if i ∈ I then A i else B i).det‖ ≤ exp (M - V * #I)) :
    ‖(A + c • B).det‖ ≤ 2 ^ Fintype.card n * exp (M - V * Fintype.card n) := by
  rw [det_add_smul_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  -- Each of the `2 ^ L` terms `c ^ (L - #I) Δ_I` is at most `exp (M - L V)`.
  have hterm (I : Finset n) : ‖c ^ (Fintype.card n - #I) *
      (of fun i ↦ if i ∈ I then A i else B i).det‖ ≤ exp (M - V * Fintype.card n) := by
    have hpow : ‖c ^ (Fintype.card n - #I) * (of fun i ↦ if i ∈ I then A i else B i).det‖ ≤
        ‖c‖ ^ (Fintype.card n - #I) * ‖(of fun i ↦ if i ∈ I then A i else B i).det‖ := by
      rcases Nat.eq_zero_or_pos (Fintype.card n - #I) with h0 | h0
      · simp [h0]
      · exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_pow_le' c h0) (norm_nonneg _))
    refine hpow.trans ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg c) hc _) (h I) (norm_nonneg _)
      (pow_nonneg (exp_pos _).le _)).trans_eq ?_)
    rw [← exp_natCast_mul, ← exp_add, Nat.cast_sub (card_le_univ I)]
    congr 1
    ring
  refine (sum_le_sum fun I _ ↦ hterm I).trans_eq ?_
  simp

/-- **Laurent's bound, Waldschmidt's form** (Waldschmidt, *Diophantine Approximation on Linear
Algebraic Groups*, Lemma 7.4, for `r = 1`). Let `L` be the number of rows, `‖c‖ ≤ exp (-V)` and
`χ₀ > 0`, and suppose that for every set `I` of rows the determinant `Δ_I` of the matrix whose
rows in `I` are those of `A` and whose other rows are those of `B` satisfies
`‖Δ_I‖ ≤ exp (-χ₀ #I ^ 2 + (χ₁ - V) #I + χ₂)`. Then
`‖det (A + c • B)‖ ≤ exp (-L V + χ₁ ^ 2 / (4 χ₀) + χ₂ + L log 2)`. -/
theorem norm_det_add_smul_le_of_sq (A B : Matrix n n R) {c : R} {V χ₀ χ₁ χ₂ : ℝ}
    (hc : ‖c‖ ≤ exp (-V)) (hχ₀ : 0 < χ₀)
    (h : ∀ I : Finset n, ‖(of fun i ↦ if i ∈ I then A i else B i).det‖ ≤
      exp (-χ₀ * #I ^ 2 + (χ₁ - V) * #I + χ₂)) :
    ‖(A + c • B).det‖ ≤
      exp (-(Fintype.card n * V) + χ₁ ^ 2 / (4 * χ₀) + χ₂ + Fintype.card n * log 2) := by
  -- The maximum of `χ₁ x - χ₀ x ^ 2` is `χ₁ ^ 2 / (4 χ₀)`.
  have hmax (x : ℝ) : χ₁ * x - χ₀ * x ^ 2 ≤ χ₁ ^ 2 / (4 * χ₀) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (χ₁ - 2 * χ₀ * x)]
  refine (norm_det_add_smul_le A B (M := χ₁ ^ 2 / (4 * χ₀) + χ₂) hc fun I ↦
    (h I).trans (exp_le_exp.2 ?_)).trans_eq ?_
  · linarith [hmax #I]
  · have h2 : (2 : ℝ) ^ Fintype.card n = exp (Fintype.card n * log 2) := by
      rw [exp_natCast_mul, exp_log two_pos]
    rw [h2, ← exp_add]
    congr 1
    ring

end Matrix
