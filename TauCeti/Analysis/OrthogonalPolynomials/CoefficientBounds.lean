/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import TauCeti.Analysis.OrthogonalPolynomials.FiniteSupport
import TauCeti.Analysis.OrthogonalPolynomials.LeastSquares
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Bounds for the recurrence coefficients of orthogonal polynomials

Let `α_n` and `β_n` be the coefficients of the recurrence
`p_{n+1} = (x - α_n) p_n - β_n p_{n-1}` of the monic orthogonal polynomials of a measure `μ` on
`ℝ`. If `μ` is an orthogonality measure concentrated on `[a, b]`, then `a < α_n < b`, because
`α_n` is the mean of `x` for
the measure `p_n² dμ`, and `0 < β_{n+1} ≤ ((b - a) / 2)² ≤ max (a², b²)`, because `β_{n+1}` is the
quotient of the squared norms of `p_{n+1}` and `p_n`, and `p_{n+1}` has the least norm among the
monic polynomials of its degree, one of which is `(x - c) p_n`. The upper bounds for `β_{n+1}`
hold for every measure concentrated on `[a, b]`.

## Main results

* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.lt_alpha`,
  `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.alpha_lt`: a lower or an upper bound for `x`
  that holds almost everywhere is a strict bound for `α_n` for an orthogonality measure.
* `TauCeti.OrthogonalPolynomials.beta_succ_le_sq`: if `|x - c| ≤ r` almost everywhere, then
  `β_{n+1} ≤ r²`.
* `TauCeti.OrthogonalPolynomials.beta_succ_le_sq_half_length`: `β_{n+1} ≤ ((b - a) / 2)²` for a
  measure concentrated on `[a, b]`.
* `TauCeti.OrthogonalPolynomials.alpha_mem_Ioo_beta_le`: `a < α_n < b` and
  `0 < β_{n+1} ≤ max (a², b²)` for an orthogonality measure concentrated on `[a, b]`.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.28, p. 12.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- For an orthogonality measure concentrated on `[a, ∞)`, `a < α_n`. -/
theorem lt_alpha {a : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ x) (n : ℕ) : a < alpha μ n := by
  have hp := monic_ne_zero μ n
  have h := hμ.pairing_mul_self_pos (X_sub_C_ne_zero a) (by simpa using ha) hp
  rw [sub_mul, pairing_sub_left hμ.integrable_pow, pairing_C_mul_left, sub_pos] at h
  rw [alpha_def, normSqX_eq_pairing, lt_div_iff₀ (hμ.normSq_pos hp), normSq_def]
  exact h

/-- For an orthogonality measure concentrated on `(-∞, b]`, `α_n < b`. -/
theorem alpha_lt {b : ℝ} (hb : ∀ᵐ x ∂μ, x ≤ b) (n : ℕ) : alpha μ n < b := by
  have hp := monic_ne_zero μ n
  have hr : C b - X ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.2 (X_sub_C_ne_zero b)
  have h := hμ.pairing_mul_self_pos hr (by simpa using hb) hp
  rw [sub_mul, pairing_sub_left hμ.integrable_pow, pairing_C_mul_left, sub_pos] at h
  rw [alpha_def, normSqX_eq_pairing, div_lt_iff₀ (hμ.normSq_pos hp), normSq_def]
  exact h

end IsOrthogonalityMeasure

/-- The bound `β_{n+1} ≤ r²` for a finite measure concentrated on `[c - r, c + r]`. -/
private theorem beta_succ_le_sq_of_isFiniteMeasure [IsFiniteMeasure μ] {c r : ℝ}
    (hr : ∀ᵐ x ∂μ, |x - c| ≤ r) (n : ℕ) : beta μ (n + 1) ≤ r ^ 2 := by
  have hint := integrable_pow_of_ae_abs_le (R := r + |c|)
    (hr.mono fun x hx => sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub x c).trans hx))
  rw [beta_succ]
  refine div_le_of_le_mul₀ (normSq_nonneg μ _ n) (sq_nonneg r) ?_
  -- compare `p_{n+1}` with the monic polynomial `(x - c) p_n` of the same degree
  have hq : ((X - C c) * monic μ n).Monic := (monic_X_sub_C c).mul (monic_monic μ n)
  have hdeg : ((X - C c) * monic μ n).natDegree = n + 1 := by
    rw [(monic_X_sub_C c).natDegree_mul (monic_monic μ n), natDegree_X_sub_C, natDegree_monic,
      add_comm]
  have hle := pairing_monic_le hint hq
  rw [hdeg, ← normSq_def] at hle
  refine hle.trans ?_
  rw [normSq_def, ← pairing_C_mul_left, pairing_def, pairing_def]
  refine integral_mono_ae (integrable_eval_mul_eval hint _ _) (integrable_eval_mul_eval hint _ _) ?_
  filter_upwards [hr] with x hx
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  nlinarith [mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2)
    (sq_nonneg ((monic μ n).eval x))]

/-- If `μ` is concentrated on the interval `[c - r, c + r]`, then `β_{n+1} ≤ r²`. The measure need
not be finite: integrals that diverge have the value `0`. -/
theorem beta_succ_le_sq {c r : ℝ} (hr : ∀ᵐ x ∂μ, |x - c| ≤ r) (n : ℕ) :
    beta μ (n + 1) ≤ r ^ 2 := by
  classical
  by_cases h : ∃ d ≤ n, Integrable (fun x : ℝ => x ^ (2 * d)) μ
  · -- pass to the finite measure `x²ᵈ dμ` for the least `d` for which it is finite
    obtain ⟨d, ⟨hdn, hd⟩, hmin⟩ : ∃ d, (d ≤ n ∧ Integrable (fun x : ℝ => x ^ (2 * d)) μ) ∧
        ∀ k < d, ¬Integrable (fun x : ℝ => x ^ (2 * k)) μ :=
      ⟨Nat.find h, Nat.find_spec h, fun k hk hi =>
        Nat.find_min h hk ⟨hk.le.trans (Nat.find_spec h).1, hi⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdn
    set ν := μ.withDensity fun x => ENNReal.ofReal |(X ^ (2 * d) : ℝ[X]).eval x|
    have : IsFiniteMeasure ν :=
      isFiniteMeasure_withDensity_ofReal (by simpa using hd.abs.hasFiniteIntegral)
    have hnorm (k : ℕ) : normSq μ (monic μ) (d + k) = normSq ν (monic ν) k := by
      rw [normSq_def, monic_add_eq_X_pow_mul hmin, pairing_X_pow_mul_X_pow_mul, normSq_def]
    rw [beta_succ, add_assoc, hnorm, hnorm, ← beta_succ]
    exact beta_succ_le_sq_of_isFiniteMeasure (withDensity_absolutelyContinuous _ _ hr) m
  · push Not at h
    rw [beta_succ, normSq_def μ _ n, monic_eq_X_pow fun k hk => h k hk.le,
      pairing_X_pow_self_eq_zero (h n le_rfl), div_zero]
    exact sq_nonneg r

/-- If `μ` is concentrated on `[a, b]`, then `β_{n+1} ≤ ((b - a) / 2)²`. -/
theorem beta_succ_le_sq_half_length {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (n : ℕ) :
    beta μ (n + 1) ≤ ((b - a) / 2) ^ 2 := by
  refine beta_succ_le_sq (c := (a + b) / 2) ?_ n
  simpa only [Real.Icc_eq_closedBall, Metric.mem_closedBall, Real.dist_eq] using hab

/-- **Bounds for the recurrence coefficients** (Gautschi, Theorem 1.28). For an orthogonality
measure concentrated on `[a, b]`, `a < α_n < b` and `0 < β_{n+1} ≤ max (a², b²)`. -/
theorem alpha_mem_Ioo_beta_le (hμ : IsOrthogonalityMeasure μ) {a b : ℝ}
    (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (n : ℕ) :
    alpha μ n ∈ Set.Ioo a b ∧ 0 < beta μ (n + 1) ∧ beta μ (n + 1) ≤ max (a ^ 2) (b ^ 2) := by
  refine ⟨⟨hμ.lt_alpha (hab.mono fun _ hx => hx.1) n, hμ.alpha_lt (hab.mono fun _ hx => hx.2) n⟩,
    beta_pos hμ n, (beta_succ_le_sq_half_length hab n).trans ?_⟩
  nlinarith [sq_nonneg (a + b), le_max_left (a ^ 2) (b ^ 2), le_max_right (a ^ 2) (b ^ 2)]

end TauCeti.OrthogonalPolynomials
