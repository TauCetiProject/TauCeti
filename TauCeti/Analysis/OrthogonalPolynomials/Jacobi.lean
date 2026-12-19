/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# The Jacobi polynomials as an orthogonal system

For `-1 < α` and `-1 < β` the Jacobi measure `(1 - x) ^ α (1 + x) ^ β dx` on `(-1, 1)` is an
orthogonality measure, and the Jacobi polynomials `Pₙ^{(α,β)}` are an orthogonal system for it
with squared norms `Polynomial.jacobiNormSq α β n` (DLMF 18.2.1 with Table 18.3.1). This places
them in the general theory of `TauCeti.OrthogonalPolynomials`: for instance the
Christoffel–Darboux identity `TauCeti.OrthogonalPolynomials.cdKernel_eq` applies to them.

## Main results

* `TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_jacobiMeasure`: the Jacobi measure is
  an orthogonality measure.
* `TauCeti.OrthogonalPolynomials.isOrthogonal_jacobi`: the Jacobi polynomials are an orthogonal
  system for it.
* `TauCeti.OrthogonalPolynomials.normSq_jacobi`: their squared norms are
  `Polynomial.jacobiNormSq α β n`.
* `TauCeti.OrthogonalPolynomials.monic_jacobiMeasure`: the monic orthogonal polynomials
  `pₙ^{α,β} = monic (jacobiMeasure α β) n` are `C (Pₙ^{(α,β)}).leadingCoeff⁻¹ * Pₙ^{(α,β)}`.
* `TauCeti.OrthogonalPolynomials.normSq_monic_jacobiMeasure`: their squared norms are
  `hₙ / kₙ²`, with `hₙ = Polynomial.jacobiNormSq α β n` and `kₙ` the leading coefficient of
  `Pₙ^{(α,β)}`.
* `TauCeti.OrthogonalPolynomials.pairing_jacobiMeasure_zero_zero`: for `α = β = 0` the pairing is
  `∫ p q` over `[-1, 1]`.
* `TauCeti.OrthogonalPolynomials.derivative_monic_jacobiMeasure`:
  `(pₙ₊₁^{α,β})' = (n + 1) pₙ^{α+1,β+1}`.
* `TauCeti.OrthogonalPolynomials.pairing_derivative_monic_jacobiMeasure`: the norms of the
  derivatives, `∫ ((pₙ^{α,β})')² dμ^{α+1,β+1} = n (n + α + β + 1) ∫ (pₙ^{α,β})² dμ^{α,β}` with
  `μ^{α,β} = jacobiMeasure α β`. The factor `n (n + α + β + 1)` is the eigenvalue of the Jacobi
  differential operator at degree `n`.

The hypotheses `-1 < α` and `-1 < β` cannot be dropped from the last two: for `α = -3/2` and
`β = 1` the measure is infinite, the Gram–Schmidt pairings are junk values of non-integrable
integrands, `p₁^{α,β} = X` and `p₂^{α,β} = X²`, and both identities fail at degree `1`.

## References

* *NIST Digital Library of Mathematical Functions*, 18.2.1, 18.9.15 and Table 18.3.1.
* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics 41, Springer, 2011, §3.2: (3.98)–(3.100), p. 72,
  for the derivative relation, and Corollary 3.5, (3.97), p. 71, with the eigenvalue (3.91) of
  Theorem 3.16, p. 70, for the norms of the derivatives.
-/

public section

open MeasureTheory Polynomial Real Set

namespace TauCeti.OrthogonalPolynomials

variable {α β : ℝ}

/-- For `-1 < α` and `-1 < β` the Jacobi measure `(1 - x) ^ α (1 + x) ^ β dx` on `(-1, 1)` is an
orthogonality measure. -/
theorem isOrthogonalityMeasure_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonalityMeasure (jacobiMeasure α β) := by
  have hmass := integral_jacobiMeasure (α := α) (β := β) fun _ ↦ (1 : ℝ)
  simp only [integral_const, smul_eq_mul, mul_one, jacobiMeasure_real_univ hα hβ,
    ← jacobiNormSq_zero] at hmass
  rw [jacobiMeasure_def]
  refine isOrthogonalityMeasure_withDensity (hmass ▸ jacobiNormSq_pos hα hβ 0) fun k ↦ ?_
  have h := integrable_jacobiMeasure_iff.mp (integrable_eval_jacobiMeasure hα hβ (X ^ k)).abs
  simpa [abs_pow, mul_comm] using h

/-- For `-1 < α` and `-1 < β` the Jacobi polynomials `Pₙ^{(α,β)}` are an orthogonal system for the
Jacobi measure. -/
theorem isOrthogonal_jacobi (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonal (jacobiMeasure α β) (jacobi α β) where
  natDegree_eq n :=
    natDegree_jacobi α β n (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
  ne_zero n h :=
    coeff_jacobi_self_ne_zero (α := α) (β := β)
      (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
      (by rw [h, coeff_zero])
  pairing_eq_zero m n hmn := by
    rw [pairing_def, integral_jacobi_mul_jacobi_jacobiMeasure hα hβ, ite_eq_right hmn]

/-- For `-1 < α` and `-1 < β` the squared norm of `Pₙ^{(α,β)}` for the Jacobi measure is
`Polynomial.jacobiNormSq α β n`. -/
theorem normSq_jacobi (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    normSq (jacobiMeasure α β) (jacobi α β) n = jacobiNormSq α β n := by
  rw [normSq_def, pairing_def, integral_jacobi_mul_jacobi_jacobiMeasure hα hβ, ite_eq_left rfl]

/-- **The monic Jacobi polynomials.** For `-1 < α` and `-1 < β`, the monic orthogonal polynomials
of the Jacobi measure are the Jacobi polynomials divided by their leading coefficients,
`monic (jacobiMeasure α β) n = C (Pₙ^{(α,β)}).leadingCoeff⁻¹ * Pₙ^{(α,β)}`. -/
theorem monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    monic (jacobiMeasure α β) n = C (jacobi α β n).leadingCoeff⁻¹ * jacobi α β n := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hlc := leadingCoeff_jacobi_ne_zero_real (by linarith : -2 < α + β) n
  nth_rw 2 [(isOrthogonal_jacobi hα hβ).eq_C_leadingCoeff_mul_monic hμ.integrable_pow
    (hμ.natCast_le_encard_support n)]
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, one_mul]

/-- **The norms of the monic Jacobi polynomials.** For `-1 < α` and `-1 < β`, the squared norm of
`pₙ^{α,β}` in `L²(jacobiMeasure α β)` is `hₙ / kₙ²`, where `hₙ = Polynomial.jacobiNormSq α β n`
is the squared norm of `Pₙ^{(α,β)}` and `kₙ` its leading coefficient. -/
theorem normSq_monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    normSq (jacobiMeasure α β) (monic (jacobiMeasure α β)) n =
      jacobiNormSq α β n / (jacobi α β n).leadingCoeff ^ 2 := by
  rw [normSq_def, monic_jacobiMeasure hα hβ, pairing_C_mul_left, pairing_C_mul_right,
    ← normSq_def, normSq_jacobi hα hβ]
  field_simp

/-- The derivative of `pₙ₊₁^{α,β}` as a multiple of `Pₙ^{(α+1,β+1)}`, from the derivative relation
of the Jacobi polynomials. -/
private theorem derivative_monic_jacobiMeasure_eq (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    derivative (monic (jacobiMeasure α β) (n + 1)) =
      C ((jacobi α β (n + 1)).leadingCoeff⁻¹ * (2⁻¹ * ((n : ℝ) + α + β + 2))) *
        jacobi (α + 1) (β + 1) n := by
  rw [monic_jacobiMeasure hα hβ, derivative_C_mul, derivative_jacobi, Algebra.smul_def,
    Polynomial.algebraMap_apply]
  simp only [← mul_assoc, ← C_mul]
  norm_num

/-- **The derivative relation for the monic Jacobi polynomials.** For `-1 < α` and `-1 < β`,
`(pₙ₊₁^{α,β})' = (n + 1) pₙ^{α+1,β+1}`, where `pₙ^{α,β} = monic (jacobiMeasure α β) n`
(Shen–Tang–Wang, (3.98)–(3.100)). -/
@[simp]
theorem derivative_monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    derivative (monic (jacobiMeasure α β) (n + 1)) =
      C ((n : ℝ) + 1) * monic (jacobiMeasure (α + 1) (β + 1)) n := by
  have hlc := leadingCoeff_jacobi_ne_zero_real (by linarith : -2 < α + 1 + (β + 1)) n
  -- Both sides are multiples of `pₙ^{α+1,β+1}`; the coefficients of `Xⁿ` identify the scalar.
  have h : derivative (monic (jacobiMeasure α β) (n + 1)) =
      C ((jacobi α β (n + 1)).leadingCoeff⁻¹ * (2⁻¹ * ((n : ℝ) + α + β + 2)) *
        (jacobi (α + 1) (β + 1) n).leadingCoeff) * monic (jacobiMeasure (α + 1) (β + 1)) n := by
    rw [derivative_monic_jacobiMeasure_eq hα hβ, monic_jacobiMeasure (by linarith) (by linarith),
      ← mul_assoc (C _) (C _), ← C_mul, mul_inv_cancel_right₀ hlc]
  have hc := congrArg (fun p => p.coeff n) h
  have h1 := (monic_monic (jacobiMeasure α β) (n + 1)).coeff_natDegree
  have h2 := (monic_monic (jacobiMeasure (α + 1) (β + 1)) n).coeff_natDegree
  rw [natDegree_monic] at h1 h2
  simp only [coeff_derivative, coeff_C_mul, h1, h2, one_mul, mul_one] at hc
  rw [h, ← hc]

/-- **The norms of the derivatives of the monic Jacobi polynomials.** For `-1 < α` and `-1 < β`,
`∫ ((pₙ^{α,β})')² dμ^{α+1,β+1} = n (n + α + β + 1) ∫ (pₙ^{α,β})² dμ^{α,β}`, where
`μ^{α,β} = jacobiMeasure α β` (Shen–Tang–Wang, Corollary 3.5, (3.97)). At `n = 0` both sides
are `0`. -/
theorem pairing_derivative_monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    pairing (jacobiMeasure (α + 1) (β + 1)) (derivative (monic (jacobiMeasure α β) n))
        (derivative (monic (jacobiMeasure α β) n)) =
      n * (n + α + β + 1) * pairing (jacobiMeasure α β) (monic (jacobiMeasure α β) n)
        (monic (jacobiMeasure α β) n) := by
  rcases n with _ | m
  · simp
  have hN := mul_jacobiNormSq_add_one_add_one (α := α) (β := β) (n := m)
    (by linarith [m.cast_nonneg (α := ℝ)])
  have hL := leadingCoeff_jacobi_ne_zero_real (by linarith : -2 < α + β) (m + 1)
  rw [derivative_monic_jacobiMeasure_eq hα hβ, pairing_C_mul_left, pairing_C_mul_right,
    ← normSq_def, normSq_jacobi (by linarith) (by linarith), ← normSq_def,
    normSq_monic_jacobiMeasure hα hβ]
  push_cast
  field_simp
  linear_combination ((m : ℝ) + α + β + 2) * hN

/-- The pairing of the Jacobi measure with `α = β = 0`, the Legendre case, is the integral of the
product over `[-1, 1]`. -/
theorem pairing_jacobiMeasure_zero_zero (p q : ℝ[X]) :
    pairing (jacobiMeasure 0 0) p q = ∫ x in (-1 : ℝ)..1, p.eval x * q.eval x := by
  rw [pairing_def, jacobiMeasure_zero_zero, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

end TauCeti.OrthogonalPolynomials
