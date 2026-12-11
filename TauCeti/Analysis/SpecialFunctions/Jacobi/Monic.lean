/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# The monic Jacobi polynomials and their derivatives

For `-1 < α` and `-1 < β` the Jacobi measure `(1 - x) ^ α (1 + x) ^ β dx` on `(-1, 1)` is an
orthogonality measure, and its monic orthogonal polynomials
`pₙ^{α,β} = TauCeti.OrthogonalPolynomials.monic (jacobiMeasure α β) n` are the Jacobi polynomials
`Pₙ^{(α,β)}` divided by their leading coefficients. The derivative relation
`(Pₙ₊₁^{(α,β)})' = ((n + α + β + 2) / 2) Pₙ^{(α+1,β+1)}` then becomes, for the monic polynomials,

`(pₙ₊₁^{α,β})' = (n + 1) pₙ^{α+1,β+1}`,

and the norm sequence of the Jacobi polynomials gives the norms of the derivatives,

`∫ ((pₙ^{α,β})')² dμ^{α+1,β+1} = n (n + α + β + 1) ∫ (pₙ^{α,β})² dμ^{α,β}`,

with `μ^{α,β} = jacobiMeasure α β`. The factor `n (n + α + β + 1)` is the eigenvalue of the
Jacobi differential operator at degree `n`. The hypotheses `-1 < α` and `-1 < β` cannot be
dropped: for `α = -3/2` and `β = 1` the measure is infinite, the Gram–Schmidt pairings are junk
values of non-integrable integrands, `p₁^{α,β} = X` and `p₂^{α,β} = X²`, and both identities fail
at degree `1`.

## Main statements

* `Polynomial.isOrthogonalityMeasure_jacobiMeasure`: the Jacobi measure is an orthogonality
  measure for `-1 < α`, `-1 < β`.
* `Polynomial.monic_jacobiMeasure`: its monic orthogonal polynomials are
  `C (Pₙ^{(α,β)}).leadingCoeff⁻¹ * Pₙ^{(α,β)}`.
* `Polynomial.pairing_monic_self_jacobiMeasure`: their squared norms are `hₙ / kₙ²`, with
  `hₙ = Polynomial.jacobiNormSq α β n` and `kₙ` the leading coefficient of `Pₙ^{(α,β)}`.
* `Polynomial.derivative_monic_jacobiMeasure`: `(pₙ₊₁^{α,β})' = (n + 1) pₙ^{α+1,β+1}`.
* `Polynomial.pairing_derivative_monic_jacobiMeasure`: the norms of the derivatives.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics 41, Springer, 2011, §3.2: (3.98)–(3.100), p. 72,
  for the derivative relation, and Corollary 3.5, (3.97), p. 71, with the eigenvalue (3.91) of
  Theorem 3.16, p. 70, for the norms of the derivatives.
* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>, 18.9.15 and
  Table 18.3.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.OrthogonalPolynomials

namespace Polynomial

variable {α β : ℝ}

/-- **The Jacobi measure is an orthogonality measure** for `-1 < α` and `-1 < β`: every moment is
finite and the support is infinite. For `α ≤ -1` or `β ≤ -1` the measure is infinite,
so already the moment `∫ 1` diverges. -/
theorem isOrthogonalityMeasure_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonalityMeasure (jacobiMeasure α β) := by
  refine ⟨fun n => by simpa using integrable_eval_jacobiMeasure hα hβ (X ^ n), ?_⟩
  rw [jacobiMeasure_def]
  refine (isOrthogonalityMeasure_withDensity ?_ fun n => ?_).support_infinite
  · rw [integral_jacobiWeight hα hβ]
    exact mul_pos (rpow_pos_of_pos two_pos _) (beta_pos (by linarith) (by linarith))
  · have hb : Integrable (fun x : ℝ => |x| ^ n) (jacobiMeasure α β) := by
      simpa using (integrable_eval_jacobiMeasure hα hβ (X ^ n)).abs
    simpa only [smul_eq_mul, mul_comm] using integrable_jacobiMeasure_iff.1 hb

/-- **The monic Jacobi polynomials.** For `-1 < α` and `-1 < β`, the monic orthogonal polynomials
of the Jacobi measure are the Jacobi polynomials divided by their leading coefficients,
`monic (jacobiMeasure α β) n = C (Pₙ^{(α,β)}).leadingCoeff⁻¹ * Pₙ^{(α,β)}`. -/
theorem monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    monic (jacobiMeasure α β) n = C (jacobi α β n).leadingCoeff⁻¹ * jacobi α β n := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hdeg := degree_jacobi_real (by linarith : -2 < α + β) n
  have hlc : (jacobi α β n).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_coe_le_degree hdeg.ge)
  refine (eq_monic hμ.integrable_pow (hμ.natCast_le_encard_support n) ?_ ?_ fun q hq => ?_).symm
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  · rw [natDegree_C_mul (inv_ne_zero hlc), natDegree_eq_of_degree_eq_some hdeg]
  · rw [pairing_C_mul_left, pairing_comm, pairing_def,
      integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ
        (degree_le_natDegree.trans_lt (by exact_mod_cast hq)), mul_zero]

/-- **The norms of the monic Jacobi polynomials.** For `-1 < α` and `-1 < β`, the squared norm of
`pₙ^{α,β}` in `L²(jacobiMeasure α β)` is `hₙ / kₙ²`, where `hₙ = Polynomial.jacobiNormSq α β n`
is the squared norm of `Pₙ^{(α,β)}` and `kₙ` its leading coefficient. -/
theorem pairing_monic_self_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    pairing (jacobiMeasure α β) (monic (jacobiMeasure α β) n) (monic (jacobiMeasure α β) n) =
      jacobiNormSq α β n / (jacobi α β n).leadingCoeff ^ 2 := by
  rw [monic_jacobiMeasure hα hβ, pairing_C_mul_left, pairing_C_mul_right, pairing_def,
    integral_jacobi_mul_jacobi_jacobiMeasure hα hβ, ite_eq_left rfl]
  field_simp

/-- The derivative of `pₙ₊₁^{α,β}` as a multiple of `Pₙ^{(α+1,β+1)}`, from the derivative relation
of the Jacobi polynomials. -/
private theorem derivative_monic_jacobiMeasure_eq (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    derivative (monic (jacobiMeasure α β) (n + 1)) =
      C ((jacobi α β (n + 1)).leadingCoeff⁻¹ * (2⁻¹ * ((n : ℝ) + α + β + 2))) *
        jacobi (α + 1) (β + 1) n := by
  rw [monic_jacobiMeasure hα hβ, derivative_C_mul, derivative_jacobi, Algebra.smul_def,
    algebraMap_apply]
  simp only [← mul_assoc, ← C_mul]
  norm_num

/-- **The derivative relation for the monic Jacobi polynomials.** For `-1 < α` and `-1 < β`,
`(pₙ₊₁^{α,β})' = (n + 1) pₙ^{α+1,β+1}`, where `pₙ^{α,β} = monic (jacobiMeasure α β) n`
(Shen–Tang–Wang, (3.98)–(3.100)). -/
theorem derivative_monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    derivative (monic (jacobiMeasure α β) (n + 1)) =
      C ((n : ℝ) + 1) * monic (jacobiMeasure (α + 1) (β + 1)) n := by
  have hlc : (jacobi (α + 1) (β + 1) n).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_coe_le_degree (degree_jacobi_real (by linarith) n).ge)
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
  have hL : (jacobi α β (m + 1)).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_coe_le_degree (degree_jacobi_real (by linarith) _).ge)
  rw [derivative_monic_jacobiMeasure_eq hα hβ, pairing_C_mul_left, pairing_C_mul_right,
    pairing_def, integral_jacobi_mul_jacobi_jacobiMeasure (by linarith) (by linarith),
    ite_eq_left rfl, pairing_monic_self_jacobiMeasure hα hβ]
  push_cast
  field_simp
  linear_combination ((m : ℝ) + α + β + 2) * hN

end Polynomial
