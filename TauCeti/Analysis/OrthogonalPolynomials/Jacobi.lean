/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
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
* `TauCeti.OrthogonalPolynomials.zeros_jacobiMeasure_mem_Ioo`: the zeros of its monic orthogonal
  polynomials lie in `(-1, 1)`.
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
* `TauCeti.OrthogonalPolynomials.pairing_jacobiMeasure_add_one_add_one`: raising `α` and `β` by one
  puts the factor `1 - x²` into the pairing.
* `TauCeti.OrthogonalPolynomials.lintegral_enorm_sq_one_sub_X_sq_mul_jacobiMeasure`:
  `∫ ((1 - x²) q)² dμ^{α,β} = ∫ q² dμ^{α+2,β+2}` with `μ^{α,β} = jacobiMeasure α β`, for
  `α, β > -3`.
* `TauCeti.OrthogonalPolynomials.derivative_monic_jacobiMeasure`:
  `(pₙ₊₁^{α,β})' = (n + 1) pₙ^{α+1,β+1}`.
* `TauCeti.OrthogonalPolynomials.pairing_derivative_monic_jacobiMeasure`: the norms of the
  derivatives, `∫ ((pₙ^{α,β})')² dμ^{α+1,β+1} = n (n + α + β + 1) ∫ (pₙ^{α,β})² dμ^{α,β}` with
  `μ^{α,β} = jacobiMeasure α β`. The factor `n (n + α + β + 1)` is the eigenvalue of the Jacobi
  differential operator at degree `n`.
* `TauCeti.OrthogonalPolynomials.pairing_derivative_self_jacobiMeasure_le`: the inverse inequality
  `∫ q'² dμ^{α+1,β+1} ≤ n (n + α + β + 1) ∫ q² dμ^{α,β}` for polynomials `q` of degree at most `n`.
* `TauCeti.OrthogonalPolynomials.pairing_derivative_one_sub_X_sq_mul_le`:
  `∫ p'² ≤ n (n + 1) ∫ p² / (1 - x²)` for `p` of degree at most `n + 1` with `p(±1) = 0`.

The hypotheses `-1 < α` and `-1 < β` cannot be dropped from `derivative_monic_jacobiMeasure` and
`pairing_derivative_monic_jacobiMeasure`: for `α = -3/2` and `β = 1` the measure is infinite, the
Gram–Schmidt pairings are junk values of non-integrable integrands, `p₁^{α,β} = X` and
`p₂^{α,β} = X²`, and both identities fail at degree `1`. For the same parameters
`pairing_derivative_self_jacobiMeasure_le` fails for `q = X`, where its right side is `0` and its
left side is positive.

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

/-- Outside the range `-1 < α`, `-1 < β` no monomial is integrable for the Jacobi measure. -/
private theorem not_integrable_pow_jacobiMeasure (h : ¬(-1 < α ∧ -1 < β)) (k : ℕ) :
    ¬Integrable (fun x : ℝ ↦ x ^ k) (jacobiMeasure α β) := by
  refine fun hk ↦ hk.2.ne ?_
  have hc : Continuous fun x : ℝ ↦ ‖x ^ k‖ₑ := by fun_prop
  rcases not_and_or.1 h with h | h
  · exact lintegral_jacobiMeasure_eq_top_of_ne_zero_one (not_lt.1 h) β hc.continuousWithinAt
      (by simp)
  · exact lintegral_jacobiMeasure_eq_top_of_ne_zero_neg_one α (not_lt.1 h) hc.continuousWithinAt
      (by simp)

/-- The zeros of the orthogonal polynomials of the Jacobi measure, for `-1 < α` and `-1 < β` the
zeros of the Jacobi polynomials, lie in `(-1, 1)`. For the other parameters the orthogonal
polynomials are the junk values `Xⁿ`, and their zeros are `0`. -/
theorem zeros_jacobiMeasure_mem_Ioo (α β : ℝ) (n : ℕ) (i : Fin n) :
    zeros (jacobiMeasure α β) n i ∈ Ioo (-1 : ℝ) 1 := by
  by_cases h : -1 < α ∧ -1 < β
  · exact (isOrthogonalityMeasure_jacobiMeasure h.1 h.2).zeros_mem_Ioo
      ((ae_mem_Ioo_jacobiMeasure α β).mono fun _ hx ↦ Ioo_subset_Icc_self hx) n i
  · rw [zeros_eq_of_monotone (v := fun _ ↦ 0) monotone_const
      (by simp [monic_eq_X_pow fun k _ ↦ not_integrable_pow_jacobiMeasure h (2 * k)])]
    norm_num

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

/-- **The inverse inequality for the derivative.** For `-1 < α`, `-1 < β` and a polynomial `q` of
degree at most `n`, `∫ q'² dμ^{α+1,β+1} ≤ n (n + α + β + 1) ∫ q² dμ^{α,β}`, where
`μ^{α,β} = jacobiMeasure α β`. Equality holds for the orthogonal polynomial of degree `n`
(`pairing_derivative_monic_jacobiMeasure`). -/
theorem pairing_derivative_self_jacobiMeasure_le (hα : -1 < α) (hβ : -1 < β) {q : ℝ[X]} {n : ℕ}
    (hq : q.natDegree ≤ n) :
    pairing (jacobiMeasure (α + 1) (β + 1)) (derivative q) (derivative q) ≤
      n * (n + α + β + 1) * pairing (jacobiMeasure α β) q q := by
  have hμ := (isOrthogonalityMeasure_jacobiMeasure hα hβ).integrable_pow
  have hν := (isOrthogonalityMeasure_jacobiMeasure (α := α + 1) (β := β + 1)
    (by linarith) (by linarith)).integrable_pow
  induction n generalizing q with
  | zero => simp [derivative_of_natDegree_zero (Nat.le_zero.1 hq)]
  | succ n ih =>
    -- Split off the component `c p` of `q` along the monic orthogonal polynomial of degree `n + 1`.
    set p := monic (jacobiMeasure α β) (n + 1)
    set c := q.coeff (n + 1)
    set r := q - C c * p with hr
    have hrd : r.natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
      rcases (Nat.succ_le_of_lt hk).eq_or_lt with rfl | hk
      · have hp1 : p.coeff (n + 1) = 1 := by
          simpa only [natDegree_monic] using
            (monic_monic (jacobiMeasure α β) (n + 1)).coeff_natDegree
        rw [hr, coeff_sub, coeff_C_mul, hp1, mul_one, sub_self]
      · rw [hr, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hq.trans_lt hk),
          coeff_eq_zero_of_natDegree_lt ((natDegree_monic _ _).trans_lt hk), mul_zero, sub_zero]
    have hpr : pairing (jacobiMeasure α β) r (C c * p) = 0 := by
      rw [pairing_C_mul_right, pairing_comm, pairing_monic_eq_zero hμ (Nat.lt_succ_of_le hrd),
        mul_zero]
    have hpr' : pairing (jacobiMeasure (α + 1) (β + 1)) (derivative r)
        (C c * derivative p) = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [derivative_of_natDegree_zero (Nat.le_zero.1 hrd)]
      · rw [pairing_C_mul_right, pairing_comm, derivative_monic_jacobiMeasure hα hβ,
          pairing_C_mul_left,
          pairing_monic_eq_zero hν ((natDegree_derivative_le r).trans_lt (by omega)), mul_zero,
          mul_zero]
    have hqe : q = r + C c * p := by rw [hr]; ring
    have hr0 := pairing_self_nonneg (jacobiMeasure α β) r
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [hqe, derivative_add, derivative_C_mul,
      pairing_add_self_of_pairing_eq_zero hν hpr', pairing_add_self_of_pairing_eq_zero hμ hpr]
    simp only [pairing_C_mul_left, pairing_C_mul_right]
    rw [pairing_derivative_monic_jacobiMeasure hα hβ]
    push_cast
    nlinarith [ih hrd, mul_nonneg (by linarith : 0 ≤ 2 * (n : ℝ) + α + β + 2) hr0]

/-- The pairing of the Jacobi measure with `α = β = 0`, the Legendre case, is the integral of the
product over `[-1, 1]`. -/
theorem pairing_jacobiMeasure_zero_zero (p q : ℝ[X]) :
    pairing (jacobiMeasure 0 0) p q = ∫ x in (-1 : ℝ)..1, p.eval x * q.eval x := by
  rw [pairing_def, jacobiMeasure_zero_zero, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

/-- Raising both parameters of the Jacobi measure by one multiplies the integrand of the pairing by
`1 - x²`. This holds for all real parameters. -/
theorem pairing_jacobiMeasure_add_one_add_one (α β : ℝ) (p q : ℝ[X]) :
    pairing (jacobiMeasure (α + 1) (β + 1)) p q =
      pairing (jacobiMeasure α β) ((1 - X ^ 2) * p) q := by
  rw [pairing_def, pairing_def, integral_jacobiMeasure, integral_jacobiMeasure]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  simp only [rpow_add_one (by linarith [hx.2] : 1 - x ≠ 0),
    rpow_add_one (by linarith [hx.1] : 1 + x ≠ 0), smul_eq_mul, eval_mul, eval_sub, eval_one,
    eval_pow, eval_X]
  ring

/-- The square norm of `(1 - X²) q` for the Jacobi measure with parameters `α, β > -3` is that of
`q` for the parameters `α + 2` and `β + 2`. The left side is a lower integral because the Jacobi
measure is infinite for `α ≤ -1`. For `q = 1` and `α ≤ -3` the left side is infinite. -/
theorem lintegral_enorm_sq_one_sub_X_sq_mul_jacobiMeasure (hα : -3 < α) (hβ : -3 < β) (q : ℝ[X]) :
    ∫⁻ x, ‖((1 - X ^ 2) * q).eval x‖ₑ ^ 2 ∂jacobiMeasure α β =
      ENNReal.ofReal (pairing (jacobiMeasure (α + 2) (β + 2)) q q) := by
  rw [← lintegral_enorm_eval_sq (isOrthogonalityMeasure_jacobiMeasure (by linarith)
    (by linarith)).integrable_pow, lintegral_jacobiMeasure, lintegral_jacobiMeasure]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 + x := by linarith [hx.1]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, rpow_add h1, rpow_add h2, rpow_two, rpow_two]
  congr 1
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  ring

/-- **The inverse inequality for polynomials that vanish at `±1`.** For `p = (1 - X²) q` of degree
at most `n + 1`, `∫ p'² ≤ n (n + 1) ∫ p² / (1 - x²)` over `[-1, 1]`; the integral on the right is
`∫ q² (1 - x²)`. -/
theorem pairing_derivative_one_sub_X_sq_mul_le {q : ℝ[X]} {n : ℕ}
    (hq : ((1 - X ^ 2) * q).natDegree ≤ n + 1) :
    pairing (jacobiMeasure 0 0) (derivative ((1 - X ^ 2) * q)) (derivative ((1 - X ^ 2) * q)) ≤
      n * (n + 1) * pairing (jacobiMeasure 1 1) q q := by
  set p := (1 - X ^ 2) * q with hp
  have hint := (isOrthogonalityMeasure_jacobiMeasure (α := 1) (β := 1) (by norm_num)
    (by norm_num)).integrable_pow
  -- Integrate by parts: `∫ p'² = -∫ p p''`, and `p` contains the weight `1 - x²`.
  have hparts : pairing (jacobiMeasure 0 0) (derivative p) (derivative p) =
      -pairing (jacobiMeasure 1 1) q (derivative (derivative p)) := by
    have hshift := pairing_jacobiMeasure_add_one_add_one 0 0 q (derivative (derivative p))
    rw [zero_add] at hshift
    rw [hshift, ← hp, pairing_jacobiMeasure_zero_zero,
      pairing_jacobiMeasure_zero_zero, intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ Polynomial.hasDerivAt p x) (fun x _ ↦ Polynomial.hasDerivAt (derivative p) x)
        ((Polynomial.continuous (derivative p)).intervalIntegrable _ _)
        ((Polynomial.continuous (derivative (derivative p))).intervalIntegrable _ _)]
    simp [hp]
  -- The weighted norm of `p''` is again bounded by that of `p'`.
  have hinv := pairing_derivative_self_jacobiMeasure_le (α := 0) (β := 0) (by norm_num)
    (by norm_num) (q := derivative p) (n := n) ((natDegree_derivative_le p).trans (by omega))
  rw [zero_add, add_zero, add_zero] at hinv
  have hcs : pairing (jacobiMeasure 1 1) q (derivative (derivative p)) ^ 2 ≤
      pairing (jacobiMeasure 1 1) q q *
        pairing (jacobiMeasure 1 1) (derivative (derivative p)) (derivative (derivative p)) := by
    simpa only [pairing_def, sq] using sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_eval hint ENNReal.ofNat_ne_top q) (memLp_eval hint ENNReal.ofNat_ne_top _)
  have hq0 := pairing_self_nonneg (jacobiMeasure 1 1) q
  have hp0 := pairing_self_nonneg (jacobiMeasure 0 0) (derivative p)
  rw [← neg_sq, ← hparts] at hcs
  rcases hp0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left hinv hq0]

end TauCeti.OrthogonalPolynomials
