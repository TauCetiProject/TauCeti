/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Algebra.Polynomial.Star
import TauCeti.Analysis.Calculus.Deriv.ChebyshevAeval
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.Transpose
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Covariance

/-!
# Polynomial linear statistics of the Gaussian ensembles

For a real polynomial `p` the linear statistic `tr p(H) = ∑ᵢ p(λᵢ)` of the Gaussian ensemble
`H = gaussianEnsemble β n g` is a polynomial in the standard Gaussian coordinates `g`. This file
records what is needed to do Gaussian calculus with it: `p(H)` and `tr p(H)` have temperate growth
in `g`, `tr p(H)` is real, and the derivatives in the direction `v` are `tr (p'(H) V)` for `tr p(H)`
and `∑ Sᵢ(H) V Sⱼ(H)`, over `i + j = k`, for the Chebyshev polynomial `Sₖ₊₁(H)`, where
`V = gaussianEnsemble β n v`.
-/

public section

open Finset Matrix Polynomial
open Polynomial.Chebyshev (S)

namespace TauCeti.Probability

variable {β n : ℕ}

/-- The linear statistic `tr p(H)` is the sum of the values of `p` at the eigenvalues of `H`. -/
theorem trace_aeval_gaussianEnsemble (g : Fin n × Fin n → ℝ) (p : ℝ[X]) :
    (aeval (gaussianEnsemble β n g) p).trace =
      ((∑ i, p.eval ((isHermitian_gaussianEnsemble β n g).eigenvalues i) : ℝ) : ℂ) := by
  have hH := isHermitian_gaussianEnsemble β n g
  rw [← cfc_polynomial p _ hH.isSelfAdjoint, hH.trace_cfc, Complex.ofReal_sum]
  rfl

/-- The linear statistic `tr p(H)` is real. -/
theorem ofReal_re_trace_aeval_gaussianEnsemble (g : Fin n × Fin n → ℝ) (p : ℝ[X]) :
    ((aeval (gaussianEnsemble β n g) p).trace.re : ℂ) =
      (aeval (gaussianEnsemble β n g) p).trace := by
  rw [trace_aeval_gaussianEnsemble, Complex.ofReal_re]

/-- Every polynomial in the matrix of the real symmetric ensemble is symmetric. -/
theorem isSymm_aeval_gaussianEnsemble_one (g : Fin n × Fin n → ℝ) (p : ℝ[X]) :
    (aeval (gaussianEnsemble 1 n g) p).IsSymm := by
  have hH : (gaussianEnsemble 1 n g)ᵀ = gaussianEnsemble 1 n g := by
    ext i j
    rw [transpose_apply, ← (isHermitian_gaussianEnsemble 1 n g).apply i j]
    exact (Complex.conj_eq_iff_im.2 (im_gaussianEnsemble_one g j i)).symm
  rw [IsSymm, ← aeval_transpose, hH]

/-- For polynomials `p` and `q`, the sum over the directions
`E ab = gaussianEnsemble β n (Pi.single ab 1)` of `Re tr (p(H) E ab) Re tr (q(H) E ab)` is
`κ n⁻¹ Re tr (p q)(H)`, where `κ = 2` for the real symmetric ensemble `β = 1` and `κ = 1` for the
complex Hermitian one. -/
theorem sum_re_trace_aeval_mul_gaussianEnsemble_single (g : Fin n × Fin n → ℝ) (p q : ℝ[X]) :
    ∑ ab, (aeval (gaussianEnsemble β n g) p * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (aeval (gaussianEnsemble β n g) q * gaussianEnsemble β n (Pi.single ab 1)).trace.re =
      (if β = 1 then 2 else 1) *
        ((n : ℝ)⁻¹ * (aeval (gaussianEnsemble β n g) (p * q)).trace.re) := by
  have hq := ((isHermitian_gaussianEnsemble β n g).isSelfAdjoint.aeval q).isHermitian
  split_ifs with hβ
  · subst hβ
    rw [sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul_of_isHermitian_of_isSymm _ hq
      (isSymm_aeval_gaussianEnsemble_one g q), map_mul]
    ring
  · rw [sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one_of_isHermitian hβ _ hq,
      map_mul, one_mul]

/-- The trace of the product of a polynomial in `H` with a matrix `gaussianEnsemble β n v` is
real. -/
theorem ofReal_re_trace_aeval_mul_gaussianEnsemble (g v : Fin n × Fin n → ℝ) (p : ℝ[X]) :
    ((aeval (gaussianEnsemble β n g) p * gaussianEnsemble β n v).trace.re : ℂ) =
      (aeval (gaussianEnsemble β n g) p * gaussianEnsemble β n v).trace := by
  have hp := ((isHermitian_gaussianEnsemble β n g).isSelfAdjoint.aeval p).isHermitian
  refine Complex.conj_eq_iff_re.1 ?_
  rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, hp.eq,
    (isHermitian_gaussianEnsemble β n v).eq, trace_mul_comm]

section Growth

open scoped Matrix.Norms.Frobenius

private theorem hasTemperateGrowth_aeval_gaussianEnsemble (p : ℝ[X]) :
    (fun g ↦ aeval (gaussianEnsemble β n g) p).HasTemperateGrowth := by
  have hH : (gaussianEnsemble β n).HasTemperateGrowth :=
    (⟨⟨⟨gaussianEnsemble β n, gaussianEnsemble_add⟩, gaussianEnsemble_smul⟩,
      continuous_gaussianEnsemble⟩ :
        (Fin n × Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ).hasTemperateGrowth
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | monomial k a =>
    simp only [aeval_monomial]
    exact (Function.HasTemperateGrowth.const _).fun_mul (hH.fun_pow k)

/-- The trace of a square complex matrix, as a real continuous linear map. -/
private noncomputable def traceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  ⟨traceLinearMap (Fin n) ℝ ℂ, continuous_id.matrix_trace⟩

/-- For a fixed matrix `A` the statistic `tr (A p(H))` has temperate growth in the coordinates. -/
theorem hasTemperateGrowth_trace_mul_aeval_gaussianEnsemble (A : Matrix (Fin n) (Fin n) ℂ)
    (p : ℝ[X]) : (fun g ↦ (A * aeval (gaussianEnsemble β n g) p).trace).HasTemperateGrowth :=
  (traceCLM n).hasTemperateGrowth.comp
    ((Function.HasTemperateGrowth.const A).fun_mul (hasTemperateGrowth_aeval_gaussianEnsemble p))

/-- **The derivative of a Chebyshev polynomial of a Gaussian ensemble.** In the direction `v`, with
`V = gaussianEnsemble β n v`, the derivative of `tr (A Sₖ₊₁(H))` is `∑ tr (A Sᵢ(H) V Sⱼ(H))` over
`i + j = k`. -/
theorem fderiv_trace_mul_aeval_chebyshevS_succ_gaussianEnsemble (A : Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) (g v : Fin n × Fin n → ℝ) :
    fderiv ℝ (fun g ↦ (A * aeval (gaussianEnsemble β n g) (S ℝ (k + 1 : ℕ))).trace) g v =
      ∑ p ∈ antidiagonal k, (A * (aeval (gaussianEnsemble β n g) (S ℝ p.1) *
        gaussianEnsemble β n v * aeval (gaussianEnsemble β n g) (S ℝ p.2))).trace := by
  have hd := (hasTemperateGrowth_trace_mul_aeval_gaussianEnsemble (β := β) A
    (S ℝ (k + 1 : ℕ))).1.differentiable (by simp) g
  have hc := ((hasDerivAt_id' (0 : ℝ)).smul_const (gaussianEnsemble β n v)).const_add
    (gaussianEnsemble β n g)
  have h := (traceCLM n).hasFDerivAt.comp_hasDerivAt 0 ((hc.aeval_chebyshevS_succ k).const_mul A)
  simp only [zero_smul, add_zero, one_smul] at h
  rw [← hd.lineDeriv_eq_fderiv, lineDeriv, ← trace_sum, ← Finset.mul_sum]
  simp only [gaussianEnsemble_add, gaussianEnsemble_smul]
  exact h.deriv

/-- The linear statistic `tr p(H)` has temperate growth in the coordinates. -/
theorem hasTemperateGrowth_trace_aeval_gaussianEnsemble (p : ℝ[X]) :
    (fun g ↦ (aeval (gaussianEnsemble β n g) p).trace).HasTemperateGrowth := by
  simpa only [one_mul] using hasTemperateGrowth_trace_mul_aeval_gaussianEnsemble (β := β) 1 p

/-- **The derivative of a linear statistic of a Gaussian ensemble.** In the direction `v`, with
`V = gaussianEnsemble β n v`, the derivative of `tr p(H)` is `tr (p'(H) V)`. -/
theorem fderiv_trace_aeval_gaussianEnsemble (p : ℝ[X]) (g v : Fin n × Fin n → ℝ) :
    fderiv ℝ (fun g ↦ (aeval (gaussianEnsemble β n g) p).trace) g v =
      (aeval (gaussianEnsemble β n g) (derivative p) * gaussianEnsemble β n v).trace := by
  have hd := (hasTemperateGrowth_trace_aeval_gaussianEnsemble (β := β) (n := n) p).1.differentiable
    (by simp) g
  have hc := ((hasDerivAt_id' (0 : ℝ)).smul_const (gaussianEnsemble β n v)).const_add
    (gaussianEnsemble β n g)
  have h := hc.map_aeval_of_map_mul_comm (traceCLM n) (fun a b ↦ trace_mul_comm a b) p
  simp only [zero_smul, add_zero, one_smul] at h
  rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
  simp only [gaussianEnsemble_add, gaussianEnsemble_smul]
  exact h.deriv

end Growth

/-- The real linear statistic `Re tr p(H) = tr p(H)` has temperate growth in the coordinates. -/
theorem hasTemperateGrowth_re_trace_aeval_gaussianEnsemble (p : ℝ[X]) :
    (fun g ↦ (aeval (gaussianEnsemble β n g) p).trace.re).HasTemperateGrowth :=
  Complex.reCLM.hasTemperateGrowth.comp (hasTemperateGrowth_trace_aeval_gaussianEnsemble p)

/-- The derivative of the real linear statistic `Re tr p(H)` in the direction `v` is
`Re tr (p'(H) V)`, with `V = gaussianEnsemble β n v`. -/
theorem fderiv_re_trace_aeval_gaussianEnsemble (p : ℝ[X]) (g v : Fin n × Fin n → ℝ) :
    fderiv ℝ (fun g ↦ (aeval (gaussianEnsemble β n g) p).trace.re) g v =
      (aeval (gaussianEnsemble β n g) (derivative p) * gaussianEnsemble β n v).trace.re := by
  have hd := (hasTemperateGrowth_trace_aeval_gaussianEnsemble (β := β) (n := n) p).1.differentiable
    (by simp) g
  rw [← fderiv_trace_aeval_gaussianEnsemble]
  exact congr($((Complex.reCLM.hasFDerivAt.comp g hd.hasFDerivAt).fderiv) v)

end TauCeti.Probability
