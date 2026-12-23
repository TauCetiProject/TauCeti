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
import TauCeti.Analysis.Calculus.Deriv.Aeval
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian
import TauCeti.LinearAlgebra.Matrix.Transpose
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Covariance
import TauCeti.Topology.Instances.Matrix.Trace

/-!
# Polynomial linear statistics of the Gaussian ensembles

For a real polynomial `p` the linear statistic `tr p(H) = ∑ᵢ p(λᵢ)` of the Gaussian ensemble
`H = gaussianEnsemble β n g` is real and is a polynomial in the standard Gaussian coordinates `g`.
This file records what is needed to do Gaussian calculus with it.

## Main results

Here `A` is a fixed matrix, `V = gaussianEnsemble β n v` is the matrix of a direction `v`, and `Sₖ`
are the rescaled Chebyshev polynomials of the second kind, `Sₖ(2 cos θ) sin θ = sin (k + 1)θ`.

* `TauCeti.Probability.hasTemperateGrowth_trace_mul_aeval_gaussianEnsemble` and
  `TauCeti.Probability.hasTemperateGrowth_trace_aeval_gaussianEnsemble`: `tr (A p(H))` and
  `tr p(H)` have temperate growth in `g`.
* `TauCeti.Probability.fderiv_trace_aeval_gaussianEnsemble_apply`: the derivative of `tr p(H)` in
  the direction `v` is `tr (p'(H) V)`.
* `TauCeti.Probability.fderiv_trace_mul_aeval_chebyshevS_succ_gaussianEnsemble_apply`: the
  derivative of `tr (A Sₖ₊₁(H))` in the direction `v` is `∑ tr (A Sᵢ(H) V Sⱼ(H))` over `i + j = k`.
* `TauCeti.Probability.sum_re_trace_aeval_mul_gaussianEnsemble_single`: the sum over the coordinate
  directions `v` of `Re tr (p(H) V) Re tr (q(H) V)` is `κ n⁻¹ Re tr (p q)(H)`, with `κ = 2` for the
  real symmetric ensemble `β = 1` and `κ = 1` for the complex Hermitian one. With `p'` and `q'` in
  place of `p` and `q` it is the inner product of the gradients of `tr p(H)` and `tr q(H)`.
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
  simp only [← cfc_polynomial p _ hH.isSelfAdjoint, hH.trace_cfc, Complex.ofReal_sum,
    RCLike.ofReal_eq_complex_ofReal]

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
  rw [starRingEnd_apply, (isHermitian_gaussianEnsemble β n v).star_trace_mul, hp.eq]

section Growth

open scoped Matrix.Norms.Frobenius

-- The topology of the Frobenius norm is the entrywise topology of `Matrix.traceCLM` by definition,
-- but not syntactically. So `Matrix.traceCLM_apply` is applied below as a term, not by rewriting.

/-- For a fixed matrix `A` the statistic `tr (A p(H))` has temperate growth in the coordinates. -/
theorem hasTemperateGrowth_trace_mul_aeval_gaussianEnsemble (A : Matrix (Fin n) (Fin n) ℂ)
    (p : ℝ[X]) : (fun g ↦ (A * aeval (gaussianEnsemble β n g) p).trace).HasTemperateGrowth := by
  have h : (fun g ↦ (A * aeval (gaussianEnsemble β n g) p).trace) =
      traceCLM (Fin n) ℝ ℂ ∘ fun g ↦ A * aeval (gaussianEnsemble β n g) p :=
    funext fun _ ↦ (traceCLM_apply ℝ _).symm
  rw [h]
  exact (traceCLM (Fin n) ℝ ℂ).hasTemperateGrowth.comp
    ((Function.HasTemperateGrowth.const A).fun_mul (hasTemperateGrowth_gaussianEnsemble.aeval p))

private theorem hasDerivAt_gaussianEnsemble_add_smul (g v : Fin n × Fin n → ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussianEnsemble β n g + s • gaussianEnsemble β n v)
      (gaussianEnsemble β n v) 0 :=
  (((hasDerivAt_id' (0 : ℝ)).smul_const (gaussianEnsemble β n v)).const_add
    (gaussianEnsemble β n g)).congr_deriv (one_smul ℝ _)

/-- The derivative in the direction `v` of a function of the matrix `H` is its derivative along the
line `s ↦ H + s V`, with `V = gaussianEnsemble β n v`. -/
private theorem fderiv_comp_gaussianEnsemble_apply_of_hasDerivAt {F : Matrix (Fin n) (Fin n) ℂ → ℂ}
    {g v : Fin n × Fin n → ℝ} {F' : ℂ}
    (hF : (fun g ↦ F (gaussianEnsemble β n g)).HasTemperateGrowth)
    (h : HasDerivAt (fun s : ℝ ↦ F (gaussianEnsemble β n g + s • gaussianEnsemble β n v)) F' 0) :
    fderiv ℝ (fun g ↦ F (gaussianEnsemble β n g)) g v = F' := by
  rw [← (hF.1.differentiable (by simp) g).lineDeriv_eq_fderiv, lineDeriv]
  simpa only [gaussianEnsemble_add, gaussianEnsemble_smul] using h.deriv

/-- **The derivative of a Chebyshev polynomial of a Gaussian ensemble.** In the direction `v`, with
`V = gaussianEnsemble β n v`, the derivative of `tr (A Sₖ₊₁(H))` is `∑ tr (A Sᵢ(H) V Sⱼ(H))` over
`i + j = k`. -/
theorem fderiv_trace_mul_aeval_chebyshevS_succ_gaussianEnsemble_apply (A : Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) (g v : Fin n × Fin n → ℝ) :
    fderiv ℝ (fun g ↦ (A * aeval (gaussianEnsemble β n g) (S ℝ (k + 1 : ℕ))).trace) g v =
      ∑ p ∈ antidiagonal k, (A * (aeval (gaussianEnsemble β n g) (S ℝ p.1) *
        gaussianEnsemble β n v * aeval (gaussianEnsemble β n g) (S ℝ p.2))).trace := by
  have h := (((traceCLM (Fin n) ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0
    (((hasDerivAt_gaussianEnsemble_add_smul (β := β) g v).aeval_chebyshevS_succ k).const_mul
      A)).congr_deriv (traceCLM_apply ℝ _)).congr_of_eventuallyEq
        (.of_forall fun _ ↦ (traceCLM_apply ℝ _).symm)
  simp only [zero_smul, add_zero] at h
  rw [← trace_sum, ← Finset.mul_sum]
  exact fderiv_comp_gaussianEnsemble_apply_of_hasDerivAt
    (F := fun M ↦ (A * aeval M (S ℝ (k + 1 : ℕ))).trace)
    (hasTemperateGrowth_trace_mul_aeval_gaussianEnsemble A _) h

/-- The linear statistic `tr p(H)` has temperate growth in the coordinates. -/
theorem hasTemperateGrowth_trace_aeval_gaussianEnsemble (p : ℝ[X]) :
    (fun g ↦ (aeval (gaussianEnsemble β n g) p).trace).HasTemperateGrowth := by
  simpa only [one_mul] using hasTemperateGrowth_trace_mul_aeval_gaussianEnsemble (β := β) 1 p

/-- **The derivative of a linear statistic of a Gaussian ensemble.** In the direction `v`, with
`V = gaussianEnsemble β n v`, the derivative of `tr p(H)` is `tr (p'(H) V)`. -/
theorem fderiv_trace_aeval_gaussianEnsemble_apply (p : ℝ[X]) (g v : Fin n × Fin n → ℝ) :
    fderiv ℝ (fun g ↦ (aeval (gaussianEnsemble β n g) p).trace) g v =
      (aeval (gaussianEnsemble β n g) (derivative p) * gaussianEnsemble β n v).trace := by
  have hτ (a b : Matrix (Fin n) (Fin n) ℂ) :
      traceCLM (Fin n) ℝ ℂ (a * b) = traceCLM (Fin n) ℝ ℂ (b * a) := by
    simpa only [traceCLM_apply] using trace_mul_comm a b
  have h := (((hasDerivAt_gaussianEnsemble_add_smul (β := β) g v).map_aeval_of_map_mul_comm
    (traceCLM (Fin n) ℝ ℂ) hτ p).congr_deriv (traceCLM_apply ℝ _)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ (traceCLM_apply ℝ _).symm)
  simp only [zero_smul, add_zero] at h
  exact fderiv_comp_gaussianEnsemble_apply_of_hasDerivAt (F := fun M ↦ (aeval M p).trace)
    (hasTemperateGrowth_trace_aeval_gaussianEnsemble p) h

end Growth

/-- The real linear statistic `Re tr p(H) = tr p(H)` has temperate growth in the coordinates. -/
theorem hasTemperateGrowth_re_trace_aeval_gaussianEnsemble (p : ℝ[X]) :
    (fun g ↦ (aeval (gaussianEnsemble β n g) p).trace.re).HasTemperateGrowth :=
  Complex.reCLM.hasTemperateGrowth.comp (hasTemperateGrowth_trace_aeval_gaussianEnsemble p)

/-- The derivative of the real linear statistic `Re tr p(H)` in the direction `v` is
`Re tr (p'(H) V)`, with `V = gaussianEnsemble β n v`. -/
theorem fderiv_re_trace_aeval_gaussianEnsemble_apply (p : ℝ[X]) (g v : Fin n × Fin n → ℝ) :
    fderiv ℝ (fun g ↦ (aeval (gaussianEnsemble β n g) p).trace.re) g v =
      (aeval (gaussianEnsemble β n g) (derivative p) * gaussianEnsemble β n v).trace.re := by
  have hd := (hasTemperateGrowth_trace_aeval_gaussianEnsemble (β := β) (n := n) p).1.differentiable
    (by simp) g
  rw [← fderiv_trace_aeval_gaussianEnsemble_apply]
  exact congr($((Complex.reCLM.hasFDerivAt.comp g hd.hasFDerivAt).fderiv) v)

end TauCeti.Probability
