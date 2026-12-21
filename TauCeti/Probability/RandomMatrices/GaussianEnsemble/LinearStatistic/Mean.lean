/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.TemperateGrowth
import TauCeti.Probability.Distributions.Semicircle.Chebyshev
import TauCeti.Probability.Distributions.Semicircle.Moments
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Basic
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.WignerCoupling
import TauCeti.Probability.RandomMatrix.SpectralMoment.Expected

/-!
# The mean of a polynomial linear statistic of a Gaussian ensemble

For every real polynomial `p`, the normalized mean `E[N⁻¹ tr p(H)]` of a polynomial linear statistic
of the Gaussian ensemble of dimension `N` tends to `∫ p dσ`, where `σ` is the standard semicircle
law (`TauCeti.Probability.tendsto_inv_mul_integral_re_trace_aeval_gaussianEnsemble`). For monomials
this is the convergence of the mean spectral moments of Wigner matrices, applied to the Wigner
matrix whose corners are the Gaussian ensembles.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Lemma 2.1.6.
-/

public section

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability

private theorem tendsto_inv_mul_integral_re_trace_pow_gaussianEnsemble (β k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∫ g, (gaussianEnsemble β (n + 1) g ^ k).trace.re
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) atTop (𝓝 (∫ x, x ^ k ∂semicircleReal 0 1)) := by
  have hU (ij : StrictUpper) := identDistrib_gaussianWignerUpper β ij
  have hD (i : ℕ) := identDistrib_gaussianWignerDiag β i
  have hUp := memLp_gaussianWignerUpperEntry β (p := (2 * k : ℕ)) (ENNReal.natCast_ne_top _)
  have hDp := memLp_gaussianWignerDiagEntry β (p := (2 * k : ℕ)) (ENNReal.natCast_ne_top _)
  set BU := ∫ p, ‖gaussianWignerUpperEntry β p‖ ^ (2 * k)
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
  set BD := ∫ x, ‖gaussianWignerDiagEntry β x‖ ^ (2 * k) ∂gaussianReal 0 1
  have h := tendsto_integral_integral_pow_spectralMeasure_wignerMatrix_of_memLp_two_mul' (k := k)
    (Ω := fun _ ↦ ℕ × ℕ → ℝ) (P := fun _ ↦ Measure.infinitePi fun _ ↦ gaussianReal 0 1)
    (ξ := fun _ ↦ gaussianWignerUpper β) (η := fun _ ↦ gaussianWignerDiag β) (B := max BU BD)
    (s := 1)
    (fun n ↦ by
      convert (iIndepFun_gaussianWigner β).precomp
        (g := Sum.map (Subtype.val : {ij : StrictUpper // ij.val.2 < n + 1} → StrictUpper)
          (Subtype.val : {i : ℕ // i < n + 1} → ℕ))
        (Subtype.val_injective.sumMap Subtype.val_injective) using 2 with r
      rcases r with _ | _ <;> rfl)
    (fun _ ij _ ↦ (hU ij).integral_eq.trans (integral_gaussianWignerUpperEntry β))
    (fun _ ij _ ↦ (hU ij).memLp_iff.2 hUp) (fun _ i _ ↦ (hD i).memLp_iff.2 hDp)
    (fun _ ij _ ↦ (((hU ij).norm.pow (n := 2 * k)).integral_eq).trans_le (le_max_left _ _))
    (fun _ i _ ↦ (((hD i).norm.pow (n := 2 * k)).integral_eq).trans_le (le_max_right _ _))
    (fun _ _ _ ij _ ↦ (((hU ij).norm.pow (n := 2)).integral_eq).trans
      (by simpa using integral_norm_gaussianWignerUpperEntry_sq β))
  refine h.congr fun n ↦ ?_
  have hmp : MeasurePreserving
      (fun (ω : ℕ × ℕ → ℝ) (q : Fin (n + 1) × Fin (n + 1)) ↦ ω (q.1.val, q.2.val))
      (Measure.infinitePi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    rw [← Measure.infinitePi_eq_pi]
    exact measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
      (Fin.val_injective.prodMap Fin.val_injective)
  rw [← hmp.hasLaw.integral_comp (f := fun g ↦ (gaussianEnsemble β (n + 1) g ^ k).trace.re)
    (by simpa using (hasTemperateGrowth_re_trace_aeval_gaussianEnsemble
      (X ^ k)).1.continuous.aestronglyMeasurable), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hA := wignerMatrix_isHermitian (gaussianWignerUpper β) (gaussianWignerDiag β) ω (n + 1)
  simp only [Function.comp_def, gaussianEnsemble_corner_eq_wignerMatrix]
  rw [integral_spectralMeasure, hA.trace_pow_eq_sum_eigenvalues_pow, Fintype.card_fin, smul_eq_mul]
  norm_cast

/-- **The mean of a polynomial linear statistic.** For a real polynomial `p`, the mean of
`N⁻¹ tr p(H)` over the Gaussian ensemble `H` of dimension `N = n + 1` tends to the mean of `p` under
the standard semicircle law. For `β ≠ 1` the matrix is the GUE matrix, so this holds for every
`β`. -/
theorem tendsto_inv_mul_integral_re_trace_aeval_gaussianEnsemble (β : ℕ) (p : ℝ[X]) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∫ g, (aeval (gaussianEnsemble β (n + 1) g) p).trace.re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) atTop (𝓝 (∫ x, p.eval x ∂semicircleReal 0 1)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hint (p : ℝ[X]) (n : ℕ) :=
      (hasTemperateGrowth_re_trace_aeval_gaussianEnsemble (β := β) (n := n + 1) p)
        |>.integrable_of_isGaussian (Measure.pi fun _ ↦ gaussianReal 0 1)
    simp only [map_add, trace_add, Complex.add_re, eval_add]
    rw [integral_add (integrable_eval_semicircleReal 0 1 p) (integrable_eval_semicircleReal 0 1 q)]
    refine (hp.add hq).congr fun n ↦ ?_
    rw [integral_add (hint p n) (hint q n), mul_add]
  | monomial k a =>
    simp only [aeval_monomial, eval_monomial, ← Algebra.smul_def, trace_smul, Complex.smul_re,
      smul_eq_mul, integral_const_mul, mul_left_comm _ a]
    exact (tendsto_inv_mul_integral_re_trace_pow_gaussianEnsemble β k).const_mul a

end TauCeti.Probability
