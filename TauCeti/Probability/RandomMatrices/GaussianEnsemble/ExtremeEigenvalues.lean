/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Principle

/-!
# Almost sure limits of the extreme eigenvalues of the GOE and GUE

Let `H_N = gaussianEnsemble β N G` be built from arrays `G` of independent standard Gaussian
coordinates, the GOE for `β = 1` and the GUE otherwise, with any coupling of the arrays across `N`.
Almost surely the largest eigenvalue of `H_N` tends to `2` and the smallest to `-2`, the edges of
the support of the semicircle law.

For the largest eigenvalue this follows from its large deviation principle at speed `N`
(`TauCeti.Probability.hasLDP_map_iSup_eigenvalues_gaussianEnsemble`). As the rate vanishes only at
`2`, the probability that the largest eigenvalue leaves a neighbourhood of `2` is eventually at most
`exp (-c N)`, which is summable, so the Borel–Cantelli lemma applies whatever the coupling. The
smallest eigenvalue is the negative of the largest eigenvalue for the array `-G`.

## Main results

* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble`: the largest eigenvalue.
* `TauCeti.Probability.ae_tendsto_iInf_eigenvalues_gaussianEnsemble`: the smallest eigenvalue.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.1.22 and Theorem 2.6.6.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix

namespace TauCeti.Probability

/-- **The largest eigenvalue of the GOE and GUE tends to `2` almost surely.** Let each array `G n`
have independent standard Gaussian coordinates. Then almost surely the largest eigenvalue of
`gaussianEnsemble β N (G n)`, `N = n + 1`, tends to `2`. No relation between the arrays for
different `n` is assumed. -/
theorem ae_tendsto_iSup_eigenvalues_gaussianEnsemble {β : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) atTop (𝓝 2) := by
  -- For `β ≠ 1` the matrix `gaussianEnsemble β` is the GUE matrix `gaussianEnsemble 2`.
  wlog hβ : β = 1 ∨ β = 2 generalizing β
  · simpa only [gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one (not_or.1 hβ).1]
      using this (.inr rfl)
  have hβ' : (0 : ℝ) < β := by rcases hβ with rfl | rfl <;> norm_num
  -- By the large deviation principle at speed `N`, whose rate vanishes only at `2`, the probability
  -- of leaving a neighbourhood of `2` is eventually at most `exp (-c N)`, which is summable.
  refine (hasLDP_map_iSup_eigenvalues_gaussianEnsemble (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) hβ
    hG).ae_tendsto_of_hasLaw (isGoodRateFunction_gaussianLargestEigenvalueRate hβ')
    (fun x hx ↦ (gaussianLargestEigenvalueRate_eq_zero_iff hβ').1 hx) (fun c hc ↦ ?_)
    fun n ↦ ⟨measurable_iSup_eigenvalues_gaussianEnsemble.comp_aemeasurable (hG n).aemeasurable,
      rfl⟩
  push_cast
  simp only [div_inv_eq_mul]
  exact Real.summable_exp_nat_mul_of_ge (f := fun n ↦ (n : ℝ) + 1) (neg_neg_of_pos hc)
    fun n ↦ by linarith

/-- **The smallest eigenvalue of the GOE and GUE tends to `-2` almost surely.** Let each array `G n`
have independent standard Gaussian coordinates. Then almost surely the smallest eigenvalue of
`gaussianEnsemble β N (G n)`, `N = n + 1`, tends to `-2`. No relation between the arrays for
different `n` is assumed. -/
theorem ae_tendsto_iInf_eigenvalues_gaussianEnsemble {β : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      ⨅ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) atTop (𝓝 (-2)) := by
  -- It is the negative of the largest eigenvalue for the array `-G n`, which has the same law.
  have hlaw (n : ℕ) : HasLaw (-G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P :=
    (HasLaw.mk (by fun_prop) (Measure.map_neg_eq_self _)).comp (hG n)
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hlaw] with ω hω
  refine hω.neg.congr fun n ↦ ?_
  have hH := isHermitian_gaussianEnsemble β (n + 1) (G n ω)
  rw [(isHermitian_gaussianEnsemble β (n + 1) _).iSup_eigenvalues_eq_eigenvalues₀,
    hH.iInf_eigenvalues_eq_eigenvalues₀,
    Matrix.IsHermitian.eigenvalues₀_congr (gaussianEnsemble_neg (G n ω)) _ hH.neg,
    hH.eigenvalues₀_neg, neg_neg]
  congr 1

end TauCeti.Probability
