/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.UpperBound
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.OperatorNorm
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.EdgeLimit

/-!
# The large deviation principle for the largest eigenvalue of the Gaussian ensembles

For `β > 0`, the largest of the `N = n + 1` particles of the Gaussian beta gas, with weight
`exp (-(β N / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ|^β`, satisfies the large deviation principle at speed `N`
with the good rate function `J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` for `x ≥ 2` and `+∞` for `x < 2`
(Anderson–Guionnet–Zeitouni, Theorem 2.6.6), provided the largest particle tends to the edge `2` in
probability and is exponentially tight at speed `N`. The weak principle is assembled from the local
lower bound `TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds` and
the local upper bound `TauCeti.Probability.iInf_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le`,
with the limit of the ratio of partition functions
`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`; exponential tightness
upgrades it to the full principle (`TauCeti.Probability.HasWeakLDP.hasLDP`).

For `β = 1` (GOE) and `β = 2` (GUE) the gas is the law of the eigenvalues of
`TauCeti.Probability.gaussianEnsemble β N` built from independent standard Gaussian coordinates.
Both inputs are then theorems: the largest eigenvalue tends to `2` in probability
(`TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt`), and it is exponentially
tight at speed `N` by the sub-Gaussian bound on the operator norm
(`TauCeti.Probability.isExponentiallyTight_map_iSup_eigenvalues_gaussianEnsemble`). This gives the
largest-eigenvalue large deviation principle of the GOE and GUE. It is not derived from the
empirical-measure principle at speed `N²` by contraction.

## Main results

* `TauCeti.Probability.hasLDP_map_iSup_betaGasMeasure_sq_div_two`: the principle for the largest
  particle of the Gaussian beta gas, for every `β > 0`, given the edge limit and exponential
  tightness.
* `TauCeti.Probability.hasLDP_map_iSup_eigenvalues_gaussianEnsemble`: the principle for the
  largest eigenvalue of the GOE and GUE.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.2, Theorem 2.6.6.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- **The large deviation principle for the largest particle of the Gaussian beta gas**
(Anderson, Guionnet and Zeitouni, Theorem 2.6.6). Let `β > 0`, and assume that the largest
particle of the `n`-particle Gaussian beta gas exceeds any `M > 2` with probability tending to `0`,
and that the laws of the largest of `N = n + 1` particles are exponentially tight at speed `N`.
Then these laws satisfy the large deviation principle at inverse speed `N⁻¹` with the good rate
function `J_β = TauCeti.Probability.gaussianLargestEigenvalueRate β`. -/
theorem hasLDP_map_iSup_betaGasMeasure_sq_div_two {β : ℝ} (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    (ht : IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map fun y ↦ ⨆ i, y i)) :
    HasLDP atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map fun y ↦ ⨆ i, y i)
      (gaussianLargestEigenvalueRate β) := by
  have hε : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  refine (hasWeakLDP_of_forall_nhds
    (iInf_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le hβ hedge ht)
    (fun x U hU ↦ le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds hβ
      (tendsto_log_betaGasPartitionFunction_sq_div_two_div hβ hedge) hedge hU)
    (lowerSemicontinuous_gaussianLargestEigenvalueRate β) hε
    (.of_forall fun n ↦ by positivity)).hasLDP ht hε

/-- **The large deviation principle for the largest eigenvalue of the GOE and GUE** (Anderson,
Guionnet and Zeitouni, Theorem 2.6.6). Let `G n` be arrays with independent standard Gaussian
coordinates, and let `λ_max` be the largest eigenvalue of `gaussianEnsemble β N (G n)`,
`N = n + 1`, which is the Gaussian orthogonal ensemble for `β = 1` and the Gaussian unitary
ensemble for `β = 2`. The laws of `λ_max` satisfy the large deviation principle at inverse speed
`N⁻¹` with the good rate function `J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` for `x ≥ 2` and `+∞` for
`x < 2` (`TauCeti.Probability.gaussianLargestEigenvalueRate β`). -/
theorem hasLDP_map_iSup_eigenvalues_gaussianEnsemble {β : ℕ} (hβ : β = 1 ∨ β = 2) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    HasLDP atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ P.map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i)
      (gaussianLargestEigenvalueRate β) := by
  have hlaw (n : ℕ) := (hasLaw_iSup_eigenvalues_gaussianEnsemble hβ (hG n)).map_eq
  have ht := isExponentiallyTight_map_iSup_eigenvalues_gaussianEnsemble (β := β) (K := 1)
    (fun n ↦ (hasLaw_pi_iff.1 (hG n)).1) fun n p ↦ by
      simpa using ((hasLaw_pi_iff.1 (hG n)).2 p).hasSubgaussianMGF
  simp only [hlaw] at ht ⊢
  exact hasLDP_map_iSup_betaGasMeasure_sq_div_two (by rcases hβ with rfl | rfl <;> norm_num)
    (fun M hM ↦ tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt hβ hM) ht

end TauCeti.Probability
