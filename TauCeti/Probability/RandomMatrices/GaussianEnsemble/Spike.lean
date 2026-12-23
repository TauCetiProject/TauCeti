/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.Spike
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.IsotropicResolvent
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Principle

/-!
# Rank-one spiked GOE and GUE

Let `H_N = gaussianEnsemble β N G` be built from an array `G` of independent standard Gaussian
coordinates, the GOE for `β = 1` and the GUE otherwise, with any coupling of the arrays across `N`,
and let `u = u_N` be deterministic unit vectors. This file proves the Baik–Ben Arous–Péché phase
transition for the rank-one spiked matrices `H_N + θ u uᴴ` in the form of Benaych-Georges and
Nadakuditi: for `θ ≥ 0`, almost surely the largest eigenvalue tends to `θ + 1 / θ` if `θ > 1` and
to the edge `2` of the semicircle law if `θ ≤ 1`, and for `θ > 0` the squared overlap of the top
eigenvectors with `u` tends to `1 - 1 / θ ^ 2` if `θ > 1` and to `0` if `θ ≤ 1`.

The deterministic part is `TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec` and
its overlap companions: they hold for any Hermitian matrices whose largest eigenvalue tends to `2`
and whose isotropic resolvent `uᴴ (H - z)⁻¹ u` tends to the semicircle transform in the upper
half-plane. For the GOE and GUE both inputs hold almost surely, whatever the coupling:

* the largest eigenvalue satisfies a large deviation principle at speed `N` whose rate vanishes
  only at `2`, so it tends to `2` almost surely by the Borel–Cantelli lemma
  (`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble`, in
  `TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Principle`);
* the isotropic semicircle law holds almost surely at every non-real `z` simultaneously
  (`TauCeti.Probability.ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`,
  in `TauCeti.Probability.RandomMatrices.GaussianEnsemble.IsotropicResolvent`).

The unit vectors may be complex also for the GOE: the isotropic law does not need them to be real.

## Main results

* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec`: the
  largest eigenvalue of the spiked GOE and GUE.
* `TauCeti.Probability.ae_tendsto_norm_star_dotProduct_sq_gaussianEnsemble_of_one_lt`,
  `TauCeti.Probability.ae_tendsto_norm_star_dotProduct_sq_gaussianEnsemble_of_le_one`: the
  squared overlap of its top eigenvectors with the spike.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, Theorems 2.1 and 2.3,
  §3.1.
* J. Baik, G. Ben Arous, S. Péché, *Phase transition of the largest eigenvalue for nonnull complex
  sample covariance matrices*, Ann. Probab. 33 (2005), 1643–1697.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.6.6.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix Complex
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ}

/-- **The largest eigenvalue of a rank-one spiked GOE or GUE** (Benaych-Georges–Nadakuditi,
Theorem 2.1 and §3.1). Let each array `G n` have independent standard Gaussian coordinates, with
any coupling across `n`, let `u n` be deterministic unit vectors and `θ ≥ 0`. Then almost surely
the largest eigenvalue of `H_N + θ u uᴴ`, `H_N = gaussianEnsemble β N (G n)`, `N = n + 1`,
`u = u n`, tends to `θ + θ⁻¹` if `θ > 1` and to `2` if `θ ≤ 1`. -/
theorem ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (u : ∀ n : ℕ, Fin (n + 1) → ℂ) (hu : ∀ n, ∑ i, ‖u n i‖ ^ 2 = 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ i, ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
        (isHermitian_ofReal_smul_vecMulVec_self_star θ (u n))).eigenvalues i) atTop
      (𝓝 (if 1 < θ then θ + θ⁻¹ else 2)) := by
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec (β := β) hG u hu]
    with ω h2 hiso
  exact tendsto_iSup_eigenvalues_add_smul_vecMulVec
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) hu h2
    (fun z hz ↦ hiso z hz.ne') hθ _

/-- **The overlap of the outlier eigenvector of a supercritical spiked GOE or GUE**
(Benaych-Georges–Nadakuditi, Theorem 2.3 and §3.1). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec` with
`θ > 1`, almost surely, for every choice of unit eigenvectors `e n` of `H_N + θ u uᴴ` for its
largest eigenvalue, the squared overlap `‖uᴴ e n‖ ^ 2` tends to `1 - 1 / θ ^ 2`. -/
theorem ae_tendsto_norm_star_dotProduct_sq_gaussianEnsemble_of_one_lt
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (u : ∀ n : ℕ, Fin (n + 1) → ℂ) (hu : ∀ n, ∑ i, ‖u n i‖ ^ 2 = 1) {θ : ℝ} (hθ : 1 < θ) :
    ∀ᵐ ω ∂P, ∀ e : ∀ n : ℕ, Fin (n + 1) → ℂ,
      (∀ n, (gaussianEnsemble β (n + 1) (G n ω) + (θ : ℂ) • vecMulVec (u n) (star (u n))) *ᵥ
        e n = ((⨆ i, ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
          (isHermitian_ofReal_smul_vecMulVec_self_star θ (u n))).eigenvalues i : ℝ) : ℂ) • e n) →
      (∀ n, star (e n) ⬝ᵥ e n = 1) →
      Tendsto (fun n ↦ ‖star (u n) ⬝ᵥ e n‖ ^ 2) atTop (𝓝 (1 - 1 / θ ^ 2)) := by
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec (β := β) hG u hu]
    with ω h2 hiso e he he₁
  exact tendsto_norm_star_dotProduct_sq_of_one_lt
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) hu h2
    (fun z hz ↦ hiso z hz.ne') hθ _ he he₁

/-- **The overlap of the top eigenvector of a subcritical spiked GOE or GUE**
(Benaych-Georges–Nadakuditi, Theorem 2.3 and §3.1). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec` with
`0 < θ ≤ 1`, almost surely, for every choice of unit eigenvectors `e n` of `H_N + θ u uᴴ` for its
largest eigenvalue, the squared overlap `‖uᴴ e n‖ ^ 2` tends to `0`. -/
theorem ae_tendsto_norm_star_dotProduct_sq_gaussianEnsemble_of_le_one
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (u : ∀ n : ℕ, Fin (n + 1) → ℂ) (hu : ∀ n, ∑ i, ‖u n i‖ ^ 2 = 1) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ∀ᵐ ω ∂P, ∀ e : ∀ n : ℕ, Fin (n + 1) → ℂ,
      (∀ n, (gaussianEnsemble β (n + 1) (G n ω) + (θ : ℂ) • vecMulVec (u n) (star (u n))) *ᵥ
        e n = ((⨆ i, ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
          (isHermitian_ofReal_smul_vecMulVec_self_star θ (u n))).eigenvalues i : ℝ) : ℂ) • e n) →
      (∀ n, star (e n) ⬝ᵥ e n = 1) →
      Tendsto (fun n ↦ ‖star (u n) ⬝ᵥ e n‖ ^ 2) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec (β := β) hG u hu]
    with ω h2 hiso e he he₁
  exact tendsto_norm_star_dotProduct_sq_of_le_one
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) hu h2
    (fun z hz ↦ hiso z hz.ne') hθ hθ1 _ he he₁

end TauCeti.Probability
