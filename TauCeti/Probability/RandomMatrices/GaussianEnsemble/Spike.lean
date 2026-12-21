/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.Spike
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.IsotropicResolvent
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Principle
import TauCeti.Probability.LargeDeviations.RateFunction
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Rate

/-!
# Rank-one spiked GOE and GUE

Let `H_N = gaussianEnsemble β N G` be built from an array `G` of independent standard Gaussian
coordinates, the GOE for `β = 1` and the GUE otherwise, with any coupling of the arrays across `N`,
and let `u = u_N` be deterministic unit vectors. This file proves the Baik–Ben Arous–Péché phase
transition for the rank-one spiked matrices `H_N + θ u uᴴ`, `θ > 0`, in the form of
Benaych-Georges and Nadakuditi: almost surely the largest eigenvalue tends to `θ + 1 / θ` if
`θ > 1` and to the edge `2` of the semicircle law if `θ ≤ 1`, and the squared overlap of the top
eigenvectors with `u` tends to `1 - 1 / θ ^ 2` if `θ > 1` and to `0` if `θ ≤ 1`.

The deterministic part is `TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec` and
its overlap companions: they hold for any Hermitian matrices whose largest eigenvalue tends to `2`
and whose isotropic resolvent `uᴴ (H - z)⁻¹ u` tends to the semicircle transform in the upper
half-plane. For the GOE and GUE both inputs hold almost surely, whatever the coupling:

* the largest eigenvalue satisfies a large deviation principle at speed `N` whose rate vanishes
  only at `2`, so it tends to `2` almost surely by the Borel–Cantelli lemma
  (`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble`);
* the isotropic semicircle law holds almost surely at each non-real `z`, hence at every point of a
  countable dense set at once, and the isotropic resolvent is uniformly Lipschitz away from the
  real axis, so it holds at every non-real `z` simultaneously
  (`TauCeti.Probability.ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`).

The unit vectors may be complex also for the GOE: the isotropic law does not need them to be real.

## Main results

* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble`: the largest eigenvalue of
  the GOE and GUE tends to `2` almost surely, for any coupling.
* `TauCeti.Probability.ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`:
  almost surely, the isotropic semicircle law holds at every non-real `z` at once.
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

/-- **The largest eigenvalue of the GOE and GUE tends to `2` almost surely.** Let each array `G n`
have independent standard Gaussian coordinates. Then almost surely the largest eigenvalue of
`gaussianEnsemble β N (G n)`, `N = n + 1`, tends to `2`. No relation between the arrays for
different `n` is assumed: by the large deviation principle at speed `N`, whose rate vanishes only
at `2`, the probability of leaving a neighbourhood of `2` is eventually at most `exp (-c N)`, which
is summable. -/
theorem ae_tendsto_iSup_eigenvalues_gaussianEnsemble
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) atTop (𝓝 2) := by
  -- For `β ≠ 1` the matrix `gaussianEnsemble β` is the GUE matrix `gaussianEnsemble 2`.
  wlog hβ : β = 1 ∨ β = 2 generalizing β
  · simpa only [gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one (not_or.1 hβ).1]
      using this (.inr rfl)
  have hβ' : (0 : ℝ) < β := by rcases hβ with rfl | rfl <;> norm_num
  refine (hasLDP_map_iSup_eigenvalues_gaussianEnsemble (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) hβ
    hG).ae_tendsto_of_hasLaw (isGoodRateFunction_gaussianLargestEigenvalueRate hβ')
    (fun x hx ↦ (gaussianLargestEigenvalueRate_eq_zero_iff hβ').1 hx) (fun c hc ↦ ?_)
    fun n ↦ ⟨measurable_iSup_eigenvalues_gaussianEnsemble.comp_aemeasurable (hG n).aemeasurable,
      rfl⟩
  -- At inverse speed `N⁻¹` the bounds `exp (-c N)` are dominated by a geometric series.
  refine (summable_geometric_of_lt_one (Real.exp_nonneg (-c))
    (Real.exp_lt_one_iff.2 (neg_neg_of_pos hc))).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _)
    fun n ↦ ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  rw [div_inv_eq_mul]
  nlinarith

/-- **The isotropic semicircle law at every non-real point at once.** Let each array `G n` have
independent standard Gaussian coordinates, with any coupling across `n`, and let `u n` be
deterministic unit vectors. Then almost surely, for every non-real `z`, the quadratic form
`uᴴ (H_N - z)⁻¹ u` of the resolvent of `H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, tends to
the resolvent transform of the semicircle law at `z`. -/
theorem ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (u : ∀ n : ℕ, Fin (n + 1) → ℂ) (hu : ∀ n, ∑ i, ‖u n i‖ ^ 2 = 1) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦
        star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ *ᵥ u n) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ) z)) := by
  -- The law holds simultaneously at the countably many points `q + r i`, `q r : ℚ`, `r ≠ 0`.
  have hD : ∀ᵐ ω ∂P, ∀ q r : ℚ, (r : ℝ) ≠ 0 → Tendsto (fun n ↦
      star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - ((q : ℂ) + (r : ℂ) * I) • 1)⁻¹ *ᵥ
        u n) atTop (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ)
          ((q : ℂ) + (r : ℂ) * I))) := by
    refine ae_all_iff.2 fun q ↦ ae_all_iff.2 fun r ↦ ?_
    by_cases hr : (r : ℝ) = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hr h
    filter_upwards [ae_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec
      (β := β) hG u hu (z := (q : ℂ) + (r : ℂ) * I) (by simpa using hr)] with ω hω _
    exact hω
  filter_upwards [hD] with ω hω z hz
  set y := |z.im|
  have hy : 0 < y := abs_pos.2 hz
  -- Rational points `z l = q l + r l i` with `|q l - Re z| < 1 / (l + 1)` and
  -- `|r l - Im z| < |Im z| / (2 (l + 1))`.
  have hq (l : ℕ) : ∃ q : ℚ, |(q : ℝ) - z.re| < 1 / ((l : ℝ) + 1) := by
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show z.re < z.re + 1 / ((l : ℝ) + 1) by
      simp only [lt_add_iff_pos_right]; positivity)
    exact ⟨q, by rw [abs_lt]; constructor <;> linarith⟩
  have hr (l : ℕ) : ∃ r : ℚ, |(r : ℝ) - z.im| < y / (2 * ((l : ℝ) + 1)) := by
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show z.im < z.im + y / (2 * ((l : ℝ) + 1)) by
      simp only [lt_add_iff_pos_right]; positivity)
    exact ⟨r, by rw [abs_lt]; constructor <;> linarith⟩
  choose q hq using hq
  choose r hr using hr
  have hrl (l : ℕ) : y / 2 ≤ |(r l : ℝ)| := by
    have h1 : y / (2 * ((l : ℝ) + 1)) ≤ y / 2 :=
      div_le_div_of_nonneg_left hy.le (by positivity) (by nlinarith [l.cast_nonneg (α := ℝ)])
    have := abs_sub_abs_le_abs_sub z.im (r l : ℝ)
    rw [abs_sub_comm] at this
    linarith [hr l]
  set zl : ℕ → ℂ := fun l ↦ (q l : ℂ) + (r l : ℂ) * I
  have hdist (l : ℕ) : ‖z - zl l‖ ≤ (1 + y) / ((l : ℝ) + 1) := by
    have h1 : ‖z - zl l‖ ≤ |z.re - q l| + |z.im - r l| := by
      simpa [zl] using norm_le_abs_re_add_abs_im (z - zl l)
    rw [abs_sub_comm z.re, abs_sub_comm z.im] at h1
    have h2 : y / (2 * ((l : ℝ) + 1)) ≤ y / ((l : ℝ) + 1) :=
      div_le_div_of_nonneg_left hy.le (by positivity) (by nlinarith [l.cast_nonneg (α := ℝ)])
    rw [add_div]
    linarith [hq l, hr l]
  have hzl : Tendsto zl atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun l : ℕ ↦ (1 + y) / ((l : ℝ) + 1)) (fun _ ↦ norm_nonneg _)
      (fun l ↦ (norm_sub_rev _ _).le.trans (hdist l)) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + y))
  have hcont : ContinuousAt (resolventTransform (semicircleReal 0 1 : Measure ℝ) : ℂ → ℂ) z := by
    refine (hasDerivAt_resolventTransform z ?_).continuousAt
    rintro ⟨t, -, rfl⟩
    exact hz (by simp)
  -- Moore–Osgood: the quadratic forms at `z l` approximate the one at `z` uniformly in `n`.
  have he : Tendsto (fun l : ℕ ↦ (1 + y) / ((l : ℝ) + 1) / (y / 2) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + y)).div_const ((y / 2) ^ 2)
  refine TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto
    (F := fun l n ↦ star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - zl l • 1)⁻¹ *ᵥ u n) ?_
    (Eventually.of_forall fun l ↦ hω (q l) (r l) fun h ↦ (hrl l).not_gt (by simp [h, hy]))
    (hcont.tendsto.comp hzl)
  refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε ↦ ?_
  filter_upwards [(he.eventually (gt_mem_nhds hε)).prod_inl atTop] with ln hl
  obtain ⟨l, n⟩ := ln
  refine lt_of_le_of_lt ?_ hl
  have hH := isHermitian_gaussianEnsemble β (n + 1) (G n ω)
  rw [dist_eq_norm]
  refine (hH.norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le_parameter (half_pos hy)
    (fun j ↦ ?_) (fun j ↦ ?_) (u n)).trans ?_
  · refine (half_le_self hy.le).trans ?_
    simpa [y] using abs_im_le_norm ((hH.eigenvalues j : ℂ) - z)
  · refine (hrl l).trans ?_
    simpa [zl] using abs_im_le_norm ((hH.eigenvalues j : ℂ) - zl l)
  · rw [hu n, one_mul]
    gcongr
    exact hdist l

/-- **The largest eigenvalue of a rank-one spiked GOE or GUE** (Benaych-Georges–Nadakuditi,
Theorem 2.1 and §3.1). Let each array `G n` have independent standard Gaussian coordinates, with
any coupling across `n`, let `u n` be deterministic unit vectors and `θ > 0`. Then almost surely
the largest eigenvalue of `H_N + θ u uᴴ`, `H_N = gaussianEnsemble β N (G n)`, `N = n + 1`,
`u = u n`, tends to `θ + θ⁻¹` if `θ > 1` and to `2` if `θ ≤ 1`. -/
theorem ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (u : ∀ n : ℕ, Fin (n + 1) → ℂ) (hu : ∀ n, ∑ i, ‖u n i‖ ^ 2 = 1) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ i, ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
        (isHermitian_ofReal_smul_vecMulVec θ (u n))).eigenvalues i) atTop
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
          (isHermitian_ofReal_smul_vecMulVec θ (u n))).eigenvalues i : ℝ) : ℂ) • e n) →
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
          (isHermitian_ofReal_smul_vecMulVec θ (u n))).eigenvalues i : ℝ) : ℂ) • e n) →
      (∀ n, star (e n) ⬝ᵥ e n = 1) →
      Tendsto (fun n ↦ ‖star (u n) ⬝ᵥ e n‖ ^ 2) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec (β := β) hG u hu]
    with ω h2 hiso e he he₁
  exact tendsto_norm_star_dotProduct_sq_of_le_one
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) hu h2
    (fun z hz ↦ hiso z hz.ne') hθ hθ1 _ he he₁

end TauCeti.Probability
