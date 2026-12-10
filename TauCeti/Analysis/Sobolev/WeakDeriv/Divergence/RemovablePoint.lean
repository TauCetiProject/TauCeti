/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Removal of a point for the inhomogeneous weak divergence equation

In dimension at least two, a point is removable for a locally bounded flux with locally
integrable divergence. Cutting a test function off at scale `r` incurs a flux error bounded
by a constant times `r^(dim - 1)`. The source term only needs local integrability.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω Ω' : Opens E}
  {V : E → E} {g : E → ℝ} {p : E}

omit [BorelSpace E] in
private theorem norm_integral_cutoffFlux_le {φ : E → ℝ} {A : E → E →L[ℝ] ℝ}
    {r C B K : ℝ} (hV : ∀ x ∈ closedBall p (2 * r), ‖V x‖ ≤ C)
    (hφ : ∀ x, ‖φ x‖ ≤ B) (hA : ∀ x, ‖A x‖ ≤ K * r⁻¹)
    (hzero : ∀ x, 2 * r < dist x p → A x = 0) :
    ‖∫ x, φ x * A x (V x) ∂μ‖ ≤ B * (K * r⁻¹ * C) * μ.real (closedBall p (2 * r)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall p (2 * r))
    (fun x hx ↦ by rw [hzero x (lt_of_not_ge (mt mem_closedBall.2 hx)), zero_apply, mul_zero])]
  apply norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
  intro x hx
  rw [norm_mul]
  exact mul_le_mul (hφ x) (((A x).le_opNorm _).trans
    (mul_le_mul (hA x) (hV x hx) (norm_nonneg _) ((norm_nonneg _).trans (hA x))))
    (norm_nonneg _) ((norm_nonneg _).trans (hφ x))

/-- If the weak divergence equation holds off a point in dimension at least two, it also holds
across the point when the flux is bounded near it and both the flux and the source are locally
integrable on the full domain. -/
theorem HasWeakDivergenceOn.of_diff_singleton_of_bounded (hdim : 2 ≤ Module.finrank ℝ E)
    (h : HasWeakDivergenceOn μ Ω' V g) (hΩ : (Ω : Set E) \ {p} ⊆ Ω')
    (hV : LocallyIntegrableOn V Ω μ) (hg : LocallyIntegrableOn g Ω μ)
    (hb : ∃ C : ℝ, ∀ᶠ x in 𝓝 p, ‖V x‖ ≤ C) : HasWeakDivergenceOn μ Ω V g := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC⟩ := hb
  obtain ⟨R, hR, hVC⟩ := Metric.eventually_nhds_iff.1 hC
  let r (j : ℕ) : ℝ := R / 4 * (1 / ((j : ℝ) + 1))
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrR (j : ℕ) : 2 * r j < R := by
    have h₁ : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    dsimp [r]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hR.le]
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R / 4)
  obtain ⟨K, -, hcut⟩ := exists_cutoff_fderiv_bound (E := E)
  choose χ A hsχ hχ hχ₁ hχ₀ hdχ hA hcA hA₀ using fun j ↦ hcut p (r j) (hr j)
  let c (j : ℕ) (x : E) := 1 - χ j x
  have hcs (j : ℕ) : ContDiff ℝ 1 (c j) := contDiff_const.sub (hsχ j 1)
  have hcB (j : ℕ) (x : E) : ‖c j x‖ ≤ 1 := by
    rw [show c j x = 1 - χ j x from rfl, Real.norm_of_nonneg (sub_nonneg.2 (hχ j x).2)]
    linarith [(hχ j x).1]
  have hclim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ c j x) atTop (𝓝 1) := by
    filter_upwards [μ.ae_ne p] with x hx
    have ht : ∀ᶠ j in atTop, 2 * r j < dist x p :=
      (hr₀.const_mul 2).eventually (gt_mem_nhds (by simpa using dist_pos.2 hx))
    refine tendsto_const_nhds.congr' (ht.mono fun j hj ↦ ?_)
    simp [c, hχ₀ j x hj]
  have hlim (a : E → ℝ) (ha : Integrable a μ) :
      Tendsto (fun j ↦ ∫ x, c j x * a x ∂μ) atTop (𝓝 (∫ x, a x ∂μ)) := by
    simpa only [smul_eq_mul, one_mul] using tendsto_integral_smul_of_tendsto_ae ha
      (Eventually.of_forall fun j ↦ (hcs j).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun j ↦ ae_of_all _ (hcB j)) hclim
  refine hasWeakDivergenceOn_iff.2 ⟨hV, hg, fun φ ↦ ?_⟩
  let b := fun x ↦ fderiv ℝ (φ : E → ℝ) x (V x)
  have hφ₁ : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hbint : Integrable b μ := hV.integrable_clm_apply_of_hasCompactSupport
    (hφ₁.continuous_fderiv one_ne_zero).continuousOn
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ)) ((tsupport_fderiv_subset ℝ).trans φ.tsupport_subset)
  have hgin : Integrable (fun x ↦ φ x * g x) μ := φ.integrable_smul hg
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  let err := fun j ↦ ∫ x, φ x * A j x (V x) ∂μ
  have herr : Tendsto err atTop (𝓝 0) := by
    obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ E = d + 2 := ⟨_, (Nat.sub_add_cancel hdim).symm⟩
    let a := B * K * C * 2 ^ (d + 2) * μ.real (ball (0 : E) 1)
    have ht : Tendsto (fun j ↦ a * r j ^ (d + 1)) atTop (𝓝 0) := by
      simpa only [zero_pow (by omega : d + 1 ≠ 0), mul_zero] using (hr₀.pow (d + 1)).const_mul a
    refine squeeze_zero_norm (fun j ↦ ?_) ht
    refine (norm_integral_cutoffFlux_le (μ := μ)
      (fun x hx ↦ hVC (hx.trans_lt (hrR j))) hB (hA j) (hA₀ j)).trans_eq ?_
    rw [Measure.addHaar_real_closedBall μ p (by positivity), hd, mul_pow, pow_succ (r j) (d + 1)]
    dsimp [a]
    field_simp [(hr j).ne']
  have heq (j : ℕ) : (∫ x, c j x * b x ∂μ) - err j = -∫ x, c j x * (φ x * g x) ∂μ := by
    let ψ := fun x ↦ c j x * φ x
    have hψc : ContDiff ℝ 1 ψ := (hcs j).mul (φ.contDiff.of_le (by simp))
    have hψs : tsupport ψ ⊆ Ω' := by
      intro x hx
      refine hΩ ⟨φ.tsupport_subset (tsupport_mul_subset_right hx), ?_⟩
      rintro rfl
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
      filter_upwards [ball_mem_nhds x (hr j)] with z hz
      simp [ψ, c, hχ₁ j z (ball_subset_closedBall hz)]
    have hi₁ : Integrable (fun x ↦ c j x * b x) μ := hbint.bdd_mul
      (hcs j).continuous.aestronglyMeasurable (ae_of_all _ (hcB j))
    have hi₂ : Integrable (fun x ↦ φ x * A j x (V x)) μ :=
      hV.integrable_smul_clm_apply_of_hasCompactSupport φ.continuous.continuousOn
        φ.hasCompactSupport φ.tsupport_subset (hcA j).continuousOn
    rw [show err j = _ from rfl, ← integral_sub hi₁ hi₂]
    convert h.integral_inner_gradient_eq_neg_integral_mul_of_contDiff hψc
      φ.hasCompactSupport.mul_left hψs using 1
    · apply integral_congr_ae
      filter_upwards with x
      rw [inner_gradient_right, RCLike.conj_to_real]
      have hp := ((hasFDerivAt_const (1 : ℝ) x).sub (hdχ j x)).mul
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt
      rw [show fderiv ℝ ψ x = _ from hp.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, zero_sub, neg_apply, Pi.sub_apply, b, c]
      ring
    · congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ (mul_assoc _ _ _).symm
  have ht := ((hlim b hbint).sub herr).congr heq
  rw [sub_zero] at ht
  simpa only [inner_gradient_right, RCLike.conj_to_real] using
    tendsto_nhds_unique ht (hlim _ hgin).neg

end TauCeti
