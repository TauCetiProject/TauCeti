/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.Support
import TauCeti.Algebra.Order.Ring.Abs

/-!
# Removal of a point for the inhomogeneous weak divergence equation

A point of zero measure is removable if the source and flux are locally integrable and
`r⁻¹ ∫_{B(p, r)} ‖V‖ → 0` as `r → 0⁺`. A flux bounded almost everywhere near the
point satisfies this condition for Haar measure in dimension at least two.

The homogeneous removability theorem of `TauCeti.Analysis.PDE.RemovablePoint` is a corollary.
The cutoff argument adapts Giada Franz's formalization in the `ForTauCeti` module and
O. Chodosh's *Introduction to minimal surfaces*, proof of Theorem 32.5.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω Ω' : Opens E}
  {V : E → E} {g : E → ℝ} {p : E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem tendsto_integral_cutoffFlux
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr₀ : Tendsto r atTop (𝓝 0))
    {K : ℝ} (hV : ∀ j, IntegrableOn V (ball p (3 * r j)) μ)
    (hp : Tendsto (fun s ↦ s⁻¹ * ∫ x in ball p s, ‖V x‖ ∂μ) (𝓝[>] 0) (𝓝 0))
    (φ : 𝓓(Ω, ℝ)) {A : ℕ → E → E →L[ℝ] ℝ}
    (hA : ∀ j x, ‖A j x‖ ≤ K * (r j)⁻¹)
    (hA₀ : ∀ j x, 2 * r j < dist x p → A j x = 0) :
    Tendsto (fun j ↦ ∫ x, φ x * A j x (V x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB p)
  have h3 : Tendsto (fun j ↦ 3 * r j) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using hr₀.const_mul 3, .of_forall fun j ↦ mul_pos three_pos (hr j)⟩
  have hlim : Tendsto (fun j ↦ (3 * (B * K)) *
      ((3 * r j)⁻¹ * ∫ x in ball p (3 * r j), ‖V x‖ ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hp.comp h3).const_mul (3 * (B * K))
  refine squeeze_zero_norm (fun j ↦ ?_) hlim
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball p (3 * r j))
      (fun x hx ↦ by
        have hx' := le_of_not_gt (fun h ↦ hx (mem_ball.2 h))
        rw [hA₀ j x (by linarith only [hx', hr j]), zero_apply, mul_zero])]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x in ball p (3 * r j), (B * (K * (r j)⁻¹)) * ‖V x‖ ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        ((hV j).norm.const_mul _) (.of_forall fun x ↦ ?_)
      dsimp only
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hB x) (((A j x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hA j x) (norm_nonneg _)))
        (norm_nonneg _) hB₀
    _ = (3 * (B * K)) * ((3 * r j)⁻¹ * ∫ x in ball p (3 * r j), ‖V x‖ ∂μ) := by
      rw [integral_const_mul]
      field_simp [(hr j).ne']

private theorem integral_cutoff_divergence_eq (h : HasWeakDivergenceOn μ Ω' V g)
    (hΩ : (Ω : Set E) \ {p} ⊆ Ω') (hV : LocallyIntegrableOn V Ω μ)
    (φ : 𝓓(Ω, ℝ)) {χ : E → ℝ} {A : E → E →L[ℝ] ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ₁ : χ =ᶠ[𝓝 p] fun _ ↦ 1)
    (hdχ : ∀ x, HasFDerivAt χ (A x) x) (hcA : Continuous A)
    (hcB : ∀ x, ‖1 - χ x‖ ≤ 1) :
    (∫ x, (1 - χ x) * fderiv ℝ (φ : E → ℝ) x (V x) ∂μ) -
      (∫ x, φ x * A x (V x) ∂μ) = -∫ x, (1 - χ x) * (φ x * g x) ∂μ := by
  let ψ := fun x ↦ (1 - χ x) * φ x
  have hψc : ContDiff ℝ 1 ψ := (contDiff_const.sub hχ).mul (φ.contDiff.of_le (by simp))
  have hψs : tsupport ψ ⊆ Ω' :=
    (tsupport_one_sub_mul_subset_diff_singleton φ.tsupport_subset hχ₁).trans hΩ
  have hbint := φ.integrable_fderiv_apply hV
  have hi₁ : Integrable (fun x ↦ (1 - χ x) * fderiv ℝ (φ : E → ℝ) x (V x)) μ := by
    simpa only [Pi.sub_apply] using
      hbint.bdd_mul (continuous_const.sub hχ.continuous).aestronglyMeasurable (ae_of_all _ hcB)
  have hi₂ : Integrable (fun x ↦ φ x * A x (V x)) μ :=
    hV.integrable_smul_clm_apply_of_hasCompactSupport φ.continuous.continuousOn
      φ.hasCompactSupport φ.tsupport_subset hcA.continuousOn
  rw [← integral_sub hi₁ hi₂]
  convert h.integral_inner_gradient_eq_neg_integral_mul_of_contDiff hψc
    φ.hasCompactSupport.mul_left hψs using 1
  · apply integral_congr_ae
    filter_upwards with x
    rw [inner_gradient_right, RCLike.conj_to_real]
    have hp : HasFDerivAt ψ
        ((1 - χ x) • fderiv ℝ (φ : E → ℝ) x + φ x • (0 - A x)) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub (hdχ x)).mul
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [hp.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, zero_sub, neg_apply]
    ring
  · congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ (mul_assoc _ _ _).symm)

/-- The weak divergence equation extends across a zero-mass point when the flux is small in
mean: `r⁻¹ ∫_{B(p, r)} ‖V‖ → 0` as `r → 0⁺`. -/
theorem HasWeakDivergenceOn.of_diff_singleton [NullSingletonClass μ]
    (h : HasWeakDivergenceOn μ Ω' V g) (hΩ : (Ω : Set E) \ {p} ⊆ Ω')
    (hV : LocallyIntegrableOn V Ω μ) (hg : LocallyIntegrableOn g Ω μ)
    (hp : Tendsto (fun r ↦ r⁻¹ * ∫ x in ball p r, ‖V x‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    HasWeakDivergenceOn μ Ω V g := by
  by_cases hpΩ : p ∈ (Ω : Set E)
  swap
  · exact h.mono fun x hx ↦ hΩ ⟨hx, mem_compl_singleton_iff.mpr fun hxp ↦ hpΩ (hxp ▸ hx)⟩
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen p hpΩ
  obtain ⟨r, -, hrI, hr₀⟩ := exists_seq_strictAnti_tendsto' (show 0 < R / 3 by positivity)
  have hr (j : ℕ) : 0 < r j := (hrI j).1
  have hVr (j : ℕ) : IntegrableOn V (ball p (3 * r j)) μ := by
    have hRj : 3 * r j < R := by linarith only [(hrI j).2]
    exact (hV.integrableOn_compact_subset ((closedBall_subset_ball hRj).trans hRΩ)
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  obtain ⟨K, -, hcut⟩ := exists_cutoff_fderiv_bound (E := E)
  choose χ A hsχ hχ hχ₁ hχ₀ hdχ hA hcA hA₀ using fun j ↦ hcut p (r j) (hr j)
  have hcB (j : ℕ) (x : E) : ‖1 - χ j x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using
      abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (hχ j x).1 (hχ j x).2
  have hlim (a : E → ℝ) (ha : Integrable a μ) :
      Tendsto (fun j ↦ ∫ x, (1 - χ j x) * a x ∂μ) atTop (𝓝 (∫ x, a x ∂μ)) := by
    simpa only [smul_eq_mul] using tendsto_integral_one_sub_smul (measure_singleton p) hr₀
      (fun j ↦ (hsχ j 1).continuous) hχ hχ₀ ha
  refine hasWeakDivergenceOn_iff.2 ⟨hV, hg, fun φ ↦ ?_⟩
  have herr := tendsto_integral_cutoffFlux hr hr₀ hVr hp φ hA hA₀
  have heq (j : ℕ) := integral_cutoff_divergence_eq h hΩ hV φ (hsχ j 1)
    (by filter_upwards [ball_mem_nhds p (hr j)] with x hx
        exact hχ₁ j x (ball_subset_closedBall hx)) (hdχ j) (hcA j) (hcB j)
  have ht := ((hlim _ (φ.integrable_fderiv_apply hV)).sub herr).congr heq
  rw [sub_zero] at ht
  simpa only [inner_gradient_right, RCLike.conj_to_real, smul_eq_mul] using
    tendsto_nhds_unique ht (hlim _ (φ.integrable_smul hg)).neg

private theorem tendsto_inv_mul_integral_norm_of_ae_bound [μ.IsAddHaarMeasure]
    (hdim : 2 ≤ Module.finrank ℝ E) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hV : ∀ᵐ x ∂μ.restrict (ball p R), ‖V x‖ ≤ C) :
    Tendsto (fun r ↦ r⁻¹ * ∫ x in ball p r, ‖V x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ E = d + 2 := ⟨_, (Nat.sub_add_cancel hdim).symm⟩
  let a := C * μ.real (ball (0 : E) 1)
  have ht : Tendsto (fun r : ℝ ↦ a * r ^ (d + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (by omega : d + 1 ≠ 0), mul_zero] using (hid.pow (d + 1)).const_mul a
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp hr).le) (integral_nonneg fun _ ↦ norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hR)] with r hr hrR
    have hr₀ := mem_Ioi.mp hr
    have hbound : ∀ᵐ x ∂μ.restrict (ball p r), ‖‖V x‖‖ ≤ C := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR.le) hV] with x hx
      rwa [Real.norm_of_nonneg (norm_nonneg _)]
    have hi := norm_setIntegral_le_of_norm_le_const_ae measure_ball_lt_top hbound
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hi
    have hic := hi.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne) hC)
    rw [μ.addHaar_real_closedBall p hr₀.le, hd, pow_succ r (d + 1)] at hic
    refine (mul_le_mul_of_nonneg_left hic (inv_nonneg.mpr hr₀.le)).trans_eq ?_
    dsimp only [a]
    field_simp [hr₀.ne']

/-- If the weak divergence equation holds off a point in dimension at least two, it also holds
across the point when the flux is bounded almost everywhere near it inside the domain and
the source is locally integrable on the full domain. -/
theorem HasWeakDivergenceOn.of_diff_singleton_of_bounded [μ.IsAddHaarMeasure]
    (hdim : 2 ≤ Module.finrank ℝ E) (h : HasWeakDivergenceOn μ Ω' V g)
    (hΩ : (Ω : Set E) \ {p} ⊆ Ω') (hg : LocallyIntegrableOn g Ω μ)
    (hb : ∃ R > 0, ∃ C : ℝ, ∀ᵐ x ∂μ.restrict ((Ω : Set E) ∩ ball p R), ‖V x‖ ≤ C) :
    HasWeakDivergenceOn μ Ω V g := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  by_cases hpΩ : p ∈ (Ω : Set E)
  swap
  · exact h.mono fun x hx ↦ hΩ ⟨hx, mem_compl_singleton_iff.mpr fun hxp ↦ hpΩ (hxp ▸ hx)⟩
  obtain ⟨R, hR, C, hVC⟩ := hb
  have hV := (h.locallyIntegrableOn.mono_set hΩ).of_diff_singleton_of_ae_norm_le
    (measure_singleton p) (ball_mem_nhds p hR) measure_ball_lt_top hVC
  obtain ⟨S, hS, hSΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen p hpΩ
  refine h.of_diff_singleton hΩ hV hg
    (tendsto_inv_mul_integral_norm_of_ae_bound (C := max C 0) hdim (lt_min hS hR)
      (le_max_right C 0) ?_)
  exact (ae_restrict_of_ae_restrict_of_subset
    (subset_inter ((ball_subset_ball (min_le_left S R)).trans hSΩ)
      (ball_subset_ball (min_le_right S R))) hVC).mono fun _ hx ↦ hx.trans (le_max_left C 0)

end TauCeti
