/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.Support
import TauCeti.Algebra.Order.Ring.Abs

/-!
# Removal of a point for the inhomogeneous weak divergence equation

In dimension at least two, a point is removable if the source is locally integrable on the
full domain and the flux is bounded almost everywhere near the puncture inside the domain.
Cutting a test function off at scale `r` incurs a flux error bounded by a constant times
`r^(dim - 1)`.

The homogeneous removability theorem of `TauCeti.Analysis.PDE.RemovablePoint` is a corollary.
The cutoff argument adapts Giada Franz's formalization in the `ForTauCeti` module and
O. Chodosh's *Introduction to minimal surfaces*, proof of Theorem 32.5.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω Ω' : Opens E}
  {V : E → E} {g : E → ℝ} {p : E}

omit [μ.IsAddHaarMeasure] in
private theorem integrable_fderiv_apply (φ : 𝓓(Ω, ℝ)) (hV : LocallyIntegrableOn V Ω μ) :
    Integrable (fun x ↦ fderiv ℝ (φ : E → ℝ) x (V x)) μ := by
  simpa only [TestFunction.gradientCLM_apply, real_inner_comm, inner_gradient_right,
    RCLike.conj_to_real] using (TestFunction.gradientCLM φ).integrable_inner hV

omit [μ.IsAddHaarMeasure] [BorelSpace E] in
private theorem locallyIntegrableOn_of_diff_singleton_of_ae_norm_le
    [NullSingletonClass μ] [IsFiniteMeasureOnCompacts μ]
    (hV : LocallyIntegrableOn V ((Ω : Set E) \ {p}) μ) {R C : ℝ} (hR : 0 < R)
    (hVC : ∀ᵐ x ∂μ.restrict ((Ω : Set E) ∩ ball p R), ‖V x‖ ≤ C) :
    LocallyIntegrableOn V Ω μ := by
  intro x hx
  by_cases heq : x = p
  · subst x
    have hμ : μ.restrict ((Ω : Set E) \ {p}) = μ.restrict Ω :=
      Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton p))
    have hm : AEStronglyMeasurable V (μ.restrict Ω) := hμ ▸ hV.aestronglyMeasurable
    have hi : IntegrableOn V ((Ω : Set E) ∩ ball p R) μ :=
      IntegrableOn.of_bound ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)
        (hm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) C hVC
    exact ⟨_, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hR)), hi⟩
  · rw [← Ne.nhdsWithin_sdiff_singleton heq (Ω : Set E)]
    exact hV x ⟨hx, fun hm ↦ heq (mem_singleton_iff.mp hm)⟩

private theorem tendsto_integral_cutoffFlux (hdim : 2 ≤ Module.finrank ℝ E)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr₀ : Tendsto r atTop (𝓝 0))
    {R C K : ℝ} (hrR : ∀ j, 2 * r j < R) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hV : ∀ᵐ x ∂μ.restrict ((Ω : Set E) ∩ ball p R), ‖V x‖ ≤ C)
    (φ : 𝓓(Ω, ℝ)) {A : ℕ → E → E →L[ℝ] ℝ}
    (hA : ∀ j x, ‖A j x‖ ≤ K * (r j)⁻¹)
    (hA₀ : ∀ j x, 2 * r j < dist x p → A j x = 0) :
    Tendsto (fun j ↦ ∫ x, φ x * A j x (V x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB p)
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ E = d + 2 := ⟨_, (Nat.sub_add_cancel hdim).symm⟩
  let a := B * K * C * 2 ^ (d + 2) * μ.real (ball (0 : E) 1)
  have ht : Tendsto (fun j ↦ a * r j ^ (d + 1)) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : d + 1 ≠ 0), mul_zero] using (hr₀.pow (d + 1)).const_mul a
  refine squeeze_zero_norm (fun j ↦ ?_) ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (Ω : Set E) ∩ closedBall p (2 * r j)) (fun x hx ↦ by
      by_cases hxΩ : x ∈ (Ω : Set E)
      · rw [hA₀ j x (lt_of_not_ge fun h ↦ hx ⟨hxΩ, h⟩), zero_apply, mul_zero]
      · simp only [φ.zero_on_compl hxΩ, Pi.zero_apply, zero_mul])]
  have hb := norm_setIntegral_smul_clm_apply_le (μ := μ)
    (s := (Ω : Set E) ∩ closedBall p (2 * r j))
    (measure_lt_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)
    (ae_of_all _ hB) (ae_of_all _ (hA j))
    (ae_restrict_of_ae_restrict_of_subset (t := (Ω : Set E) ∩ ball p R)
      (fun x (hx : x ∈ (Ω : Set E) ∩ closedBall p (2 * r j)) ↦
        ⟨hx.1, hx.2.trans_lt (hrR j)⟩) hV)
  have hrj := hr j
  simp only [smul_eq_mul] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (measureReal_mono inter_subset_right measure_closedBall_lt_top.ne) (by positivity)).trans_eq ?_)
  rw [Measure.addHaar_real_closedBall μ p (by positivity), hd, mul_pow, pow_succ (r j) (d + 1)]
  dsimp [a]
  field_simp [(hr j).ne']

omit [μ.IsAddHaarMeasure] in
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
  have hbint := integrable_fderiv_apply φ hV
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

/-- If the weak divergence equation holds off a point in dimension at least two, it also holds
across the point when the flux is bounded almost everywhere near it inside the domain and
the source is locally integrable on the full domain. -/
theorem HasWeakDivergenceOn.of_diff_singleton_of_bounded (hdim : 2 ≤ Module.finrank ℝ E)
    (h : HasWeakDivergenceOn μ Ω' V g) (hΩ : (Ω : Set E) \ {p} ⊆ Ω')
    (hg : LocallyIntegrableOn g Ω μ)
    (hb : ∃ R > 0, ∃ C : ℝ, ∀ᵐ x ∂μ.restrict ((Ω : Set E) ∩ ball p R), ‖V x‖ ≤ C) :
    HasWeakDivergenceOn μ Ω V g := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨R, hR, C, hVC⟩ := hb
  have hV := locallyIntegrableOn_of_diff_singleton_of_ae_norm_le
    (h.locallyIntegrableOn.mono_set hΩ) hR hVC
  let r (j : ℕ) : ℝ := R / 4 * (1 / ((j : ℝ) + 1))
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrR (j : ℕ) : 2 * r j < R := by
    have h₁ : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    dsimp [r]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hR.le]
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R / 4)
  obtain ⟨K, hK, hcut⟩ := exists_cutoff_fderiv_bound (E := E)
  choose χ A hsχ hχ hχ₁ hχ₀ hdχ hA hcA hA₀ using fun j ↦ hcut p (r j) (hr j)
  have hcB (j : ℕ) (x : E) : ‖1 - χ j x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using abs_one_sub_le_one_of_mem_Icc (hχ j x)
  have hlim (a : E → ℝ) (ha : Integrable a μ) :
      Tendsto (fun j ↦ ∫ x, (1 - χ j x) * a x ∂μ) atTop (𝓝 (∫ x, a x ∂μ)) := by
    simpa only [smul_eq_mul] using tendsto_integral_one_sub_smul hr₀
      (fun j ↦ (hsχ j 1).continuous) hχ hχ₀ ha
  refine hasWeakDivergenceOn_iff.2 ⟨hV, hg, fun φ ↦ ?_⟩
  have hbint := integrable_fderiv_apply φ hV
  have herr := tendsto_integral_cutoffFlux hdim hr hr₀ hrR (le_max_right C 0) hK
    (hVC.mono fun _ hx ↦ hx.trans (le_max_left C 0)) φ hA hA₀
  have heq (j : ℕ) := integral_cutoff_divergence_eq h hΩ hV φ (hsχ j 1)
    (by filter_upwards [ball_mem_nhds p (hr j)] with x hx
        exact hχ₁ j x (ball_subset_closedBall hx)) (hdχ j) (hcA j) (hcB j)
  have ht := ((hlim _ hbint).sub herr).congr heq
  rw [sub_zero] at ht
  simpa only [inner_gradient_right, RCLike.conj_to_real, smul_eq_mul] using
    tendsto_nhds_unique ht (hlim _ (φ.integrable_smul hg)).neg

end TauCeti
