/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Topology.UniformSpace.Equicontinuity.CountablyGenerated

/-!
# Weak convergence of the derivatives of Lipschitz functions

If real functions `Hᵢ` on a finite-dimensional space are uniformly Lipschitz and converge pointwise
to `h`, their derivatives need not converge pointwise, but they converge weakly-* in `L^∞`:

`∫ DHᵢ(x) (w x) dμ → ∫ Dh(x) (w x) dμ` for every integrable vector field `w`.

For a smooth compactly supported weight this is integration by parts, and the general case follows
by density in `L¹`, since the derivatives are uniformly bounded. The index filter is arbitrary.

## Main declarations

* `LipschitzWith.tendsto_integral_lineDeriv_mul`: weak-* convergence of the derivatives in a fixed
  direction.
* `LipschitzWith.tendsto_integral_fderiv_apply`: the same for a vector field of directions.
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped ENNReal NNReal ContDiff

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {l : Filter ι}
  {H : ι → E → ℝ} {h : E → ℝ} {C : ℝ≥0}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The integral of a directional derivative of a `C`-Lipschitz function against an integrable
weight `w` is at most `C ‖v‖ ∫ ‖w‖`. -/
private theorem LipschitzWith.norm_integral_lineDeriv_mul_le (hh : LipschitzWith C h) (v : E)
    {w : E → ℝ} (hw : Integrable w μ) :
    ‖∫ x, lineDeriv ℝ h x v * w x ∂μ‖ ≤ C * ‖v‖ * ∫ x, ‖w x‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.norm.const_mul _) (.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_lineDeriv_le_of_lipschitz ℝ hh) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private theorem LipschitzWith.integrable_lineDeriv_mul (hh : LipschitzWith C h) (v : E)
    {w : E → ℝ} (hw : Integrable w μ) : Integrable (fun x ↦ lineDeriv ℝ h x v * w x) μ :=
  hw.bdd_mul (c := C * ‖v‖) (measurable_lineDeriv hh.continuous).aestronglyMeasurable
    (.of_forall fun _ ↦ norm_lineDeriv_le_of_lipschitz ℝ hh)

/-- The weak-* convergence of directional derivatives, tested against a smooth compactly supported
function: integrate by parts and use dominated convergence. -/
private theorem LipschitzWith.tendsto_integral_lineDeriv_mul_of_contDiff
    {C' : ℝ≥0} (hH : ∀ i, LipschitzWith C (H i)) (hh : LipschitzWith C' h)
    (hlim : ∀ x, Tendsto (fun i ↦ H i x) l (𝓝 (h x))) (v : E) {w : E → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) :
    Tendsto (fun i ↦ ∫ x, lineDeriv ℝ (H i) x v * w x ∂μ) l
      (𝓝 (∫ x, lineDeriv ℝ h x v * w x ∂μ)) := by
  -- Pointwise convergence passes to a countably generated filter, as dominated convergence needs.
  obtain ⟨l', _, hl, hlim'⟩ := (LipschitzWith.uniformEquicontinuous H C
    hH).equicontinuous.exists_isCountablyGenerated_forall_tendsto hh.continuous hlim
  refine Tendsto.mono_left ?_ hl
  obtain ⟨D, hD⟩ := hw.lipschitzWith_of_hasCompactSupport hwc (by simp)
  simp_rw [fun i ↦ (hH i).integral_lineDeriv_mul_eq (μ := μ) hD hwc v,
    hh.integral_lineDeriv_mul_eq (μ := μ) hD hwc v]
  have hd (x : E) : lineDeriv ℝ w x (-v) = fderiv ℝ w x (-v) :=
    (hw.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp_rw [hd]
  have hdc : Continuous fun x ↦ fderiv ℝ w x (-v) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport fun x ↦ fderiv ℝ w x (-v) := hwc.fderiv_apply (𝕜 := ℝ) (-v)
  -- On the support of `w`, the functions `H i` are eventually bounded uniformly in `i`.
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖fderiv ℝ w x (-v)‖ * (|h 0| + 1 + C * ‖x‖))
    (.of_forall fun i ↦ (hdc.mul (hH i).continuous).aestronglyMeasurable) ?_ ?_
    (.of_forall fun x ↦ (hlim' x).const_mul _)
  · have h0 : ∀ᶠ i in l', |H i 0| ≤ |h 0| + 1 :=
      ((hlim' 0).abs.eventually_lt_const (lt_add_one _)).mono fun _ hi ↦ hi.le
    filter_upwards [h0] with i hi
    refine .of_forall fun x ↦ ?_
    rw [norm_mul]
    gcongr
    have h1 := (hH i).norm_sub_le x 0
    rw [sub_zero] at h1
    calc ‖H i x‖ = ‖H i 0 + (H i x - H i 0)‖ := by rw [add_sub_cancel]
      _ ≤ |h 0| + 1 + C * ‖x‖ := (norm_add_le _ _).trans (add_le_add hi h1)
  · exact Continuous.integrable_of_hasCompactSupport
      (hdc.norm.mul (continuous_const.add (continuous_const.mul continuous_norm)))
      (hds.norm.mul_right)

/-- **Weak-* convergence of directional derivatives.** If the `C`-Lipschitz functions `Hᵢ` converge
pointwise to `h`, then `∫ ∂_v Hᵢ w → ∫ ∂_v h w` for every direction `v` and every integrable `w`. -/
theorem LipschitzWith.tendsto_integral_lineDeriv_mul
    (hH : ∀ i, LipschitzWith C (H i)) (hlim : ∀ x, Tendsto (fun i ↦ H i x) l (𝓝 (h x))) (v : E)
    {w : E → ℝ} (hw : Integrable w μ) :
    Tendsto (fun i ↦ ∫ x, lineDeriv ℝ (H i) x v * w x ∂μ) l
      (𝓝 (∫ x, lineDeriv ℝ h x v * w x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hh : LipschitzWith C h :=
    (isClosed_setOfPred_lipschitzWith C).mem_of_tendsto (tendsto_pi_nhds.2 hlim) (.of_forall hH)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Approximate `w` in `L¹` by a smooth compactly supported `g`.
  set δ : ℝ := ε / (3 * (C * ‖v‖ + 1)) with hδ
  have hCv : 0 ≤ C * ‖v‖ := by positivity
  have hδ0 : 0 < δ := by positivity
  have hCδ : C * ‖v‖ * δ ≤ ε / 3 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨g, hgc, hg, -, hgδ⟩ := (memLp_one_iff_integrable.2 hw)
    |>.exist_contDiff_tsupport_subset_eLpNorm_sub_le (by simp) le_rfl isClosed_univ
      (t := univ) univ_mem (by simp) hδ0
  have hgi : Integrable g μ := hg.continuous.integrable_of_hasCompactSupport hgc
  have hwg : ∫ x, ‖w x - g x‖ ∂μ ≤ δ := by
    change ∫ x, ‖(w - g) x‖ ∂μ ≤ δ
    rw [integral_norm_eq_lintegral_eNorm (hw.sub hgi).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hδ0.le ?_
    simpa [eLpNorm_one_eq_lintegral_eNorm (hw.sub hgi).aestronglyMeasurable] using hgδ
  have hclose {f : E → ℝ} (hf : LipschitzWith C f) :
      dist (∫ x, lineDeriv ℝ f x v * w x ∂μ) (∫ x, lineDeriv ℝ f x v * g x ∂μ) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hf.integrable_lineDeriv_mul v hw)
      (hf.integrable_lineDeriv_mul v hgi)]
    simp_rw [← mul_sub]
    exact (hf.norm_integral_lineDeriv_mul_le v (hw.sub hgi)).trans
      ((mul_le_mul_of_nonneg_left hwg hCv).trans hCδ)
  filter_upwards [Metric.tendsto_nhds.1 (LipschitzWith.tendsto_integral_lineDeriv_mul_of_contDiff
    (μ := μ) hH hh hlim v hg hgc) (ε / 3) (by positivity)] with i hi
  have h1 := hclose (hH i)
  have h2 := hclose hh
  rw [dist_comm] at h2
  linarith [dist_triangle4 (∫ x, lineDeriv ℝ (H i) x v * w x ∂μ)
    (∫ x, lineDeriv ℝ (H i) x v * g x ∂μ) (∫ x, lineDeriv ℝ h x v * g x ∂μ)
    (∫ x, lineDeriv ℝ h x v * w x ∂μ)]

/-- The integral of the derivative of a Lipschitz function along an integrable vector field, in the
coordinates of a basis. -/
private theorem LipschitzWith.integral_fderiv_apply_eq_sum (hh : LipschitzWith C h) {w : E → E}
    (hw : Integrable w μ) :
    ∫ x, fderiv ℝ h x (w x) ∂μ =
      ∑ j, ∫ x, lineDeriv ℝ h x (finBasis ℝ E j) * (finBasis ℝ E).equivFunL (w x) j ∂μ := by
  have hwj (j) : Integrable (fun x ↦ (finBasis ℝ E).equivFunL (w x) j) μ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j ∘L
      (finBasis ℝ E).equivFunL.toContinuousLinearMap).integrable_comp hw
  rw [← integral_finsetSum _ fun j _ ↦ hh.integrable_lineDeriv_mul _ (hwj j)]
  refine integral_congr_ae (hh.ae_differentiableAt.mono fun x hx ↦ ?_)
  dsimp only
  conv_lhs => rw [← (finBasis ℝ E).sum_equivFun (w x), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [hx.lineDeriv_eq_fderiv, mul_comm]

/-- **Weak-* convergence of the derivatives of uniformly Lipschitz functions.** If the
`C`-Lipschitz functions `Hᵢ` converge pointwise to `h`, then `∫ DHᵢ(x) (w x) → ∫ Dh(x) (w x)` for
every integrable vector field `w`. -/
theorem LipschitzWith.tendsto_integral_fderiv_apply
    (hH : ∀ i, LipschitzWith C (H i)) (hlim : ∀ x, Tendsto (fun i ↦ H i x) l (𝓝 (h x)))
    {w : E → E} (hw : Integrable w μ) :
    Tendsto (fun i ↦ ∫ x, fderiv ℝ (H i) x (w x) ∂μ) l (𝓝 (∫ x, fderiv ℝ h x (w x) ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hh : LipschitzWith C h :=
    (isClosed_setOfPred_lipschitzWith C).mem_of_tendsto (tendsto_pi_nhds.2 hlim) (.of_forall hH)
  simp_rw [fun i ↦ (hH i).integral_fderiv_apply_eq_sum hw, hh.integral_fderiv_apply_eq_sum hw]
  exact tendsto_finsetSum _ fun j _ ↦ LipschitzWith.tendsto_integral_lineDeriv_mul hH hlim _
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j ∘L
      (finBasis ℝ E).equivFunL.toContinuousLinearMap).integrable_comp hw)
