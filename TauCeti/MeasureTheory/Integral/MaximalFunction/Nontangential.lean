/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel
-- Proof-only: the dilation law `MeasureTheory.Measure.lintegral_comp_inv_smul`.
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Nontangential bounds for radially decreasing kernels

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, and let `k` be a kernel dominated almost everywhere by a radially nonincreasing profile
`ρ : ℝ → ℝ≥0∞` on `[0, ∞)`, meaning `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere. For a dilated kernel
`k_ε z = ε⁻ⁿ k (ε⁻¹ • z)` (`ε > 0`) and any aperture `α : ℝ`, this file extends the radial
maximal bound of `TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel` to the
nontangential cone `dist y x ≤ α * ε`:

`‖(k_ε ⋆ f) y‖ₑ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`

(`TauCeti.eNorm_convolution_dilation_le_of_dist_le`), where `M f` is the centred maximal function
`TauCeti.maximalFunction`. The shifted profile `r ↦ ρ (max (r - α) 0)` is again nonincreasing on
`[0, ∞)`, and its mass is finite whenever `ρ 0 ≠ ∞` and `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞`
(`TauCeti.lintegral_comp_max_sub_zero_ne_top`), being bounded by
`ρ 0 * μ (closedBall 0 (2 * α)) + 2ⁿ * ∫⁻ z, ρ ‖z‖ ∂μ`.

## Main declarations

* `TauCeti.antitoneOn_comp_max_sub_zero`: shifting a radially nonincreasing profile preserves
  monotonicity on `[0, ∞)`.
* `TauCeti.lintegral_comp_max_sub_zero_le`, `TauCeti.lintegral_comp_max_sub_zero_ne_top`:
  mass bound and finiteness for the shifted radial profile `z ↦ ρ (max (‖z‖ - α) 0)`.
* `TauCeti.lintegral_eNorm_dilation_mul_le_of_dist_le`: nontangential `lintegral` convolution
  bound in the cone `dist y x ≤ α * ε`.
* `TauCeti.eNorm_convolution_dilation_le_of_dist_le`: nontangential norm bound for `(k_ε ⋆ f) y`.
* `TauCeti.convolutionExistsAt_dilation_of_dist_le`: existence of `(k_ε ⋆ f) y` wherever
  `M f x < ∞`.
* `TauCeti.iSup_eNorm_convolution_dilation_le_of_dist_lt`: nontangential maximal function bound
  over the open cone `{(y, ε) | 0 < ε ∧ dist y x < α * ε}`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ≥0∞}

/-- Shifting a radially nonincreasing profile outward by `α` preserves monotonicity on `[0, ∞)`. -/
theorem antitoneOn_comp_max_sub_zero (hρ : AntitoneOn ρ (Ici 0)) (α : ℝ) :
    AntitoneOn (fun r => ρ (max (r - α) 0)) (Ici 0) := fun _ _ _ _ hab =>
  hρ (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_right hab α))

/-- **Mass bound for a shifted radial profile.** For a profile `ρ` that is nonincreasing on
`[0, ∞)` and any `α : ℝ`, the integral of `z ↦ ρ (max (‖z‖ - α) 0)` is at most
`ρ 0 * μ (closedBall 0 (2 * α)) + 2ⁿ * ∫⁻ z, ρ ‖z‖ ∂μ`, where `n = finrank ℝ E`. -/
theorem lintegral_comp_max_sub_zero_le (hρ : AntitoneOn ρ (Ici 0)) (α : ℝ) :
    ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≤
      ρ 0 * μ (closedBall (0 : E) (2 * α)) +
        ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ z, ρ ‖z‖ ∂μ := by
  have hsplit := lintegral_add_compl (μ := μ) (fun z => ρ (max (‖z‖ - α) 0))
    (measurableSet_closedBall (x := (0 : E)) (ε := 2 * α))
  rw [← hsplit]
  refine add_le_add ?_ ?_
  · calc ∫⁻ z in closedBall (0 : E) (2 * α), ρ (max (‖z‖ - α) 0) ∂μ
        ≤ ∫⁻ _ in closedBall (0 : E) (2 * α), ρ 0 ∂μ :=
          setLIntegral_mono' measurableSet_closedBall fun z _ =>
            hρ le_rfl (le_max_right _ _) (le_max_right _ _)
      _ = ρ 0 * μ (closedBall (0 : E) (2 * α)) := setLIntegral_const _ _
  · have hout : ∀ z ∈ (closedBall (0 : E) (2 * α))ᶜ,
        ρ (max (‖z‖ - α) 0) ≤ ρ ‖(2 : ℝ)⁻¹ • z‖ := by
      intro z hz
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
      have hhalf : ‖(2 : ℝ)⁻¹ • z‖ ≤ max (‖z‖ - α) 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact le_trans (by linarith) (le_max_left _ _)
      exact hρ (norm_nonneg _) (le_max_right _ _) hhalf
    calc ∫⁻ z in (closedBall (0 : E) (2 * α))ᶜ, ρ (max (‖z‖ - α) 0) ∂μ
        ≤ ∫⁻ z in (closedBall (0 : E) (2 * α))ᶜ, ρ ‖(2 : ℝ)⁻¹ • z‖ ∂μ :=
          setLIntegral_mono' measurableSet_closedBall.compl hout
      _ ≤ ∫⁻ z, ρ ‖(2 : ℝ)⁻¹ • z‖ ∂μ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal |(2 : ℝ) ^ finrank ℝ E| * ∫⁻ z, ρ ‖z‖ ∂μ :=
          Measure.lintegral_comp_inv_smul μ (fun z => ρ ‖z‖) two_ne_zero
      _ = ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ z, ρ ‖z‖ ∂μ := by
          rw [abs_of_pos (by positivity)]

/-- **Finiteness of the shifted radial profile.** If `ρ` is nonincreasing on `[0, ∞)` with
`ρ 0 ≠ ∞` and finite mass `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞`, then the shifted profile
`z ↦ ρ (max (‖z‖ - α) 0)` also has finite mass for every `α : ℝ`. -/
theorem lintegral_comp_max_sub_zero_ne_top (hρ : AntitoneOn ρ (Ici 0)) (hρ0 : ρ 0 ≠ ∞)
    (hmass : ∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞) (α : ℝ) :
    ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_comp_max_sub_zero_le hρ α)
  exact ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hρ0 (isCompact_closedBall (0 : E) (2 * α)).measure_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass⟩

section ENorm

variable [ENorm F] {f : E → F}

/-- **Nontangential bound for dilated kernels with a radially decreasing majorant.** If `ρ` is
nonincreasing on `[0, ∞)` and `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere, then for every `ε > 0`,
every `α : ℝ`, and every `y` with `dist y x ≤ α * ε`,

`∫⁻ z, ‖k_ε z‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`,

where `k_ε z = ε⁻ⁿ k (ε⁻¹ • z)` and `n = finrank ℝ E`. -/
theorem lintegral_eNorm_dilation_mul_le_of_dist_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {k : E → G} (hρ : AntitoneOn ρ (Ici 0))
    (hk : ∀ᵐ z ∂μ, ‖k z‖ₑ ≤ ρ ‖z‖) (hf : AEMeasurable (fun z => ‖f z‖ₑ) μ)
    {x y : E} {α ε : ℝ} (hε : 0 < ε) (hdist : dist y x ≤ α * ε) :
    ∫⁻ z, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤
      (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x := by
  set c : ℝ≥0∞ := ENNReal.ofReal (ε ^ finrank ℝ E)⁻¹
  have hε' : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  have hsmul (z : E) : ε⁻¹ * ‖z‖ = ‖ε⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε']
  have hshift : ∫⁻ z, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ =
      ∫⁻ w, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • (y - x + w))‖ₑ * ‖f (x - w)‖ₑ ∂μ := by
    rw [← lintegral_add_left_eq_self
      (fun z => ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ) (y - x)]
    congr 1; ext w; congr 2; abel_nf
  have hρε : AntitoneOn (fun s => c * ρ (max (ε⁻¹ * s - α) 0)) (Ici 0) :=
    fun a ha b hb hab => mul_le_mul_right
      (antitoneOn_comp_max_sub_zero hρ α (mul_nonneg hε' ha) (mul_nonneg hε' hb)
        (mul_le_mul_of_nonneg_left hab hε')) c
  -- By the triangle inequality and `dist y x ≤ α * ε`, the shifted kernel is dominated by `hρε`.
  have hk_shift : ∀ᵐ w ∂μ,
      ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • (y - x + w))‖ₑ ≤ c * ρ (max (ε⁻¹ * ‖w‖ - α) 0) := by
    have hqmp : QuasiMeasurePreserving (fun w : E => ε⁻¹ • (y - x + w)) μ μ :=
      (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne')).comp
        (measurePreserving_add_left μ (y - x)).quasiMeasurePreserving
    filter_upwards [hqmp.ae hk] with w hw
    rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity)]
    refine mul_le_mul_right (hw.trans (hρ (le_max_right _ _) (norm_nonneg _) ?_)) c
    refine max_le ?_ (norm_nonneg _)
    rw [← hsmul]
    have htri : ‖w‖ - ‖y - x‖ ≤ ‖y - x + w‖ := by
      have := norm_add_le (y - x + w) (-(y - x))
      simp only [add_neg_cancel_comm, norm_neg] at this
      linarith
    have h1 : ε⁻¹ * ‖y - x‖ ≤ α :=
      (mul_le_mul_of_nonneg_left (dist_eq_norm y x ▸ hdist) hε').trans_eq (by field_simp [hε.ne'])
    linarith [mul_le_mul_of_nonneg_left htri hε']
  have hc : c * ENNReal.ofReal |ε ^ finrank ℝ E| = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hmass : ∫⁻ z, c * ρ (max (ε⁻¹ * ‖z‖ - α) 0) ∂μ =
      ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ := by
    simp_rw [hsmul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Measure.lintegral_comp_inv_smul μ (fun z => ρ (max (‖z‖ - α) 0)) hε.ne',
      ← mul_assoc, hc, one_mul]
  rw [hshift, ← hmass]
  exact lintegral_eNorm_mul_eNorm_sub_le_lintegral_mul_maximalFunction hρε hk_shift hf x

end ENorm

section RCLike

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {k : E → 𝕜} {f : E → V}

/-- **Nontangential bound for dilated convolutions.** If `ρ` is nonincreasing on `[0, ∞)` and
`‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere, then for every `ε > 0`, every `α : ℝ`, and every `y` with
`dist y x ≤ α * ε`,

`‖(k_ε ⋆ f) y‖ₑ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`,

where `k_ε z = ε⁻ⁿ k (ε⁻¹ • z)` and `n = finrank ℝ E`. -/
theorem eNorm_convolution_dilation_le_of_dist_le [NormedSpace ℝ V]
    (hρ : AntitoneOn ρ (Ici 0)) (hk : ∀ᵐ z ∂μ, ‖k z‖ₑ ≤ ρ ‖z‖)
    (hf : AEStronglyMeasurable f μ) {x y : E} {α ε : ℝ} (hε : 0 < ε) (hdist : dist y x ≤ α * ε) :
    ‖((fun z => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ≤
      (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x := by
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simpa only [lsmul_apply, eNorm_smul] using
    lintegral_eNorm_dilation_mul_le_of_dist_le hρ hk hf.eNorm hε hdist

/-- **Nontangential existence of dilated convolutions.** If `ρ` is nonincreasing on `[0, ∞)`
with `ρ 0 ≠ ∞` and finite mass `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞`, and `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere,
then for every `ε > 0`, `α : ℝ`, and `y` with `dist y x ≤ α * ε`, the convolution
`(k_ε ⋆ f) y` exists whenever `M f x < ∞`. -/
theorem convolutionExistsAt_dilation_of_dist_le (hρ : AntitoneOn ρ (Ici 0)) (hρ0 : ρ 0 ≠ ∞)
    (hmass : ∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞) (hk_meas : AEStronglyMeasurable k μ)
    (hk : ∀ᵐ z ∂μ, ‖k z‖ₑ ≤ ρ ‖z‖) (hf : AEStronglyMeasurable f μ) {x y : E}
    (hMf : maximalFunction μ f x ≠ ∞) {α ε : ℝ} (hε : 0 < ε)
    (hdist : dist y x ≤ α * ε) :
    ConvolutionExistsAt (fun z => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)) f y (lsmul 𝕜 𝕜) μ := by
  have hkε : AEStronglyMeasurable (fun z => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)) μ :=
    (hk_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne'))).const_smul _
  refine ⟨hkε.convolution_integrand_snd _ hf y, ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top
    (lintegral_comp_max_sub_zero_ne_top hρ hρ0 hmass α).lt_top hMf.lt_top)
  simpa only [lsmul_apply, eNorm_smul] using
    lintegral_eNorm_dilation_mul_le_of_dist_le hρ hk hf.eNorm hε hdist

/-- **Nontangential maximal bound for dilated convolutions.** Taking the supremum over all
`(y, ε)` in the open cone `0 < ε` and `dist y x < α * ε`,

`⨆ ε > 0, ⨆ dist y x < α * ε, ‖(k_ε ⋆ f) y‖ₑ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`. -/
theorem iSup_eNorm_convolution_dilation_le_of_dist_lt [NormedSpace ℝ V]
    (hρ : AntitoneOn ρ (Ici 0)) (hk : ∀ᵐ z ∂μ, ‖k z‖ₑ ≤ ρ ‖z‖)
    (hf : AEStronglyMeasurable f μ) (x : E) (α : ℝ) :
    ⨆ (ε : {ε : ℝ // 0 < ε}) (y : {y : E // dist y x < α * ε.val}),
      ‖((fun z => (ε.val ^ finrank ℝ E)⁻¹ • k (ε.val⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y.val‖ₑ ≤
      (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x :=
  iSup₂_le fun ε y => eNorm_convolution_dilation_le_of_dist_le hρ hk hf ε.property y.property.le

end RCLike

end TauCeti
