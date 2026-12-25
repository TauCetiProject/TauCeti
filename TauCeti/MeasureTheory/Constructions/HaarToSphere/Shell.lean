/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Slicing a spherical shell by spheres

Let `E` be a nontrivial real normed space of finite dimension `d` with an additive Haar measure
`μ`, and let `0 ≤ a`. This file slices the shell `{x | a < ‖x‖ < b}` by the spheres of radius
`r ∈ (a, b)`, each parametrized by the unit sphere with its surface measure `μ.toSphere`. No
continuity is assumed, only measurability, so the statements hold for almost every radius.

## Main declarations

* `TauCeti.isOpen_preimage_norm_Ioo`, `TauCeti.measurableSet_preimage_norm_Ioo`: the shell is open,
  hence measurable.
* `TauCeti.closure_preimage_norm_Ioo_subset`, `TauCeti.isCompact_closure_preimage_norm_Ioo`: its
  closure lies in the closed shell, and is compact in a proper space.
* `TauCeti.norm_smul_mem_Ioo_of_mem_sphere`: for `r ∈ (a, b)` the sphere of radius `r` lies in the
  shell.
* `MeasureTheory.Measure.ae_restrict_Ioo_ae_toSphere_of_ae`: a property that holds almost
  everywhere on the shell holds almost everywhere on almost every sphere.
* `TauCeti.setLIntegral_preimage_norm_Ioo_eq`: integration over the shell, with the radius
  outermost, `∫⁻ x in shell, f x = ∫⁻ r in (a, b), r ^ (d - 1) * ∫⁻ θ, f (r • θ)`.
* `TauCeti.setLIntegral_preimage_norm_Ioo_comp_normalize`: the integral over the shell of a
  function of the direction `NormedSpace.normalize x` is a multiple of its integral over the unit
  sphere.
* `TauCeti.exists_seq_tendsto_ae_lintegral_toSphere_smul`: convergence to zero in `L¹` of the shell
  is convergence to zero in `L¹` of almost every sphere, along a subsequence.
-/

public section

noncomputable section

open MeasureTheory Metric Module NormedSpace Set
open scoped ENNReal

namespace TauCeti

section Set

variable {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}

/-- The shell `{a < ‖x‖ < b}` is open. -/
theorem isOpen_preimage_norm_Ioo : IsOpen ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b) :=
  isOpen_Ioo.preimage continuous_norm

/-- The shell `{a < ‖x‖ < b}` is measurable. -/
theorem measurableSet_preimage_norm_Ioo [MeasurableSpace E] [OpensMeasurableSpace E] :
    MeasurableSet ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b) :=
  isOpen_preimage_norm_Ioo.measurableSet

/-- The closure of the shell `{a < ‖x‖ < b}` lies in the closed shell `{a ≤ ‖x‖ ≤ b}`. -/
theorem closure_preimage_norm_Ioo_subset :
    closure ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b) ⊆ (fun x : E ↦ ‖x‖) ⁻¹' Icc a b :=
  closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_norm)

/-- In a proper space the shell `{a < ‖x‖ < b}` has compact closure. -/
theorem isCompact_closure_preimage_norm_Ioo [ProperSpace E] :
    IsCompact (closure ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b)) :=
  (isCompact_closedBall (0 : E) b).of_isClosed_subset isClosed_closure fun _ hx ↦
    mem_closedBall_zero_iff.2 (closure_preimage_norm_Ioo_subset hx).2

/-- For `r ∈ (a, b)` and `0 ≤ a`, the sphere of radius `r`, parametrized by the unit sphere, lies in
the shell `{a < ‖x‖ < b}`. -/
theorem norm_smul_mem_Ioo_of_mem_sphere [NormedSpace ℝ E] (ha : 0 ≤ a) {r : ℝ} (hr : r ∈ Ioo a b)
    (θ : sphere (0 : E) 1) : ‖r • (θ : E)‖ ∈ Ioo a b := by
  rwa [norm_smul_of_mem_sphere (ha.trans hr.1.le)]

end Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {a b : ℝ}

/-- **Almost everywhere on a shell is almost everywhere on almost every sphere.** -/
theorem _root_.MeasureTheory.Measure.ae_restrict_Ioo_ae_toSphere_of_ae (μ : Measure E)
    [μ.IsAddHaarMeasure] (ha : 0 ≤ a) {P : E → Prop}
    (hP : ∀ᵐ x ∂μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b), P x) :
    ∀ᵐ r ∂volume.restrict (Ioo a b), ∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere, P (r • (θ : E)) := by
  rw [ae_restrict_iff' measurableSet_preimage_norm_Ioo] at hP
  have h := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (μ.ae_toSphere_prod_volumeIoiPow_of_ae hP))
  have h' := (ae_volumeIoiPow_iff _ fun r ↦ ∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere,
    r • (θ : E) ∈ (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b → P (r • (θ : E))).1 h
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h'] with r hr hrI
  filter_upwards [hr (ha.trans_lt hrI.1)] with θ hθ
  exact hθ (norm_smul_mem_Ioo_of_mem_sphere ha hrI θ)

/-- The restrictions to almost every sphere of a function that is almost everywhere measurable on
the shell are almost everywhere measurable. -/
theorem _root_.AEMeasurable.ae_aemeasurable_toSphere_smul {β : Type*} [MeasurableSpace β]
    {f : E → β} (ha : 0 ≤ a)
    (hf : AEMeasurable f (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))) :
    ∀ᵐ r ∂volume.restrict (Ioo a b),
      AEMeasurable (fun θ : sphere (0 : E) 1 ↦ f (r • (θ : E))) μ.toSphere := by
  filter_upwards [μ.ae_restrict_Ioo_ae_toSphere_of_ae ha hf.ae_eq_mk] with r hr
  exact ⟨_, hf.measurable_mk.comp (by fun_prop), hr⟩

/-- For `f` almost everywhere measurable on the shell, its sphere integrals depend almost
everywhere measurably on the radius. -/
theorem _root_.AEMeasurable.lintegral_toSphere_smul {f : E → ℝ≥0∞} (ha : 0 ≤ a)
    (hf : AEMeasurable f (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))) :
    AEMeasurable (fun r : ℝ ↦ ∫⁻ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂μ.toSphere)
      (volume.restrict (Ioo a b)) := by
  refine ⟨fun r ↦ ∫⁻ θ : sphere (0 : E) 1, hf.mk f (r • (θ : E)) ∂μ.toSphere, ?_, ?_⟩
  · have hm := hf.measurable_mk
    exact Measurable.lintegral_prod_right' (f := fun q : ℝ × sphere (0 : E) 1 ↦
      hf.mk f (q.1 • (q.2 : E))) (hm.comp (by fun_prop))
  · filter_upwards [μ.ae_restrict_Ioo_ae_toSphere_of_ae ha hf.ae_eq_mk] with r hr
    exact lintegral_congr_ae hr

/-- **Integration over a shell in polar coordinates**, with the radius outermost, for nonnegative
functions: `∫⁻ x in {a < ‖x‖ < b}, f x = ∫⁻ r in (a, b), r ^ (d - 1) * ∫⁻ θ, f (r • θ)`. -/
theorem setLIntegral_preimage_norm_Ioo_eq {f : E → ℝ≥0∞} (ha : 0 ≤ a)
    (hf : AEMeasurable f (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))) :
    ∫⁻ x in (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b, f x ∂μ =
      ∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
        ∫⁻ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    have hempty : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      rw [mem_preimage, Subsingleton.elim x 0, norm_zero] at hx
      exact absurd hx.1 ha.not_gt
    simp [hempty]
  obtain ⟨F, hm, hfF⟩ := hf
  have _ : Measurable fun q : sphere (0 : E) 1 × ℝ ↦ F (q.2 • (q.1 : E)) :=
    hm.comp (by fun_prop)
  calc ∫⁻ x in (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b, f x ∂μ
      = ∫⁻ x, ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b).indicator F x ∂μ := by
        rw [lintegral_indicator measurableSet_preimage_norm_Ioo]
        exact lintegral_congr_ae hfF
    _ = ∫⁻ θ : sphere (0 : E) 1, ∫⁻ r in Ioo a b,
          ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * F (r • (θ : E)) ∂volume ∂μ.toSphere := by
        rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi
          (hm.indicator measurableSet_preimage_norm_Ioo)]
        refine lintegral_congr fun θ ↦ ?_
        have hIoo : Ioo a b ∩ Ioi 0 = Ioo a b :=
          inter_eq_left.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
        -- On the ray through `θ`, the indicator of the shell is that of `(a, b)`.
        refine Eq.trans ?_ ((setLIntegral_indicator measurableSet_Ioo fun r ↦
          ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * F (r • (θ : E))).trans (by rw [hIoo]))
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        by_cases hrI : r ∈ Ioo a b
        · rw [indicator_of_mem hrI, indicator_of_mem (by
            rwa [mem_preimage, norm_smul_of_mem_sphere hr.le])]
        · rw [indicator_of_notMem hrI, indicator_of_notMem (by
            rwa [mem_preimage, norm_smul_of_mem_sphere hr.le]), mul_zero]
    _ = ∫⁻ r in Ioo a b, ∫⁻ θ : sphere (0 : E) 1,
          ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * F (r • (θ : E)) ∂μ.toSphere :=
        lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [μ.ae_restrict_Ioo_ae_toSphere_of_ae ha hfF] with r hr
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact congrArg _ (lintegral_congr_ae (hr.mono fun _ h ↦ h.symm))

/-- **Integrating a function of the direction over a shell.** For measurable `f`,
`∫⁻ x in {a < ‖x‖ < b}, f (x / ‖x‖) = (∫⁻ r in (a, b), r ^ (d - 1)) * ∫⁻ θ, f θ`. -/
theorem setLIntegral_preimage_norm_Ioo_comp_normalize {f : E → ℝ≥0∞} (hf : Measurable f)
    (ha : 0 ≤ a) :
    ∫⁻ x in (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b, f (normalize x) ∂μ =
      (∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ (finrank ℝ E - 1))) *
        ∫⁻ θ : sphere (0 : E) 1, f θ ∂μ.toSphere := by
  rw [setLIntegral_preimage_norm_Ioo_eq (f := fun x ↦ f (normalize x)) ha
    (hf.comp measurable_normalize).aemeasurable, ← lintegral_mul_const _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hθ : ∀ θ : sphere (0 : E) 1, normalize (r • (θ : E)) = θ := fun θ ↦ by
    rw [normalize_smul_of_pos (ha.trans_lt hr.1),
      normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere θ)]
  simp only [hθ]

open Filter Topology in
/-- **Convergence in `L¹` of a shell is convergence in `L¹` of almost every sphere, along a
subsequence.** If the integrals of the nonnegative functions `f k` over the shell tend to zero, then
along a subsequence their integrals over the sphere of radius `r` tend to zero, for almost every
`r ∈ (a, b)`. -/
theorem exists_seq_tendsto_ae_lintegral_toSphere_smul {f : ℕ → E → ℝ≥0∞} (ha : 0 ≤ a)
    (hf : ∀ k, AEMeasurable (f k) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b)))
    (hlim : Tendsto (fun k ↦ ∫⁻ x in (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b, f k x ∂μ) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᵐ r ∂volume.restrict (Ioo a b),
      Tendsto (fun k ↦ ∫⁻ θ : sphere (0 : E) 1, f (m k) (r • (θ : E)) ∂μ.toSphere)
        atTop (𝓝 0) := by
  set H : ℕ → ℝ → ℝ≥0∞ := fun k r ↦ ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
    ∫⁻ θ : sphere (0 : E) 1, f k (r • (θ : E)) ∂μ.toSphere with hH
  have hHm : ∀ k, AEMeasurable (H k) (volume.restrict (Ioo a b)) := fun k ↦
    (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (finrank ℝ E - 1))).aemeasurable.mul
      ((hf k).lintegral_toSphere_smul ha)
  have hHt : Tendsto (fun k ↦ eLpNorm (H k) 1 (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
    refine hlim.congr fun k ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hHm k).aestronglyMeasurable,
      setLIntegral_preimage_norm_Ioo_eq ha (hf k)]
    simp only [eNorm_eq_self, hH]
  obtain ⟨m, hm, hmt⟩ := exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm one_ne_zero hHt
  refine ⟨m, hm, ?_⟩
  filter_upwards [hmt, ae_restrict_mem measurableSet_Ioo] with r hrt hr
  have hw0 : ENNReal.ofReal (r ^ (finrank ℝ E - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos (ha.trans_lt hr.1) _)).ne'
  have h := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (r ^ (finrank ℝ E - 1)))⁻¹) hrt
    (Or.inr (ENNReal.inv_ne_top.2 hw0))
  rw [mul_zero] at h
  refine h.congr fun k ↦ ?_
  rw [hH, ← mul_assoc, ENNReal.inv_mul_cancel hw0 ENNReal.ofReal_ne_top, one_mul]

end TauCeti
