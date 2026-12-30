/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Calculus.SegmentIncrement
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Group.Real

/-!
# Hardy's inequality with radial derivatives

For `u` of class `C¹` on `EuclideanSpace ℝ (Fin d)`, compactly supported away from the origin,
and `2 (γ - 1) + d ≠ 0`,
`∫ |x|^{2(γ-1)} u² ≤ (2 / |2(γ-1)+d|)² ∫ |x|^{2γ} (∂_r u)²`,
where `∂_r u(x) = fderiv ℝ u x (‖x‖⁻¹ • x)` is the derivative in the radial direction.
This is `TauCeti.PDE.kondratiev_hardy`, the `p = 2` Hardy inequality in §5.1 of the
`EllipticProblemsOnNonsmoothDomains` roadmap.

The proof integrates the one-dimensional weighted Hardy inequality along every ray through the
origin, using polar coordinates.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 330.
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015, Theorem 1.2.1.
-/

public section

noncomputable section

open MeasureTheory Set Metric Module
open scoped ENNReal Topology

namespace TauCeti.PDE

private theorem enorm_sub_le_lintegral_fderiv_smul_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} (hu : ContDiff ℝ 1 u) {ω : E}
    {a b : ℝ} (hab : a ≤ b) :
    ‖u (b • ω) - u (a • ω)‖ₑ ≤
      ∫⁻ t in Ioc a b, ‖fderiv ℝ u (t • ω) ω‖ₑ := by
  have hγ : ContDiff ℝ 1 fun t : ℝ => u (t • ω) := hu.comp (contDiff_id.smul contDiff_const)
  refine ((eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hγ.contDiffOn hab).trans_eq
    (by rw [restrict_Ioc_eq_restrict_Icc])).trans (lintegral_mono fun t => ?_)
  have hd : deriv (fun t : ℝ => u (t • ω)) t = fderiv ℝ u (t • ω) ω := by
    simpa only [zero_add] using (hu.differentiable one_ne_zero (0 + t • ω)).deriv_comp_add_smul
  rw [hd]

private theorem enorm_apply_smul_le_lintegral_Ici_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    {ω : E} (hω : ‖ω‖ = 1) (r : ℝ) :
    ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ici r, ‖fderiv ℝ u (t • ω) ω‖ₑ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hb : u (max r (R + 1) • ω) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => by
      have h := mem_closedBall_zero_iff.1 (hR hm)
      rw [norm_smul, hω, mul_one, Real.norm_eq_abs] at h
      linarith [le_abs_self (max r (R + 1)), le_max_right r (R + 1)]
  calc ‖u (r • ω)‖ₑ = ‖u (max r (R + 1) • ω) - u (r • ω)‖ₑ := by
        rw [hb, zero_sub, eNorm_neg]
    _ ≤ ∫⁻ t in Ioc r (max r (R + 1)), ‖fderiv ℝ u (t • ω) ω‖ₑ :=
        enorm_sub_le_lintegral_fderiv_smul_apply hu (le_max_left _ _)
    _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)

private theorem enorm_apply_smul_le_lintegral_Ioc_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0) {ω : E}
    {r : ℝ} (hr : 0 ≤ r) :
    ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω) ω‖ₑ := by
  calc ‖u (r • ω)‖ₑ = ‖u (r • ω) - u ((0 : ℝ) • ω)‖ₑ := by
        rw [zero_smul, h0, sub_zero]
    _ ≤ _ := enorm_sub_le_lintegral_fderiv_smul_apply hu hr

private theorem hardy_ray_radial {p s : ℝ} (hp : 1 ≤ p) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} (hu : ContDiff ℝ 1 u) {ω : E}
    (hω : ‖ω‖ = 1)
    (h : (p < finrank ℝ E + s ∧ HasCompactSupport u) ∨ (finrank ℝ E + s < p ∧ u 0 = 0)) :
    ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p *
        ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + (s - p))) ≤
      ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) *
        ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω) ω‖ₑ ^ p *
          ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f : ℝ → ℝ≥0∞ := fun t => ‖fderiv ℝ u (t • ω) ω‖ₑ
  have hfm : AEMeasurable f (volume.restrict (Ioi 0)) :=
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_id.smul continuous_const)).eNorm.measurable.aemeasurable
  set ε : ℝ := ((finrank ℝ E : ℝ) - 1 + s) / p with hε_def
  have he1 : p * (ε - 1) = (finrank ℝ E : ℝ) - 1 + (s - p) := by
    rw [hε_def]; field_simp; ring
  have he2 : ε * p = (finrank ℝ E : ℝ) - 1 + s := by
    rw [hε_def]; field_simp
  rw [← he1, ← he2]
  rcases h with ⟨hps, hc⟩ | ⟨hps, h0⟩
  · have hε : ε - 1 + p⁻¹ = |finrank ℝ E + s - p| / p := by
      rw [abs_of_pos (by linarith), hε_def]; field_simp; ring
    have hpos : 1 - p⁻¹ < ε := by
      linarith [div_pos (abs_pos.2 (by linarith : finrank ℝ E + s - p ≠ 0)) hp0]
    have hC : ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) =
        ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) := by
      rw [hε, Real.rpow_neg_eq_inv_rpow, inv_div]
    have hg (r : ℝ) : ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ici r, f t :=
      enorm_apply_smul_le_lintegral_Ici_apply hu hc hω r
    have hL : ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) ≤
        ∫⁻ r in Ioi 0, (∫⁻ t in Ici r, f t) ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) :=
      lintegral_mono fun r => by gcongr; exact hg r
    rw [← hC]
    exact hL.trans (hardy_tail_rpow_weight_le hp hpos hfm)
  · have hε : 1 - p⁻¹ - ε = |finrank ℝ E + s - p| / p := by
      rw [abs_of_neg (by linarith), hε_def]; field_simp; ring
    have hpos : ε < 1 - p⁻¹ := by
      linarith [div_pos (abs_pos.2 (by linarith : finrank ℝ E + s - p ≠ 0)) hp0]
    have hC : ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) =
        ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) := by
      rw [hε, Real.rpow_neg_eq_inv_rpow, inv_div]
    have hg {r : ℝ} (hr : 0 < r) : ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ioc 0 r, f t :=
      enorm_apply_smul_le_lintegral_Ioc_apply hu h0 hr.le
    have hL : ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) ≤
        ∫⁻ r in Ioi 0, (∫⁻ t in Ioc 0 r, f t) ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) :=
      setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) => by gcongr; exact hg hr
    rw [← hC]
    exact hL.trans (hardy_rpow_weight_le hp hpos hfm)


private theorem continuous_fderiv_radial_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} (hu : ContDiff ℝ 1 u) (h0 : (0 : E) ∉ tsupport u) :
    Continuous fun x : E => fderiv ℝ u x (‖x‖⁻¹ • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hu_near : u =ᶠ[𝓝 (0 : E)] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h0
    have hdf : fderiv ℝ u =ᶠ[𝓝 (0 : E)] (fun _ => (0 : E →L[ℝ] ℝ)) := by
      filter_upwards [hu_near.fderiv (𝕜 := ℝ)] with y hy
      simpa using hy
    have hzero :
        (fun x : E => fderiv ℝ u x (‖x‖⁻¹ • x)) =ᶠ[𝓝 (0 : E)] fun _ => 0 := by
      filter_upwards [hdf] with y hy
      simp [hy]
    exact (continuousAt_const (x := (0 : E)) (y := (0 : ℝ))).congr_of_eventuallyEq hzero
  · have hdir : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) x := by
      have hinv : ContinuousAt (fun y : E => ‖y‖⁻¹) x :=
        (continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hx)
      exact hinv.smul continuousAt_id
    exact ((hu.continuous_fderiv one_ne_zero).continuousAt).clm_apply hdir

private theorem lintegral_fderiv_radial_apply_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : E → ℝ) {γ : ℝ}
    (ω : sphere (0 : E) 1) :
    (∫⁻ r in Ioi (0 : ℝ),
      ‖fderiv ℝ u (r • (ω : E))
            (‖r • (ω : E)‖⁻¹ • (r • (ω : E)))‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - 1 + 2 * γ))) =
    ∫⁻ r in Ioi (0 : ℝ), ‖fderiv ℝ u (r • (ω : E)) (ω : E)‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - 1 + 2 * γ)) := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hnorm : ‖r • (ω : E)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hdir : ‖r • (ω : E)‖⁻¹ • (r • (ω : E)) = (ω : E) := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hdir]

private theorem sphere_lintegral_hardy_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} {u : E → ℝ} (hu : ContDiff ℝ 1 u) {γ : ℝ}
    (hcases : (2 < (Module.finrank ℝ E : ℝ) + 2 * γ ∧ HasCompactSupport u) ∨
      ((Module.finrank ℝ E : ℝ) + 2 * γ < 2 ∧ u 0 = 0)) :
    (∫⁻ ω : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ‖u (r • (ω : E))‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - 1 + (2 * γ - 2))))
      ∂μ.toSphere) ≤
    ENNReal.ofReal ((2 / |2 * γ - 2 + (Module.finrank ℝ E : ℝ)|) ^ 2) *
      ∫⁻ ω : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ), ‖fderiv ℝ u (r • (ω : E)) (ω : E)‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - 1 + 2 * γ)))
        ∂μ.toSphere := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
  rw [show 2 * γ - 2 + (Module.finrank ℝ E : ℝ) = (Module.finrank ℝ E : ℝ) + 2 * γ - 2 by
    ring]
  simpa only [Real.rpow_two] using
    hardy_ray_radial (p := 2) (s := 2 * γ) one_le_two hu hω hcases

/-- Extended-integral form of the radial Hardy inequality with `p = 2`. -/
private theorem kondratiev_hardy_enorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : (0 : E) ∉ tsupport u) {γ : ℝ}
    (hγ : 2 * γ - 2 + (Module.finrank ℝ E : ℝ) ≠ 0) :
    ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (2 * γ - 2)) ∂μ ≤
      ENNReal.ofReal ((2 / |2 * γ - 2 + (Module.finrank ℝ E : ℝ)|) ^ 2) *
        ∫⁻ x, ‖fderiv ℝ u x (‖x‖⁻¹ • x)‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (‖x‖ ^ (2 * γ)) ∂μ := by
  have hu0 : u 0 = 0 := by
    by_contra h
    exact h0 (subset_tsupport u h)
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : ∀ x : E, u x = 0 := fun x => by
      rw [Subsingleton.elim x 0, hu0]
    have hL :
        ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (2 * γ - 2)) ∂μ = 0 := by
      simp [hzero]
    rw [hL]
    positivity
  · have : Nontrivial E := hE
    have hcases : (2 < (Module.finrank ℝ E : ℝ) + 2 * γ ∧ HasCompactSupport u) ∨
        ((Module.finrank ℝ E : ℝ) + 2 * γ < 2 ∧ u 0 = 0) := by
      have hB : (Module.finrank ℝ E : ℝ) + 2 * γ - 2 ≠ 0 := by
        rw [show (Module.finrank ℝ E : ℝ) + 2 * γ - 2 = 2 * γ - 2 + (finrank ℝ E) by ring]
        exact hγ
      rcases lt_or_gt_of_ne hB with hlt | hgt
      · exact Or.inr ⟨by linarith, hu0⟩
      · exact Or.inl ⟨by linarith, hc⟩
    have hLmeas : Measurable fun x : E => ‖u x‖ₑ ^ (2 : ℝ) :=
      hu.continuous.eNorm.measurable.pow_const 2
    have hRmeas :
        Measurable fun x : E => ‖fderiv ℝ u x (‖x‖⁻¹ • x)‖ₑ ^ (2 : ℝ) :=
      (continuous_fderiv_radial_apply hu h0).eNorm.measurable.pow_const 2
    rw [TauCeti.lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
        (μ := μ) (f := fun x => ‖u x‖ₑ ^ (2 : ℝ)) hLmeas (2 * γ - 2),
      TauCeti.lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
        (μ := μ) (f := fun x => ‖fderiv ℝ u x (‖x‖⁻¹ • x)‖ₑ ^ (2 : ℝ))
        hRmeas (2 * γ)]
    rw [lintegral_congr fun ω => lintegral_fderiv_radial_apply_eq u ω]
    exact sphere_lintegral_hardy_le (μ := μ) hu hcases

/-- Integrability of the weighted square of a function supported away from the origin. -/
private theorem integrable_weight_mul_sq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ tsupport u) (a : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ a * u x ^ 2) volume := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ a * u x ^ 2 := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have hu_near : u =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp h0
      refine (continuousAt_const (x := (0 : EuclideanSpace ℝ (Fin d)))
        (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hu_near] with y hy
      simp [hy]
    · exact ((TauCeti.contDiffAt_norm_rpow_of_ne (n := 1) a hx).continuousAt).mul
        (hu.continuous.continuousAt.pow 2)
  have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ a * u x ^ 2) :=
    (hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_left
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Integrability of the weighted square of the radial derivative of a function supported away
from the origin. -/
private theorem integrable_weight_mul_radialDeriv_sq {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ tsupport u) (a : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ‖x‖ ^ a * (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2) volume := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
      ‖x‖ ^ a * (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have hu_near : u =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp h0
      have hdf : fderiv ℝ u =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] (0 : _) := by
        filter_upwards [hu_near.fderiv (𝕜 := ℝ)] with y hy
        simpa using hy
      have hzero : (fun x : EuclideanSpace ℝ (Fin d) =>
          ‖x‖ ^ a * (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hdf] with y hy
        simp [hy]
      exact (continuousAt_const (x := (0 : EuclideanSpace ℝ (Fin d)))
        (y := (0 : ℝ))).congr_of_eventuallyEq hzero
    · have hdir : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖⁻¹ • y) x := by
        have hinv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖⁻¹) x :=
          (continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hx)
        exact hinv.smul continuousAt_id
      have hval : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ u y (‖y‖⁻¹ • y)) x :=
        ((hu.continuous_fderiv one_ne_zero).continuousAt).clm_apply hdir
      exact ((TauCeti.contDiffAt_norm_rpow_of_ne (n := 1) a hx).continuousAt).mul (hval.pow 2)
  have hsupp : tsupport (fun x : EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ u x (‖x‖⁻¹ • x)) ⊆ tsupport (fderiv ℝ u) :=
    closure_mono fun x hx => by
      intro hzero
      apply hx
      simp [hzero]
  have hcsg : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ u x (‖x‖⁻¹ • x)) :=
    (hc.fderiv (𝕜 := ℝ)).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) =>
      ‖x‖ ^ a * (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2) :=
    (hcsg.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_left
  exact hcont.integrable_of_hasCompactSupport hcs

/-- **§5.1, Hardy's inequality** for `p = 2` on `ℝ^d ∖ {0}`: for `u` of class `C¹` with
compact support away from `0` and `2(γ - 1) + d ≠ 0`,
`∫ |x|^{2(γ-1)} u² ≤ (2/|2(γ-1)+d|)² ∫ |x|^{2γ} (∂_r u)²`, where
`∂_r u(x) = D u(x)(‖x‖⁻¹ x)`. -/
theorem kondratiev_hardy {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ tsupport u) {γ : ℝ}
    (hγ : 2 * (γ - 1) + d ≠ 0) :
    ∫ x, ‖x‖ ^ (2 * (γ - 1)) * u x ^ 2 ≤
      (2 / |2 * (γ - 1) + d|) ^ 2 *
        ∫ x, ‖x‖ ^ (2 * γ) * (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hγ' : 2 * γ - 2 + (Module.finrank ℝ E : ℝ) ≠ 0 := by
    rw [hfin]
    intro hzero
    apply hγ
    linarith
  have hEN := kondratiev_hardy_enorm (E := E) (μ := volume) (u := u) hu hc h0 hγ'
  have hintL : Integrable (fun x : E => ‖x‖ ^ (2 * (γ - 1)) * u x ^ 2) volume :=
    integrable_weight_mul_sq hu hc h0 _
  have hintR : Integrable (fun x : E => ‖x‖ ^ (2 * γ) *
      (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2) volume :=
    integrable_weight_mul_radialDeriv_sq hu hc h0 _
  have hL_eq : ENNReal.ofReal (∫ x : E, ‖x‖ ^ (2 * (γ - 1)) * u x ^ 2) =
      ∫⁻ x : E, ‖u x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (2 * γ - 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintL (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    have hpow : ‖x‖ ^ (2 * (γ - 1)) = ‖x‖ ^ (2 * γ - 2) := by
      congr 1; ring
    rw [hpow, ENNReal.rpow_two, Real.enorm_sq_eq_ofReal_sq,
      mul_comm (ENNReal.ofReal (u x ^ 2)) (ENNReal.ofReal (‖x‖ ^ (2 * γ - 2))),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) _)]
  have hR_eq : ENNReal.ofReal (∫ x : E, ‖x‖ ^ (2 * γ) *
      (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2) =
      ∫⁻ x : E, ‖fderiv ℝ u x (‖x‖⁻¹ • x)‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal (‖x‖ ^ (2 * γ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintR (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, Real.enorm_sq_eq_ofReal_sq,
      mul_comm (ENNReal.ofReal ((fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2))
        (ENNReal.ofReal (‖x‖ ^ (2 * γ))),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) _)]
  rw [← hL_eq, ← hR_eq] at hEN
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at hEN
  have hnonneg : 0 ≤ (2 / |2 * γ - 2 + (Module.finrank ℝ E : ℝ)|) ^ 2 *
      ∫ x : E, ‖x‖ ^ (2 * γ) * (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x => by positivity)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hEN
  simpa [hfin, show 2 * (γ - 1) = 2 * γ - 2 by ring,
    show 2 * (γ - 1) + (d : ℝ) = 2 * γ - 2 + (Module.finrank ℝ E : ℝ) by
      rw [hfin]; ring] using hreal

end TauCeti.PDE

