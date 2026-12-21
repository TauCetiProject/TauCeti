/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# The area measure of a conformal metric along a conformal band chart

Let `Φ` be a conformal band chart of a domain `U` of the plane (`TauCeti.ConformalBandChart`), with
chart `φ` from the cylinder, conformal scale `r` and band coordinates `ψ`, and let `ρ` be a
conformal weight on `U`, the conformal factor of the metric `ρ (ds² + dt²)`. The `W^{1,p}` spaces
of the metric (`TauCeti.ConformalSobolev.W1p`) and the targets `Lᵖ(U, ρ ds dt)` of first-order
operators on them are formed with the area measure `ρ ds dt`
(`TauCeti.ConformalSobolev.areaMeasure`). This file reads that measure in the chart.

* **Change of variables.** The Jacobian of `φ` is `r²`, so the area measure pulls back along the
  chart to the measure `ρ(φ ζ) r(ζ)² dζ` on the strip `ℝ × [0, 1]`
  (`TauCeti.ConformalBandChart.lintegral_areaMeasure_eq`). The factor `ρ(φ ζ) r(ζ)²` compares the
  metric `ρ (ds² + dt²)` with the flat cylindrical metric of the chart; for the cylindrical weight
  of a surface with cylindrical ends it is bounded above and below on each end. Where it is at
  most `b`, the part of `U` whose band coordinates lie in a set `N` of the strip has area at most
  `b` times the measure of `N` (`TauCeti.ConformalBandChart.areaMeasure_preimage_bandCoord_le`).
* **Functions supported on a region of the end.** The value `F(w)` of a Floer operator on `U` is
  related to its reading in the chart by `r(ζ) F(w)(φ ζ) = h(ζ)` for a function `h` of the strip,
  and its pointwise norm in the metric is that of `ρ^(-1/2) F(w)`. If `F(w)` is `r⁻¹ h` read in the
  band coordinates, with `h` supported in `N`, bounded there by `c`, and `r √ρ ≥ a > 0` on the
  image of `N`, then `ρ^(-1/2) F(w)` is bounded by `c / a` on the part of `U` over `N` and vanishes
  off it. Hence for every exponent `p` it lies in `Lᵖ(U, ρ ds dt)` with
  `‖ρ^(-1/2) F(w)‖_p ≤ (b |N|)^(1 / p) (c / a)`
  (`TauCeti.ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`),
  where `|N|` is the measure of `N` in the strip. This is the form in which the pre-gluing error of
  a Floer solution glued to a cylinder at an end enters the Newton iteration on `W^{1,p}` of the
  metric: there `N` is the neck of the pre-gluing, of measure `2`, and `c` is exponentially small
  in the neck length.
* **Functions supported on a window, for `p ≥ 2`.** Let `g` vanish at the points of `U` whose band
  coordinates lie outside the window `[a, b]`, and let `r ‖g ∘ φ‖ ≤ c` and `r² ρ ∘ φ ≥ m > 0` on
  the window. Then for `2 ≤ p < ∞` the function `ρ^(-1/2) g` lies in `Lᵖ(U, ρ ds dt)` with norm at
  most `((b - a) m ^ (1 - p / 2)) ^ (1 / p) c`
  (`TauCeti.ConformalBandChart.memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le`). Indeed, read in
  the chart, `‖ρ^(-1/2) g‖ᵖ` times the area factor `x = r² ρ` is `x ^ (1 - p / 2) (r ‖g‖) ^ p`,
  and `x ^ (1 - p / 2) ≤ m ^ (1 - p / 2)` for `p ≥ 2`, so only a lower bound on the area factor is
  needed.

## Main results

* `TauCeti.ConformalBandChart.lintegral_areaMeasure_eq`: the change of variables formula for the
  area measure.
* `TauCeti.ConformalBandChart.areaMeasure_preimage_bandCoord_le`: the area of the part of `U`
  over a set of the strip.
* `TauCeti.ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`: the
  `Lᵖ(U, ρ ds dt)` bound of a function read from a bounded function on a set of the strip.
* `memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck`: the same bound,
  as a real number, when the set is the neck `[R - 1, R + 1] × [0, 1]` of the strip.
* `TauCeti.ConformalBandChart.memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le`: the
  `Lᵖ(U, ρ ds dt)` bound, `2 ≤ p < ∞`, of a function supported on a window of the band, from a
  lower bound on the area factor.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped ENNReal

namespace TauCeti.ConformalBandChart

open ConformalSobolev StripSobolev

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ}

/-- **Change of variables for the area measure along a conformal band chart.** The integral of a
function over `U` for the area measure `ρ ds dt` of a conformal metric is the integral over the
strip `ℝ × [0, 1]` of the function read in the chart `φ`, times `ρ(φ ζ) r(ζ)²`, the weight times
the Jacobian `r²` of `φ`. -/
theorem lintegral_areaMeasure_eq (hρ : AEMeasurable ρ (volume.restrict U))
    (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z, G z ∂areaMeasure U ρ =
      ∫⁻ ζ, ENNReal.ofReal (ρ (Φ.chart ζ) * Φ.scale ζ ^ 2) * G (Φ.chart ζ) ∂stripMeasure := by
  rw [areaMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (f := fun z ↦ ENNReal.ofReal (ρ z)) (ENNReal.measurable_ofReal.comp_aemeasurable hρ)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    Φ.lintegral_eq]
  refine lintegral_congr fun ζ ↦ ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul' (sq_nonneg _)]
  ring

/-- **The area over a set of the strip.** If `ρ(φ ζ) r(ζ)² ≤ b` on a measurable set `N` of the
strip, then the part of `U` whose band coordinates lie in `N` has area at most `b` times the
measure of `N` in the strip. -/
theorem areaMeasure_preimage_bandCoord_le (hρ : AEMeasurable ρ (volume.restrict U))
    {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) {b : ℝ}
    (hb : ∀ ζ ∈ N, ρ (Φ.chart ζ) * Φ.scale ζ ^ 2 ≤ b) :
    areaMeasure U ρ (Φ.bandCoord ⁻¹' N) ≤ ENNReal.ofReal b * stripMeasure N := by
  rw [← lintegral_indicator_one (Φ.measurable_bandCoord hN), Φ.lintegral_areaMeasure_eq hρ,
    ← lintegral_indicator_one hN, ← lintegral_const_mul _ (measurable_one.indicator hN)]
  refine lintegral_mono_ae ?_
  rw [stripMeasure_eq_restrict_univ_prod_Ico]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)] with ζ hζ
  -- On the band, the band coordinates of `φ ζ` are `ζ`.
  by_cases hζN : ζ ∈ N
  · rw [indicator_of_mem (show Φ.chart ζ ∈ Φ.bandCoord ⁻¹' N by
      rwa [mem_preimage, Φ.bandCoord_chart hζ.2]), indicator_of_mem hζN]
    simpa using ENNReal.ofReal_le_ofReal (hb ζ hζN)
  · rw [indicator_of_notMem (show Φ.chart ζ ∉ Φ.bandCoord ⁻¹' N by
      rwa [mem_preimage, Φ.bandCoord_chart hζ.2]), mul_zero]
    exact zero_le

/-- Read along the chart, almost every point of the strip lands where the weight is positive. -/
theorem ae_pos_comp_chart (hρ : IsWeight U ρ) : ∀ᵐ ζ ∂stripMeasure, 0 < ρ (Φ.chart ζ) :=
  Φ.quasiMeasurePreserving_chart.ae ((ae_restrict_mem hρ.isOpen.measurableSet).mono hρ.pos)

/-- The chart is quasi-measure-preserving from the strip to `U` with its area measure. -/
theorem quasiMeasurePreserving_chart_areaMeasure (hρ : IsWeight U ρ) :
    QuasiMeasurePreserving Φ.chart stripMeasure (areaMeasure U ρ) :=
  Φ.quasiMeasurePreserving_chart.mono_right hρ.volume_restrict_absolutelyContinuous

/-- The conformal factor `r √ρ` of the metric `ρ (ds² + dt²)` read in the chart is almost
everywhere measurable on the strip. -/
theorem aemeasurable_scale_mul_sqrt_comp_chart (hρ : IsWeight U ρ) :
    AEMeasurable (fun ζ ↦ Φ.scale ζ * √(ρ (Φ.chart ζ))) stripMeasure :=
  Φ.continuous_scale.measurable.aemeasurable.mul (Real.continuous_sqrt.measurable.comp_aemeasurable
    ((hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet).comp_quasiMeasurePreserving
      Φ.quasiMeasurePreserving_chart))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The pointwise bound in the metric.** If `g` is `r⁻¹ 1_N h` read in the band coordinates,
with `‖h‖ ≤ c` and `a ≤ r √(ρ ∘ φ)` on `N`, then almost everywhere `ρ^(-1/2) g` vanishes off the
part of `U` over `N` and has norm at most `c / a`. -/
private theorem ae_inv_sqrt_smul_eq_zero_and_norm_le {N : Set (ℝ × ℝ)} {a c : ℝ} (ha : 0 < a)
    (hc : 0 ≤ c) (hρa : ∀ ζ ∈ N, a ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) {h : ℝ × ℝ → W}
    (hhc : ∀ ζ ∈ N, ‖h ζ‖ ≤ c) {g : ℝ × ℝ → W}
    (hg : g =ᵐ[volume.restrict U] fun z ↦
      (Φ.scale (Φ.bandCoord z))⁻¹ • N.indicator h (Φ.bandCoord z)) :
    ∀ᵐ z ∂(volume.restrict U), (z ∉ Φ.bandCoord ⁻¹' N → (√(ρ z))⁻¹ • g z = 0) ∧
      ‖(√(ρ z))⁻¹ • g z‖ ≤ c / a := by
  filter_upwards [hg, Φ.ae_ne_center] with z hz hzc
  rw [hz]
  by_cases hzN : Φ.bandCoord z ∈ N
  · refine ⟨fun hz' ↦ (hz' hzN).elim, ?_⟩
    rw [indicator_of_mem hzN, smul_smul, norm_smul, norm_mul, norm_inv, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Φ.scale_pos _).le]
    -- The point is `φ(ψ z)`, so `r(ψ z) √ρ(z) ≥ a`.
    have hra : a ≤ Φ.scale (Φ.bandCoord z) * √(ρ z) := by
      simpa only [Φ.chart_bandCoord hzc] using hρa _ hzN
    calc (√(ρ z))⁻¹ * (Φ.scale (Φ.bandCoord z))⁻¹ * ‖h (Φ.bandCoord z)‖
        = ‖h (Φ.bandCoord z)‖ / (Φ.scale (Φ.bandCoord z) * √(ρ z)) := by
          rw [div_eq_inv_mul, mul_inv, mul_comm (Φ.scale _)⁻¹]
      _ ≤ c / a := div_le_div₀ hc (hhc _ hzN) ha hra
  · rw [indicator_of_notMem hzN, smul_zero, smul_zero, norm_zero]
    exact ⟨fun _ ↦ rfl, div_nonneg hc ha.le⟩

/-- **Functions read from a bounded function on a set of the strip lie in `Lᵖ` of the metric.**
Let `ρ` be a weight on `U`, `N` a measurable set of the strip of finite measure, and `h` a
function of the strip, almost everywhere strongly measurable on `N` and bounded by `c` there.
Suppose that `a ≤ r(ζ) √ρ(φ ζ)` and `ρ(φ ζ) r(ζ)² ≤ b` for `ζ ∈ N`, with `a > 0`. If `g` is almost
everywhere `r⁻¹ 1_N h` read in the band coordinates `ψ`, then for every exponent `p` the function
`ρ^(-1/2) g` lies in `Lᵖ(U, ρ ds dt)`, with `‖ρ^(-1/2) g‖_p ≤ (b |N|)^(1 / p) (c / a)`. -/
theorem memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator
    (hρ : AEMeasurable ρ (volume.restrict U)) {N : Set (ℝ × ℝ)} (hN : MeasurableSet N)
    (hNf : stripMeasure N ≠ ∞) {a b c : ℝ} (ha : 0 < a)
    (hρa : ∀ ζ ∈ N, a ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρb : ∀ ζ ∈ N, ρ (Φ.chart ζ) * Φ.scale ζ ^ 2 ≤ b) {h : ℝ × ℝ → W}
    (hh : AEStronglyMeasurable h (stripMeasure.restrict N)) (hhc : ∀ ζ ∈ N, ‖h ζ‖ ≤ c)
    {g : ℝ × ℝ → W}
    (hg : g =ᵐ[volume.restrict U] fun z ↦
      (Φ.scale (Φ.bandCoord z))⁻¹ • N.indicator h (Φ.bandCoord z))
    (p : ℝ≥0∞) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ) ∧
      eLpNorm (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ) ≤
        (ENNReal.ofReal b * stripMeasure N) ^ p.toReal⁻¹ * ENNReal.ofReal (c / a) := by
  have hac : areaMeasure U ρ ≪ volume.restrict U := areaMeasure_absolutelyContinuous
  -- The function is measurable: `g` is read from `1_N h` along the band coordinates.
  have hgm : AEStronglyMeasurable g (volume.restrict U) :=
    ((Φ.continuous_scale.measurable.comp Φ.measurable_bandCoord).inv.aestronglyMeasurable.smul
      (((aestronglyMeasurable_indicator_iff hN).2 hh).comp_quasiMeasurePreserving
        Φ.quasiMeasurePreserving_bandCoord)).congr hg.symm
  have hfm : AEStronglyMeasurable (fun z ↦ (√(ρ z))⁻¹ • g z) (areaMeasure U ρ) :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable hρ).inv.aestronglyMeasurable.smul
      hgm).mono_ac hac
  have hle : eLpNorm (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ) ≤
      (ENNReal.ofReal b * stripMeasure N) ^ p.toReal⁻¹ * ENNReal.ofReal (c / a) := by
    rcases N.eq_empty_or_nonempty with rfl | ⟨ζ₀, hζ₀⟩
    · -- For `N = ∅` the function vanishes almost everywhere.
      have h0 : (fun z ↦ (√(ρ z))⁻¹ • g z) =ᵐ[areaMeasure U ρ] 0 :=
        hac.ae_le (hg.mono fun z hz ↦ by simp [hz])
      rw [eLpNorm_congr_ae h0, eLpNorm_zero]
      exact zero_le
    have hpt : ∀ᵐ z ∂areaMeasure U ρ, (z ∉ Φ.bandCoord ⁻¹' N → (√(ρ z))⁻¹ • g z = 0) ∧
        ‖(√(ρ z))⁻¹ • g z‖ ≤ c / a := hac.ae_le (Φ.ae_inv_sqrt_smul_eq_zero_and_norm_le ha
      ((norm_nonneg _).trans (hhc ζ₀ hζ₀)) hρa hhc hg)
    refine (eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero hfm (hpt.mono fun _ h ↦ h.1)
      (hpt.mono fun _ h ↦ h.2)).trans ?_
    gcongr
    exact Φ.areaMeasure_preimage_bandCoord_le hρ hN hρb
  refine ⟨?_, hle⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · -- `L⁰` asks for a support of finite measure: the function vanishes off `ψ⁻¹ N`.
    refine memLp_zero_iff.2 ⟨hfm, (measure_mono_ae ?_).trans_lt
      ((Φ.areaMeasure_preimage_bandCoord_le hρ hN hρb).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNf.lt_top))⟩
    filter_upwards [hac.ae_le hg] with z hz hzs
    by_contra hzN
    have hzN : Φ.bandCoord z ∉ N := hzN
    exact hzs (by simp [hz, hzN])
  refine (memLp_iff_eLpNorm_of_ne_zero hp0).2 (hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_) ENNReal.ofReal_lt_top))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNf

/-- **Functions read from a bounded function on a neck lie in `Lᵖ` of the metric.** The case of
`memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator` where `N` is the neck
`[R - 1, R + 1] × [0, 1]` of the strip, of measure `2`, as the pre-gluing error of a Floer solution
glued to a cylinder at an end is supported. Suppose that `a ≤ r(ζ) √ρ(φ ζ)` and
`ρ(φ ζ) r(ζ)² ≤ b` on the neck, with `a > 0`, and that `h` is bounded by `c` there. If `g` is
almost everywhere `r⁻¹ 1_N h` read in the band coordinates `ψ`, then for every exponent `p` the
function `ρ^(-1/2) g` lies in `Lᵖ(U, ρ ds dt)`, with `‖ρ^(-1/2) g‖_p ≤ (2b)^(1 / p) (c / a)`. -/
theorem memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck
    (hρ : AEMeasurable ρ (volume.restrict U)) {R a b c : ℝ} (ha : 0 < a)
    (hρa : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1, a ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρb : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1, ρ (Φ.chart ζ) * Φ.scale ζ ^ 2 ≤ b)
    {h : ℝ × ℝ → W}
    (hh : AEStronglyMeasurable h (stripMeasure.restrict (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1)))
    (hhc : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1, ‖h ζ‖ ≤ c) {g : ℝ × ℝ → W}
    (hg : g =ᵐ[volume.restrict U] fun z ↦
      (Φ.scale (Φ.bandCoord z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator h (Φ.bandCoord z))
    (p : ℝ≥0∞) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ) ∧
      (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ)).toReal ≤
        (2 * b) ^ p.toReal⁻¹ * (c / a) := by
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN2 : stripMeasure N = ENNReal.ofReal 2 := by
    rw [stripMeasure_Icc_prod_Icc]
    ring_nf
  have hζ₀ : (R, (0 : ℝ)) ∈ N := ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩
  have hc : 0 ≤ c := (norm_nonneg _).trans (hhc _ hζ₀)
  -- At a point of the neck `r √ρ ≥ a > 0`, so `ρ > 0` there and `b ≥ ρ r² ≥ 0`.
  have hb : 0 ≤ b := by
    have h0 := ha.trans_le (hρa _ hζ₀)
    have hρ0 : 0 < ρ (Φ.chart (R, 0)) :=
      Real.sqrt_pos.1 ((pos_iff_pos_of_mul_pos h0).1 (Φ.scale_pos _))
    exact (mul_nonneg hρ0.le (sq_nonneg _)).trans (hρb _ hζ₀)
  obtain ⟨h₁, h₂⟩ := Φ.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator hρ
    (measurableSet_Icc.prod measurableSet_Icc) (by rw [hN2]; exact ENNReal.ofReal_ne_top) ha
    hρa hρb hh hhc hg p
  have hK : 0 ≤ (2 * b) ^ p.toReal⁻¹ := Real.rpow_nonneg (by positivity) _
  refine ⟨h₁, ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK (div_nonneg hc ha.le))
    (h₂.trans_eq ?_)⟩
  rw [hN2, ← ENNReal.ofReal_mul hb, mul_comm b 2,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul hK]

/-- The pointwise bound behind `memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le`: for an area factor
`x = s² r ≥ m > 0`, `s y ≤ c` and `q ≥ 2`, the integrand `x ((√r)⁻¹ y) ^ q` is at most
`m ^ (1 - q / 2) c ^ q`, since it is `x ^ (1 - q / 2) (s y) ^ q`. -/
private theorem mul_inv_sqrt_mul_rpow_le {s r y c m q : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hmx : m ≤ s ^ 2 * r) (hy : 0 ≤ y) (hyc : s * y ≤ c) (hq : 2 ≤ q) :
    s ^ 2 * r * ((√r)⁻¹ * y) ^ q ≤ m ^ (1 - q / 2) * c ^ q := by
  set x := s ^ 2 * r
  have hx : 0 < x := hm.trans_le hmx
  have hsx : √x = s * √r := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hsr : 0 < √r := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg r) fun h ↦ ?_
    rw [← h, mul_zero, Real.sqrt_eq_zero'] at hsx
    linarith
  -- `(√r)⁻¹ y = (s y) (√x)⁻¹`, so the integrand is `x ^ (1 - q / 2) (s y) ^ q`.
  have hrw : (√r)⁻¹ * y = s * y * (√x)⁻¹ := by
    rw [hsx]
    field_simp
  have hpow : x * ((√x)⁻¹) ^ q = x ^ (1 - q / 2) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_mul hx.le,
      ← Real.rpow_neg hx.le, sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
    ring_nf
  rw [hrw, Real.mul_rpow (by positivity) (by positivity), mul_left_comm, hpow, mul_comm]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hm hmx (by linarith))
    (Real.rpow_le_rpow (by positivity) hyc (by linarith)) (by positivity) (by positivity)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The integral behind `memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le`: read in the chart, the
integrand `‖ρ^(-1/2) g‖^q` times the area factor is at most `m ^ (1 - q / 2) c ^ q` on the window
`[a, b] × [0, 1)` and vanishes off it, so its integral is at most
`m ^ (1 - q / 2) c ^ q (b - a)`. -/
private theorem lintegral_enorm_inv_sqrt_smul_rpow_le (hρ : AEMeasurable ρ (volume.restrict U))
    {q : ℝ} (hq : 2 ≤ q) {g : ℝ × ℝ → W} {a b c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hg0 : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 ∉ Icc a b → g z = 0)
    (hgc : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, Φ.scale ζ * ‖g (Φ.chart ζ)‖ ≤ c)
    (hρm : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, m ≤ Φ.scale ζ ^ 2 * ρ (Φ.chart ζ)) :
    ∫⁻ z, ‖(√(ρ z))⁻¹ • g z‖ₑ ^ q ∂areaMeasure U ρ ≤
      ENNReal.ofReal (m ^ (1 - q / 2) * c ^ q * (b - a)) := by
  set N := Icc a b ×ˢ Ico (0 : ℝ) 1
  have hq0 : 0 < q := by linarith
  have hband : ∀ᵐ ζ ∂stripMeasure, ζ ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 := by
    rw [stripMeasure_eq_restrict_univ_prod_Ico]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)
  rw [Φ.lintegral_areaMeasure_eq hρ]
  calc _ ≤ ∫⁻ ζ, N.indicator (fun _ ↦ ENNReal.ofReal (m ^ (1 - q / 2) * c ^ q)) ζ
        ∂stripMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hband, Φ.quasiMeasurePreserving_chart.ae hg0] with ζ hζ hζ0
        rw [Φ.bandCoord_chart hζ.2] at hζ0
        by_cases hζN : ζ ∈ N
        · rw [mul_comm (ρ _), indicator_of_mem hζN, ← ofReal_norm, norm_smul, norm_inv,
            Real.norm_of_nonneg (Real.sqrt_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
            ← ENNReal.ofReal_mul (hm.le.trans (hρm ζ hζN))]
          exact ENNReal.ofReal_le_ofReal (mul_inv_sqrt_mul_rpow_le (Φ.scale_pos ζ) hm
            (hρm ζ hζN) (norm_nonneg _) (hgc ζ hζN) hq)
        · rw [hζ0 fun h ↦ hζN ⟨h, hζ.2⟩, smul_zero, eNorm_zero,
            ENNReal.zero_rpow_of_pos hq0, mul_zero]
          exact bot_le
    _ = ENNReal.ofReal (m ^ (1 - q / 2) * c ^ q) * stripMeasure N :=
        lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Ico) _
    _ ≤ ENNReal.ofReal (m ^ (1 - q / 2) * c ^ q) * ENNReal.ofReal (b - a) := by
        gcongr
        refine (Measure.restrict_apply_le _ _).trans_eq ?_
        simp [N, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico]
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- **The `Lᵖ` norm in the area measure of a function supported on a window of the band.** Let
`g` vanish at almost every point of `U` whose band coordinates lie outside the window `[a, b]`,
with `a ≤ b`. On the window, read in the chart `φ`, let `r ‖g ∘ φ‖ ≤ c` and let the area factor
`r² ρ ∘ φ` be at least `m > 0`. Then for `2 ≤ p < ∞`, `ρ^(-1/2) g` lies in `Lᵖ(U, ρ ds dt)` and its
norm is at most `((b - a) m ^ (1 - p / 2)) ^ (1 / p) c`. -/
theorem memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le (hρ : AEMeasurable ρ (volume.restrict U))
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) {g : ℝ × ℝ → W}
    (hg : AEStronglyMeasurable g (volume.restrict U)) {a b c m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hg0 : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 ∉ Icc a b → g z = 0)
    (hgc : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, Φ.scale ζ * ‖g (Φ.chart ζ)‖ ≤ c)
    (hρm : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, m ≤ Φ.scale ζ ^ 2 * ρ (Φ.chart ζ)) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ) ∧
      (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ)).toReal ≤
        ((b - a) * m ^ (1 - p.toReal / 2)) ^ p.toReal⁻¹ * c := by
  set q := p.toReal
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  have hq0 : 0 < q := ENNReal.toReal_pos hp0 hp'
  have hq2 : 2 ≤ q := by simpa using ENNReal.toReal_mono hp' hp
  have hc : 0 ≤ c := (mul_nonneg (Φ.scale_pos _).le (norm_nonneg _)).trans
    (hgc (a, 0) ⟨⟨le_rfl, hab⟩, le_rfl, zero_lt_one⟩)
  have hfm : AEStronglyMeasurable (fun z ↦ (√(ρ z))⁻¹ • g z) (areaMeasure U ρ) :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable hρ).inv.aestronglyMeasurable.smul
      hg).mono_ac (areaMeasure_def (U := U) (ρ := ρ) ▸ withDensity_absolutelyContinuous _ _)
  have hbm : 0 ≤ (b - a) * m ^ (1 - q / 2) := mul_nonneg (by linarith) (by positivity)
  have hL : 0 ≤ ((b - a) * m ^ (1 - q / 2)) ^ q⁻¹ * c := by positivity
  -- The `q`-th power of the claimed bound is the bound of the integral.
  have hLq : (((b - a) * m ^ (1 - q / 2)) ^ q⁻¹ * c) ^ q = m ^ (1 - q / 2) * c ^ q * (b - a) := by
    rw [Real.mul_rpow (by positivity) hc, ← Real.rpow_mul hbm, inv_mul_cancel₀ hq0.ne',
      Real.rpow_one]
    ring
  have hle : eLpNorm (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ) ≤
      ENNReal.ofReal (((b - a) * m ^ (1 - q / 2)) ^ q⁻¹ * c) := by
    refine eLpNorm_le_of_lintegral_rpow_le hp0 hp' hfm
      ((Φ.lintegral_enorm_inv_sqrt_smul_rpow_le hρ hq2 hc hm hg0 hgc hρm).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg hL hq0.le, hLq]
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp0).2 (hle.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal hL hle⟩

end TauCeti.ConformalBandChart
