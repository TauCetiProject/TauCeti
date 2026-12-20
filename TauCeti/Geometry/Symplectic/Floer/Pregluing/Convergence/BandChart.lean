/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt

/-!
# Orthonormal jets near a broken configuration, along a conformal band chart

Let `U` be an open subset of the plane with a conformal weight `ρ`, and let `Φ` be a conformal band
chart of `U` (`TauCeti.ConformalBandChart`), such as the chart of a cylindrical end of a punctured
sphere. A sequence of maps `w_k` converging to a configuration broken along the end of `Φ` is
compared with maps `g_k` built from the limit. The gluing theorems need the orthonormal jets of
`w_k - g_k` to tend to zero in `Lᵖ(U, ρ ds dt)`. This file proves this on the part `E` of `U` read
in `Φ` beyond a height `T₀`, in two situations:

* **An end that does not break**
  (`TauCeti.ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq`). The
  maps `g_k` agree with the limit `u` near every point of `E`, and read in `Φ` both `w_k` and `u`
  converge exponentially in `C¹` to the same loop `y`, with constants independent of `k`.
* **The glued end** (`TauCeti.ConformalBandChart.`
  `tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_chart_eq_preglue`).
  Read in `Φ`, `g_k` is the pre-glued cylinder `TauCeti.Floer.preglue x (u ∘ Φ) v R_k` translated
  by `R_k`, for a cylinder `v` breaking off at the loop `x`, and `w_k` is exponentially close to
  the stationary cylinders over `x` on the neck and over the far orbit of `v` beyond it.

In both cases the jets read in `Φ` tend to zero in `Lᵖ` of the strip
(`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub`,
`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue`), and when the conformal factor `r √ρ`
read in `Φ` lies between `1` and `M` beyond `T₀`, the `Lᵖ(U)` norm on `E` of an orthonormal jet is
at most `M (M + 2)` times the `Lᵖ` norm on the strip of the jet read in `Φ`
(`TauCeti.ConformalBandChart.eLpNorm_indicator_orthonormalJet_le`). The end steps of the
statements for the pair of pants, the input-exchange family and the PSS planes are the cases of the
positive end chart, the recentred output end chart and the end lift, for instance
`TauCeti.Floer.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_positiveEndChart`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of punctured spheres.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.StripSobolev TauCeti.Floer
open TauCeti.ConformalSobolev (IsWeight orthonormalJet areaMeasure)
open scoped ENNReal

namespace TauCeti.ConformalBandChart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (ℝ × ℝ)}
  (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ} {E : Set (ℝ × ℝ)} {T₀ M : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ι : Type*} {l : Filter ι} {u : ℝ × ℝ → V} {w g : ι → ℝ × ℝ → V}

/-- Beyond the height `T₀`, the part of `U` read in the chart has orthonormal jets bounded by the
jets read in the chart: the form of `TauCeti.ConformalBandChart.eLpNorm_indicator_orthonormalJet_le`
used for the differences `w_k - g_k`, as soon as they are `C¹` on `U` and their jets read in the
chart tend to zero. -/
private theorem tendsto_eLpNorm_indicator_orthonormalJet_of_tendsto_jet (hρ : IsWeight U ρ)
    (hp : p ≠ ∞) (hEm : MeasurableSet E) (hE : ∀ ζ, Φ.chart ζ ∈ E ↔ T₀ < ζ.1)
    (hΦU : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Φ.chart ζ ∈ U)
    (hc : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) ∧ Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
    {f : ι → ℝ × ℝ → V} (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (f k) U)
    (hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet (f k ∘ Φ.chart))) p
      stripMeasure) l (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (E.indicator (orthonormalJet ρ (f k))) p (areaMeasure U ρ)) l
      (𝓝 0) := by
  have hM := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top (r := M * (M + 2))))
  rw [mul_zero] at hM
  refine tendsto_nhds_bot_mono hM ?_
  filter_upwards [hfc] with k hk
  exact Φ.eLpNorm_indicator_orthonormalJet_le hρ hp hEm hE hc
    (ConformalSobolev.aestronglyMeasurable_orthonormalJet hρ hk) fun ζ hζ ↦
      (hk.contDiffAt (hρ.isOpen.mem_nhds (hΦU ζ hζ.le))).differentiableAt one_ne_zero

/-- Maps `C¹` on `U` read in the chart are differentiable beyond the height `T₀`. -/
private theorem differentiableAt_comp_chart (hρ : IsWeight U ρ)
    (hΦU : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Φ.chart ζ ∈ U) {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U)
    (ζ : ℝ × ℝ) (hζ : T₀ < ζ.1) : DifferentiableAt ℝ (f ∘ Φ.chart) ζ :=
  ((hf.contDiffAt (hρ.isOpen.mem_nhds (hΦU ζ hζ.le))).differentiableAt one_ne_zero).comp ζ
    (Φ.differentiable_chart ζ)

/-- Read in the chart, on a window `[T₀, T] × [0, 1]` the convergence `w_k → u` in `C¹` locally
uniformly on `U` becomes uniform. -/
private theorem eventually_forall_norm_comp_chart_sub_le (hρ : IsWeight U ρ)
    (hΦU : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Φ.chart ζ ∈ U) (hu : ContDiffOn ℝ 1 u U)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) U) (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U) (T ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ ζ ∈ Icc T₀ T ×ˢ Icc (0 : ℝ) 1, ‖(w k ∘ Φ.chart) ζ - (u ∘ Φ.chart) ζ‖ +
      ‖fderiv ℝ (w k ∘ Φ.chart) ζ - fderiv ℝ (u ∘ Φ.chart) ζ‖ ≤ ε :=
  eventually_forall_norm_comp_sub_add_norm_fderiv_comp_sub_le hρ.isOpen
    (fun k ↦ (hw k).differentiableOn one_ne_zero) (hu.differentiableOn one_ne_zero)
    Φ.contDiff_chart hwu hdwu (isCompact_Icc.prod isCompact_Icc) (fun ζ hζ ↦ hΦU ζ hζ.1.1) hε

/-- **On an end that does not break, the orthonormal jets of `w_k - g_k` tend to zero.** Let `Φ`
be a conformal band chart of `U` for the weight `ρ`, and `E` a measurable set whose points read in
`Φ` are those beyond the height `T₀ ≥ 0`, where `Φ` lands in `U` and the conformal factor
`r √ρ` read in `Φ` lies between `1` and `M`. Let `w_k → u` in `C¹` locally uniformly on `U`, with
`u` and every `w_k` of class `C¹` on `U`, such that read in `Φ` both `u` and, beyond the height `T₁`
and with constants independent of `k`, the maps `w_k` converge exponentially in `C¹` to a loop `y`.
If eventually every `g_k` agrees with `u` near the points of `U` read in `Φ` beyond `T₀`, such as
maps pre-glued at another end, and the differences `w_k - g_k` are `C¹` on `U`, then for
`1 ≤ p < ∞` the `Lᵖ(U, ρ ds dt)` norms on `E` of the orthonormal jets of `w_k - g_k` tend to
zero. -/
theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq (hρ : IsWeight U ρ)
    (hp : p ≠ ∞) (hEm : MeasurableSet E) (hT₀ : 0 ≤ T₀) (hE : ∀ ζ, Φ.chart ζ ∈ E ↔ T₀ < ζ.1)
    (hΦU : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Φ.chart ζ ∈ U)
    (hc : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) ∧ Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
    {y : ℝ → V} {C κ T₁ : ℝ} (hκ : 0 < κ) (hu : ContDiffOn ℝ 1 u U)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) U) (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - g k) U)
    (hg : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → g k =ᶠ[𝓝 (Φ.chart ζ)] u)
    (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U)
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ Φ.chart) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ Φ.chart) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ C * exp (-(κ * s)))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ Φ.chart) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ Φ.chart) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm (E.indicator (orthonormalJet ρ (w k - g k))) p (areaMeasure U ρ)) l
      (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  -- Read in the chart beyond the height `T₀`, the maps `g_k` are `u`.
  have he : ∀ᶠ k in l, {ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet ((w k - g k) ∘ Φ.chart)) =
      {ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet ((w k ∘ Φ.chart) - u ∘ Φ.chart)) := by
    filter_upwards [hg] with k hk
    refine indicator_congr fun ζ hζ ↦ ?_
    have h : (w k - g k) ∘ Φ.chart =ᶠ[𝓝 ζ] (w k ∘ Φ.chart) - u ∘ Φ.chart :=
      (EventuallyEq.refl (𝓝 ζ) (w k ∘ Φ.chart)).sub
        ((hk ζ hζ).comp_tendsto Φ.continuous_chart.continuousAt)
    rw [jet_apply, jet_apply, h.eq_of_nhds, h.fderiv_eq]
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet ((w k - g k) ∘ Φ.chart))) stripMeasure :=
    hfc.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (hk.comp Φ.contDiff_chart.contDiffOn fun ζ hζ ↦ hΦU ζ (le_of_lt hζ))
  have hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet ((w k - g k) ∘ Φ.chart))) p stripMeasure) l (𝓝 0) :=
    (tendsto_eLpNorm_indicator_jet_sub p hp₀ hκ hT₀ (Φ.differentiableAt_comp_chart hρ hΦU hu)
      (fun k ↦ Φ.differentiableAt_comp_chart hρ hΦU (hw k))
      (hfφ.congr (he.mono fun k hk ↦ by rw [hk]))
      (fun T ε hε ↦ Φ.eventually_forall_norm_comp_chart_sub_le hρ hΦU hu hw hwu hdwu T ε hε)
      huy hwy).congr' (he.mono fun k hk ↦ by simp only [hk])
  exact Φ.tendsto_eLpNorm_indicator_orthonormalJet_of_tendsto_jet hρ hp hEm hE hΦU hc hfc hlim

/-- **On the glued end, the orthonormal jets of `w_k - g_k` tend to zero.** Let `Φ` be a conformal
band chart of `U` for the weight `ρ`, and `E` a measurable set whose points read in `Φ` are those
beyond the height `T₀ ≥ 0`, where `Φ` lands in `U` and the conformal factor `r √ρ` read in `Φ`
lies between `1` and `M`. Let `u` be a map `C¹` on `U` converging exponentially in `C¹`, read in
`Φ`, to the loop `x`, and `v` a `C¹` cylinder converging exponentially to `x` as `s → -∞` and to a
loop `x₊` as `s → ∞`. Let `w_k` be maps `C¹` on `U` and `R_k → ∞` gluing parameters such that

* `w_k → u` in `C¹` locally uniformly on `U`, and read in `Φ`, the translates
  `w_k(Φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* read in `Φ`, `w_k` is within `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` for
  `|s - R_k| ≤ R_k - T₁`, and within `C e^{-κ (s - 2R_k)}` of that over `x₊` for
  `s ≥ 2R_k + T₁`,

in `C¹` and with constants independent of `k`. If the differences `w_k - g_k` are eventually `C¹`
on `U` and `g_k` read in `Φ` is the pre-glued cylinder `ζ ↦ preglue x (u ∘ Φ) v R_k (ζ - (R_k, 0))`,
then for `1 ≤ p < ∞` the `Lᵖ(U, ρ ds dt)` norms on `E` of the orthonormal jets of `w_k - g_k` tend
to zero. -/
theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_chart_eq_preglue (hρ : IsWeight U ρ)
    (hp : p ≠ ∞) (hEm : MeasurableSet E) (hT₀ : 0 ≤ T₀) (hE : ∀ ζ, Φ.chart ζ ∈ E ↔ T₀ < ζ.1)
    (hΦU : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Φ.chart ζ ∈ U)
    (hc : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) ∧ Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
    {x xp : ℝ → V} {v : ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} (hκ : 0 < κ)
    (hR : Tendsto R l atTop) (hx : Differentiable ℝ x) (hu : ContDiffOn ℝ 1 u U)
    (hv : Differentiable ℝ v) (hw : ∀ k, ContDiffOn ℝ 1 (w k) U)
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - g k) U)
    (hg : ∀ᶠ k in l, g k ∘ Φ.chart = fun ζ ↦ preglue x (u ∘ Φ.chart) v (R k) (ζ - (R k, 0)))
    (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U)
    (hwv : TendstoLocallyUniformly (fun k z ↦ (w k ∘ Φ.chart) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ Φ.chart) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ Φ.chart) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ Φ.chart) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ Φ.chart) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ Φ.chart) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ Φ.chart) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ Φ.chart) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k)))) :
    Tendsto (fun k ↦ eLpNorm (E.indicator (orthonormalJet ρ (w k - g k))) p (areaMeasure U ρ)) l
      (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  -- Read in the chart, the differences are `w_k` minus the translated pre-glued cylinders.
  have he : ∀ᶠ k in l, (w k - g k) ∘ Φ.chart =
      (w k ∘ Φ.chart) - fun ζ ↦ preglue x (u ∘ Φ.chart) v (R k) (ζ - (R k, 0)) :=
    hg.mono fun k hk ↦ by rw [Pi.sub_comp, hk]
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet ((w k - g k) ∘ Φ.chart))) stripMeasure :=
    hfc.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (hk.comp Φ.contDiff_chart.contDiffOn fun ζ hζ ↦ hΦU ζ (le_of_lt hζ))
  have hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet ((w k - g k) ∘ Φ.chart))) p stripMeasure) l (𝓝 0) :=
    (tendsto_eLpNorm_indicator_jet_sub_preglue p hp₀ hκ hT₀ hR hx
      (Φ.differentiableAt_comp_chart hρ hΦU hu) hv
      (fun k ↦ Φ.differentiableAt_comp_chart hρ hΦU (hw k))
      (hfφ.congr (he.mono fun k hk ↦ by rw [hk]))
      (fun T ε hε ↦ Φ.eventually_forall_norm_comp_chart_sub_le hρ hΦU hu hw hwu hdwu T ε hε)
      hwv hdwv hux hvx hvxp hwx hwxp).congr' (he.mono fun k hk ↦ by simp only [hk])
  exact Φ.tendsto_eLpNorm_indicator_orthonormalJet_of_tendsto_jet hρ hp hEm hE hΦU hc hfc hlim

end TauCeti.ConformalBandChart
