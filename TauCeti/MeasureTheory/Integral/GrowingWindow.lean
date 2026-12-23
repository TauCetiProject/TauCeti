/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Group.Indicator
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence on growing windows

Let `a i → ∞`, and let functions `f i` on the line converge almost everywhere to `g`. Suppose that
an integrable `G` dominates `f i` only on the window `|u| ≤ δ a i`. Every point lies in the window
eventually, so `‖g‖ ≤ G` almost everywhere, and dominated convergence gives

`∫ ‖1_{|u| ≤ δ a i} f i u - g(u)‖ du → 0`.

If moreover `‖f i u‖ ≤ e i` for `δ a i < |u| ≤ T a i`, with `a i * e i → 0`, then the same holds on
the wider window `|u| ≤ T a i`, since the extra piece contributes at most `2 T a i * e i`.

## Main results

* `Filter.Tendsto.ae_norm_le_of_norm_le_of_abs_le_mul`: the pointwise limit `g` is dominated by `G`.
* `Filter.Tendsto.integrable_of_norm_le_of_abs_le_mul`: the pointwise limit `g` is integrable.
* `Filter.Tendsto.tendsto_integral_norm_indicator_Icc_sub`: the integral over the central window
  tends to `0`.
* `Filter.Tendsto.tendsto_integral_norm_indicator_Ioc_sub`: the same for Lebesgue measure on the
  window `|u| ≤ T a i`, given a bound `e i` with `a i * e i → 0` outside the central window.
-/

public section

open MeasureTheory
open scoped Topology

namespace Filter.Tendsto

variable {ι E : Type*} {l : Filter ι} [NormedAddCommGroup E] {f : ι → ℝ → E} {g : ℝ → E}
  {a e : ι → ℝ} {G : ℝ → ℝ} {δ T : ℝ} {μ : Measure ℝ}

/-- Let `a i → ∞`, and let `f i u → g(u)` for almost every `u`, with `‖f i u‖ ≤ G(u)` for
`|u| ≤ δ a i`, where `δ > 0`. Then `‖g‖ ≤ G` almost everywhere. -/
theorem ae_norm_le_of_norm_le_of_abs_le_mul [l.NeBot] (ha : Tendsto a l atTop)
    (hlim : ∀ᵐ u ∂μ, Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hδ : 0 < δ)
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) : ∀ᵐ u ∂μ, ‖g u‖ ≤ G u := by
  filter_upwards [hlim] with u hu
  refine le_of_tendsto hu.norm ?_
  filter_upwards [hsmall, (ha.const_mul_atTop hδ).eventually_ge_atTop |u|] with i hi hu
  exact hi u hu

/-- Under the bounds of `Filter.Tendsto.tendsto_integral_norm_indicator_Ioc_sub`, `‖g‖ ≤ ‖G‖` almost
everywhere: for `δ > 0` because `G` dominates, and for `δ ≤ 0` because then `‖f i u‖ ≤ e i → 0` for
`u ≠ 0`. -/
private theorem ae_norm_le_norm_of_norm_le [l.NeBot] (ha : Tendsto a l atTop)
    (hlim : ∀ᵐ u, Tendsto (fun i ↦ f i u) l (𝓝 (g u)))
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) (hT : 0 < T)
    (hfar : ∀ᶠ i in l, ∀ u, δ * a i < |u| → |u| ≤ T * a i → ‖f i u‖ ≤ e i)
    (he : Tendsto (fun i ↦ a i * e i) l (𝓝 0)) : ∀ᵐ u, ‖g u‖ ≤ ‖G u‖ := by
  rcases lt_or_ge 0 δ with hδ | hδ
  · exact (ha.ae_norm_le_of_norm_le_of_abs_le_mul hlim hδ hsmall).mono fun u hu ↦
      hu.trans (Real.le_norm_self _)
  have he₀ : Tendsto e l (𝓝 0) := (he.div_atTop ha).congr' <| by
    filter_upwards [ha.eventually_ne_atTop 0] with i hi using mul_div_cancel_left₀ _ hi
  filter_upwards [hlim, Measure.ae_ne volume 0] with u hu hne
  refine (le_of_tendsto_of_tendsto hu.norm he₀ ?_).trans (norm_nonneg _)
  filter_upwards [hfar, ha.eventually_ge_atTop 0,
    (ha.const_mul_atTop hT).eventually_ge_atTop |u|] with i hi hai hui
  exact hi u ((mul_nonpos_of_nonpos_of_nonneg hδ hai).trans_lt (abs_pos.2 hne)) hui

variable [l.IsCountablyGenerated]

/-- Let `a i → ∞`, and let the functions `f i`, eventually almost everywhere strongly measurable,
converge almost everywhere to `g`, with `‖f i u‖ ≤ G(u)` for `|u| ≤ δ a i`, where `δ > 0` and `G` is
integrable. Then `g` is integrable. -/
theorem integrable_of_norm_le_of_abs_le_mul [l.NeBot] (ha : Tendsto a l atTop)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hlim : ∀ᵐ u ∂μ, Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hδ : 0 < δ) (hG : Integrable G μ)
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) : Integrable g μ :=
  hG.mono' (TauCeti.aestronglyMeasurable_of_tendsto_ae_of_eventually l hf hlim)
    (ha.ae_norm_le_of_norm_le_of_abs_le_mul hlim hδ hsmall)

/-- **Dominated convergence on the central window.** Let `a i → ∞`, and let `f i u → g(u)` for
almost every `u`, with `‖f i u‖ ≤ G(u)` for `|u| ≤ δ a i`, where `δ > 0` and `G` is integrable. Then
`∫ ‖1_{|u| ≤ δ a i} f i u - g(u)‖ dμ(u) → 0`. No measurability of the `f i` is needed. -/
theorem tendsto_integral_norm_indicator_Icc_sub (ha : Tendsto a l atTop)
    (hlim : ∀ᵐ u ∂μ, Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hδ : 0 < δ) (hG : Integrable G μ)
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) :
    Tendsto (fun i ↦ ∫ u, ‖(Set.Icc (-(δ * a i)) (δ * a i)).indicator (f i) u - g u‖ ∂μ) l
      (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hg := ha.ae_norm_le_of_norm_le_of_abs_le_mul hlim hδ hsmall
  refine tendsto_integral_zero_of_dominated_convergence (hG.norm.add hG.norm)
    (hsmall.mono fun i hi ↦ hg.mono fun u hu ↦ ?_) (hlim.mono fun u hu ↦ ?_)
  · rw [norm_norm]
    exact (TauCeti.norm_indicator_sub_le (fun hu ↦ hi u (abs_le.2 hu)) _).trans
      (add_le_add_right (hu.trans (Real.le_norm_self _)) _)
  · exact tendsto_iff_norm_sub_tendsto_zero.1 (hu.congr'
      (((ha.const_mul_atTop hδ).eventually_ge_atTop |u|).mono fun i hi ↦
        (Set.indicator_of_mem (s := Set.Icc (-(δ * a i)) (δ * a i)) (abs_le.1 hi) _).symm))

/-- For `H ≥ 0` integrable, `∫ F ≤ ∫ (F - H)⁺ + ∫ H`, also when `F` is not integrable. -/
private theorem integral_le_integral_max_sub_add {F H : ℝ → ℝ} (hH : Integrable H μ)
    (hH₀ : 0 ≤ᵐ[μ] H) : ∫ u, F u ∂μ ≤ ∫ u, max (F u - H u) 0 ∂μ + ∫ u, H u ∂μ := by
  by_cases hF : Integrable F μ
  · exact (integral_mono hF ((hF.sub hH).pos_part.add hH) fun u ↦
      sub_le_iff_le_add.1 (le_max_left _ _)).trans_eq (integral_add (hF.sub hH).pos_part hH)
  · rw [integral_undef hF]
    exact add_nonneg (integral_nonneg fun _ ↦ le_max_right _ _) (integral_nonneg_of_ae hH₀)

/-- **Dominated convergence on growing windows.** Let `a i → ∞`, and let `f i u → g(u)` for almost
every `u`. Suppose that `‖f i u‖ ≤ G(u)` for `|u| ≤ δ a i`, where `G` is integrable, and that
`‖f i u‖ ≤ e i` for `δ a i < |u| ≤ T a i`, where `T > 0` and `a i * e i → 0`. Then
`∫ ‖1_{|u| ≤ T a i} f i u - g(u)‖ du → 0`. No measurability of the `f i` is needed. -/
theorem tendsto_integral_norm_indicator_Ioc_sub (ha : Tendsto a l atTop)
    (hlim : ∀ᵐ u, Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hG : Integrable G)
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) (hT : 0 < T)
    (hfar : ∀ᶠ i in l, ∀ u, δ * a i < |u| → |u| ≤ T * a i → ‖f i u‖ ≤ e i)
    (he : Tendsto (fun i ↦ a i * e i) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ u, ‖(Set.Ioc (-(T * a i)) (T * a i)).indicator (f i) u - g u‖) l
      (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- If `T < δ`, then the window `|u| ≤ T a i` is itself central.
  wlog hδT : δ ≤ T generalizing δ
  · refine this ?_ (.of_forall fun i u h₁ h₂ ↦ absurd h₂ h₁.not_ge) le_rfl
    filter_upwards [hsmall, ha.eventually_ge_atTop 0] with i hi hai u hu
    exact hi u (hu.trans (mul_le_mul_of_nonneg_right (not_le.1 hδT).le hai))
  -- Up to the null set `{-(T * a i)}`, the integrand `F i` exceeds `E i = 1_{|u| ≤ T a i} |e i|` by
  -- at most the integrand of the central window. So `∫ (F i - E i)⁺ → 0`, and `∫ E i → 0`.
  set F : ι → ℝ → ℝ := fun i u ↦ ‖(Set.Ioc (-(T * a i)) (T * a i)).indicator (f i) u - g u‖
  set E : ι → ℝ → ℝ := fun i ↦ (Set.Ioc (-(T * a i)) (T * a i)).indicator fun _ ↦ |e i|
  have hH : ∀ᶠ i in l, ∀ u ≠ -(T * a i), ‖max (F i u - E i u) 0‖ ≤
      ‖(Set.Icc (-(δ * a i)) (δ * a i)).indicator (f i) u - g u‖ := by
    filter_upwards [hfar, ha.eventually_ge_atTop 0] with i hfar hai u hu
    have hle := mul_le_mul_of_nonneg_right hδT hai
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le (sub_le_iff_le_add.2 (TauCeti.norm_indicator_sub_le_add_indicator
      (fun h ↦ ⟨((neg_le_neg hle).trans h.1).lt_of_ne' hu, h.2.trans hle⟩) fun h h' ↦ ?_))
      (norm_nonneg _)
    exact hfar u (not_le.1 fun h ↦ h' (abs_le.1 h)) (abs_le.2 ⟨h.1.le, h.2⟩)
  have hg := ae_norm_le_norm_of_norm_le ha hlim hsmall hT hfar he
  have hHG : ∀ᶠ i in l, ∀ᵐ u, ‖max (F i u - E i u) 0‖ ≤ ‖G u‖ + ‖G u‖ := by
    filter_upwards [hH, hsmall] with i hi hsmall
    filter_upwards [Measure.ae_ne volume (-(T * a i)), hg] with u hne hu
    exact (hi u hne).trans ((TauCeti.norm_indicator_sub_le
      (fun hu ↦ hsmall u (abs_le.2 hu)) _).trans
      (add_le_add_right hu _))
  have hH₀ : ∀ᵐ u, Tendsto (fun i ↦ max (F i u - E i u) 0) l (𝓝 0) := by
    filter_upwards [hlim] with u hu
    refine squeeze_zero (fun i ↦ le_max_right _ _) (fun i ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 (hu.congr'
        (((ha.const_mul_atTop hT).eventually_gt_atTop |u|).mono fun i hi ↦
          (Set.indicator_of_mem (s := Set.Ioc (-(T * a i)) (T * a i))
            (Set.Ioo_subset_Ioc_self (abs_lt.1 hi)) _).symm)))
    exact max_le (sub_le_self _ (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)) (norm_nonneg _)
  have hlim₀ := (tendsto_integral_zero_of_dominated_convergence (hG.norm.add hG.norm) hHG hH₀).add
    (he.abs.const_mul (2 * T))
  rw [abs_zero, mul_zero, add_zero] at hlim₀
  refine squeeze_zero' (.of_forall fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ hlim₀
  filter_upwards [ha.eventually_ge_atTop 0] with i hai
  have hE : ∫ u, E i u = 2 * T * |a i * e i| := by
    rw [integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc_of_le (by linarith [mul_nonneg hT.le hai]), smul_eq_mul, abs_mul,
      abs_of_nonneg hai]
    ring
  rw [← hE]
  exact integral_le_integral_max_sub_add
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)))
    (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)

end Filter.Tendsto
