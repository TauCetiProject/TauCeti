/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.Calculus.Deriv.MonotoneFencing
import TauCeti.Analysis.Calculus.FDeriv.ThickenedIndicator
import TauCeti.Topology.MetricSpace.ThickenedIndicator

/-!
# Isoperimetric inequalities and enlargements

Let `μ` be a measure on a space with an extended pseudometric, and write `A_r` for the open
`r`-neighbourhood `Metric.thickening r A`. An isoperimetric inequality for `μ` with profile
`I : ℝ → ℝ` bounds the lower outer Minkowski content of a set `A` from below,

`I (μ A) ≤ liminf_{r → 0⁺} (μ A_r - μ A) / r`.

This file relates it to two other forms.

* *Enlargements.* Let `F` be a solution of `F' = I ∘ F` along which `I` is positive. If the
  inequality holds for the closed sets of finite measure, then `F a ≤ μ A` implies
  `F (a + r) ≤ μ A_r` for every set `A` and every `r > 0`. Conversely, the enlargement bounds for
  one set `A` with `μ A = F a` give the content bound for `A`.
* *Functions.* Let `μ` be a finite measure on a real normed space and let `I` be continuous with
  `I 0 = I 1 = 0`. If `I (∫ f dμ) ≤ ∫ (|I (f x)| + ‖f' x‖) dμ(x)` for all Lipschitz functions `f`
  with values in `[0, 1]`, then the content bound holds for all closed sets.

For the first implication, the mass of the closed `r`-neighbourhood of `A` is monotone in `r`, and
at every radius its lower right slope is at least `I` of its value. Comparing it with the slower
functions `r ↦ F (a + c r)`, `c < 1`, gives the bound, although the mass may jump. For the second,
the functional inequality is applied to the thickened indicators of a closed set `C`, whose
derivative is at most `r⁻¹` on `C_r \ C` and vanishes elsewhere.

## Main results

* `TauCeti.ofReal_le_measure_thickening_of_forall_isClosed`: from Minkowski content to
  enlargements.
* `HasDerivWithinAt.ofReal_le_liminf_measure_thickening`: from enlargements to Minkowski content.
* `IsClosed.ofReal_le_liminf_measure_thickening_of_forall_lipschitzWith`: from functions to
  Minkowski content.

## References

* S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, Ann. Probab. **25** (1997), 206–214.
* M. Ledoux, *Concentration of measure and logarithmic Sobolev inequalities*, Séminaire de
  Probabilités XXXIII (1999), Section 1.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X} {F I : ℝ → ℝ}

/-- If the lower outer Minkowski content of the closed `x`-neighbourhood of `A` exceeds `ρ`, then
the slopes between `x` and nearby larger radii of the mass of the closed neighbourhoods of `A`
exceed `ρ` as well. -/
private theorem eventually_lt_slope_measureReal_cthickening {A : Set X} {x r ρ : ℝ} (hx : 0 ≤ x)
    (hxr : x < r) (hfin : ∀ y < r, μ (cthickening y A) ≠ ∞)
    (hρ : ENNReal.ofReal ρ < liminf (fun h : ℝ ↦
      (μ (thickening h (cthickening x A)) - μ (cthickening x A)) / ENNReal.ofReal h) (𝓝[>] 0)) :
    ∀ᶠ z in 𝓝[>] x, ρ < slope (fun y ↦ μ.real (cthickening y A)) x z := by
  have hsub : Tendsto (fun z ↦ z - x) (𝓝[>] x) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using ((continuous_sub_right x).tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hz ↦ mem_Ioi.2 (sub_pos.2 hz)⟩
  filter_upwards [hsub.eventually (eventually_lt_of_lt_liminf hρ), Ioo_mem_nhdsGT hxr] with z hz hxz
  have hmono : μ (thickening (z - x) (cthickening x A)) ≤ μ (cthickening z A) := by
    refine measure_mono ((thickening_cthickening_subset (z - x) hx A).trans ?_)
    rw [sub_add_cancel]
    exact thickening_subset_cthickening z A
  have hlt := hz.trans_le (ENNReal.div_le_div_right (tsub_le_tsub_right hmono _) _)
  rw [← ofReal_measureReal (hfin z hxz.2), ← ofReal_measureReal (hfin x hxr),
    ← ENNReal.ofReal_sub _ measureReal_nonneg, ← ENNReal.ofReal_div_of_pos (sub_pos.2 hxz.1),
    ENNReal.ofReal_lt_ofReal_iff'] at hlt
  rw [slope_def_field]
  exact hlt.1

/-- **From Minkowski content to enlargements.** Let `F` solve `F' = I ∘ F` with `I` positive along
`F`. If the lower outer Minkowski content of every closed set `C` of finite measure is at least
`I (μ C)`, then every set `A` with `F a ≤ μ A` satisfies `F (a + r) ≤ μ (thickening r A)` for all
`r > 0`. The set `A` need not be measurable. -/
theorem ofReal_le_measure_thickening_of_forall_isClosed
    (hF : ∀ x, HasDerivAt F (I (F x)) x) (hI : ∀ x, 0 < I (F x))
    (hμ : ∀ C : Set X, IsClosed C → μ C ≠ ∞ → ENNReal.ofReal (I (μ.real C)) ≤
      liminf (fun h : ℝ ↦ (μ (thickening h C) - μ C) / ENNReal.ofReal h) (𝓝[>] 0))
    {A : Set X} {a r : ℝ} (hr : 0 < r) (ha : ENNReal.ofReal (F a) ≤ μ A) :
    ENNReal.ofReal (F (a + r)) ≤ μ (thickening r A) := by
  by_cases htop : μ (thickening r A) = ∞
  · simp [htop]
  have hfin {x : ℝ} (hx : x < r) : μ (cthickening x A) ≠ ∞ :=
    ne_top_of_le_ne_top htop (measure_mono (cthickening_subset_thickening' hr hx A))
  -- Below the radius `r`, compare the masses of the closed thickenings with a slower solution.
  have key : ∀ t ∈ Ioo 0 r, F (a + t) ≤ μ.real (thickening r A) := by
    intro t ht
    obtain ⟨s, hts, hsr⟩ := exists_between ht.2
    have hs : 0 < s := ht.1.trans hts
    have hc : t / s < 1 := (div_lt_one hs).2 hts
    have hmono : MonotoneOn (fun x ↦ μ.real (cthickening x A)) (Icc 0 s) := fun x _ y hy hxy ↦
      measureReal_mono (cthickening_mono hxy A) (hfin (hy.2.trans_lt hsr))
    have hB (x : ℝ) : HasDerivAt (fun x ↦ F (a + t / s * x)) (I (F (a + t / s * x)) * (t / s)) x :=
      (hF _).comp x <| by simpa using ((hasDerivAt_id x).const_mul (t / s)).const_add a
    have h0 : F (a + t / s * 0) ≤ μ.real (cthickening 0 A) := by
      rw [mul_zero, add_zero]
      exact (ENNReal.ofReal_le_iff_le_toReal (hfin hr)).1
        (ha.trans (measure_mono (self_subset_cthickening A)))
    have h := hmono.le_image_of_frequently_lt_slope h0
      (fun x _ ↦ (hB x).continuousAt.continuousWithinAt) (fun x _ ↦ (hB x).hasDerivWithinAt)
      (fun x hx hxB ↦ ?_) (right_mem_Icc.2 hs.le)
    · rw [div_mul_cancel₀ _ hs.ne'] at h
      exact h.trans (measureReal_mono (cthickening_subset_thickening' hr hsr A) htop)
    -- At a contact point the lower right slope of the mass is at least `I`, which is positive.
    set C := cthickening x A
    have hpos : 0 < I (μ.real C) := hxB ▸ hI _
    obtain ⟨ρ, hBρ, hρ⟩ := exists_between (mul_lt_of_lt_one_right hpos hc)
    exact ⟨ρ, by simpa only [← hxB] using hBρ, Eventually.frequently <|
      eventually_lt_slope_measureReal_cthickening hx.1 (hx.2.trans hsr) (fun _ hy ↦ hfin hy) <|
        ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hρ).trans_le <|
          hμ C isClosed_cthickening (hfin (hx.2.trans hsr))⟩
  -- Let the radius tend to `r`.
  refine (ENNReal.ofReal_le_iff_le_toReal htop).2 ?_
  have hlim : Tendsto (fun t ↦ F (a + t)) (𝓝[<] r) (𝓝 (F (a + r))) :=
    ((hF (a + r)).continuousAt.comp (f := fun t ↦ a + t) (by fun_prop)).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsLT hr) key)

/-- **From enlargements to Minkowski content.** Let `F` have right derivative `F'` at `a`, with
`0 ≤ F a`, and let `A` be a set with `μ A ≤ F a`. If `F (a + r) ≤ μ (thickening r A)` for all small
`r > 0`, then the lower outer Minkowski content of `A` is at least `F'`. -/
theorem _root_.HasDerivWithinAt.ofReal_le_liminf_measure_thickening {a F' : ℝ}
    (hF : HasDerivWithinAt F F' (Ici a) a) (h0 : 0 ≤ F a) {A : Set X}
    (hA : μ A ≤ ENNReal.ofReal (F a))
    (h : ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (F (a + r)) ≤ μ (thickening r A)) :
    ENNReal.ofReal F' ≤
      liminf (fun r : ℝ ↦ (μ (thickening r A) - μ A) / ENNReal.ofReal r) (𝓝[>] 0) := by
  have hadd : Tendsto (fun r ↦ a + r) (𝓝[>] 0) (𝓝[>] a) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using ((continuous_const_add a).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hz ↦ mem_Ioi.2 (lt_add_of_pos_right a hz)⟩
  have hslope := ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).1 hF.Ioi_of_Ici).comp hadd
  rw [← (ENNReal.tendsto_ofReal hslope).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
  rw [Function.comp_apply, slope_def_field, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hr0,
    ENNReal.ofReal_sub _ h0]
  gcongr

/-- If `I` is continuous and vanishes at `0` and `1`, then its values along the thickened
indicators of a closed set tend to zero in `L¹` as the radius tends to zero. -/
private theorem tendsto_lintegral_enorm_comp_thickenedIndicator [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] (hI : Continuous I) (hI0 : I 0 = 0) (hI1 : I 1 = 0) {C : Set X}
    (hC : IsClosed C) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖I (thickenedIndicator (hδ n) C x)‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hI.continuousOn
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x ↦ ‖I (thickenedIndicator (hδ n) C x)‖ₑ) (f := fun _ ↦ 0)
    (fun _ ↦ ENNReal.ofReal M)
    (fun n ↦ (hI.comp (NNReal.continuous_coe.comp
      (thickenedIndicator (hδ n) C).continuous)).eNorm.measurable)
    (fun n ↦ ae_of_all _ fun x ↦ ?_)
    (by simp [lintegral_const, ENNReal.mul_eq_top]) (ae_of_all _ fun x ↦ ?_)
  · simpa only [lintegral_zero] using h
  · beta_reduce
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (hM _ ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one (hδ n) C x⟩)
  · have hx := (hI.eNorm.tendsto _).comp <| (NNReal.continuous_coe.tendsto _).comp <|
      tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ hlim C) x
    have hzero : ‖I (C.indicator (fun _ ↦ (1 : ℝ≥0)) x : ℝ≥0)‖ₑ = 0 := by
      by_cases hxC : x ∈ C <;> simp [hxC, hI0, hI1]
    rw [hC.closure_eq, hzero] at hx
    exact hx

end PseudoEMetricSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {I : ℝ → ℝ} {C : Set E}

/-- For the `r`-thickened indicator `f` of a closed set `C`, the integral of `|I (f x)| + ‖f' x‖`
exceeds that of `|I (f x)|` by at most the difference quotient `(μ (thickening r C) - μ C) / r`. -/
private theorem lintegral_enorm_comp_add_enorm_fderiv_thickenedIndicator_le
    (hC : IsClosed C) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, (‖I (thickenedIndicator hr C x)‖ₑ +
        ‖fderiv ℝ (fun y ↦ (thickenedIndicator hr C y : ℝ)) x‖ₑ) ∂μ ≤
      ∫⁻ x, ‖I (thickenedIndicator hr C x)‖ₑ ∂μ +
        (μ (thickening r C) - μ C) / ENNReal.ofReal r := by
  have hm : MeasurableSet (thickening r C \ closure C) :=
    isOpen_thickening.measurableSet.diff isClosed_closure.measurableSet
  calc _ ≤ ∫⁻ x, (‖I (thickenedIndicator hr C x)‖ₑ +
        (thickening r C \ closure C).indicator (fun _ ↦ ENNReal.ofReal r⁻¹) x) ∂μ :=
        lintegral_mono fun x ↦
          add_le_add le_rfl (enorm_fderiv_coe_thickenedIndicator_le hr C x)
    _ = _ := by
        rw [lintegral_add_right _ (measurable_const.indicator hm), lintegral_indicator_const hm,
          hC.closure_eq, measure_sdiff (self_subset_thickening hr C) hC.nullMeasurableSet
            (measure_ne_top _ _), ENNReal.ofReal_inv_of_pos hr, ENNReal.div_eq_inv_mul]

/-- **From functions to Minkowski content.** Let `μ` be a finite measure on a real normed space and
let `I` be continuous with `I 0 = I 1 = 0`. If `I (∫ f dμ) ≤ ∫ (|I (f x)| + ‖f' x‖) dμ(x)` for all
Lipschitz functions `f` with values in `[0, 1]`, then the lower outer Minkowski content of every
closed set `C` is at least `I (μ C)`. -/
theorem _root_.IsClosed.ofReal_le_liminf_measure_thickening_of_forall_lipschitzWith
    (hC : IsClosed C) (hI : Continuous I) (hI0 : I 0 = 0) (hI1 : I 1 = 0)
    (hμ : ∀ (K : ℝ≥0) (f : E → ℝ), LipschitzWith K f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ENNReal.ofReal (I (∫ x, f x ∂μ)) ≤
        ∫⁻ x, (‖I (f x)‖ₑ + ‖fderiv ℝ f x‖ₑ) ∂μ) :
    ENNReal.ofReal (I (μ.real C)) ≤
      liminf (fun r : ℝ ↦ (μ (thickening r C) - μ C) / ENNReal.ofReal r) (𝓝[>] 0) := by
  by_contra! hlt
  obtain ⟨c, hc, hcI⟩ := exists_between hlt
  -- Along some radii `δ n → 0` the quotient stays below `c`.
  obtain ⟨δ, hδ, hδc⟩ := exists_seq_forall_of_frequently <|
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc).and_eventually self_mem_nhdsWithin
  have hδ0 (n : ℕ) : 0 < δ n := (hδc n).2
  have hlim : Tendsto δ atTop (𝓝 0) := hδ.mono_right nhdsWithin_le_nhds
  have hint := ENNReal.tendsto_ofReal <| (hI.tendsto _).comp
    (tendsto_integral_thickenedIndicator_of_isClosed μ hC hδ0 hlim)
  have herr := (tendsto_lintegral_enorm_comp_thickenedIndicator (μ := μ) hI hI0 hI1 hC hδ0
    hlim).add_const c
  rw [zero_add] at herr
  refine hcI.not_ge (le_of_tendsto_of_tendsto' hint herr fun n ↦ ?_)
  refine (hμ _ _ (lipschitzWith_coe_thickenedIndicator (hδ0 n) C) fun x ↦
    ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one (hδ0 n) C x⟩).trans ?_
  exact (lintegral_enorm_comp_add_enorm_fderiv_thickenedIndicator_le hC (hδ0 n)).trans
    (add_le_add le_rfl (hδc n).1.le)

end NormedSpace

end TauCeti
