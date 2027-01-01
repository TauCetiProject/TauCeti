/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lebesgue integral bounds for negative exponentials

Because `ENNReal.expNeg` takes values in `[0, 1]`, integrating `(ENNReal.expNeg (f x) : ℝ≥0∞)`
against an arbitrary measure `μ` is bounded by `μ Set.univ`, and against a zero or probability
measure is bounded by `1`, with no measurability assumption on `f`.

## Main statements

* `TauCeti.lintegral_coe_expNeg_le`: `∫⁻ x, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ ≤ μ Set.univ`.
* `TauCeti.lintegral_coe_expNeg_le_one`: `∫⁻ x, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ ≤ 1` when `μ` is a
  zero or probability measure.
* `MeasureTheory.Integrable.coe_expNeg_lintegral_ofReal`,
  `MeasureTheory.Integrable.coe_expNeg_lintegral_ofReal_add`: for nonnegative integrable functions,
  the negative exponential of a Lebesgue integral, or of a sum of two, is the real exponential of
  minus the Bochner integrals.
* `MeasureTheory.integral_exp_neg_toReal`, `MeasureTheory.integral_one_sub_exp_neg_toReal`,
  `MeasureTheory.integral_toReal_mul_exp_neg`: for a measurable `f` that is finite almost
  everywhere, the Bochner integrals of `exp (-f)`, `1 - exp (-f)` and `f exp (-t f)` are the real
  values of the corresponding Lebesgue integrals of `ENNReal.expNeg`.
* `TauCeti.lintegral_le_of_lintegral_expNeg_le`: comparison of two means through their exponential
  transforms near `0`.
* `AEMeasurable.tendsto_lintegral_one_sub_expNeg_mul`: `∫⁻ x, (1 - e^{-c f x}) ∂μ → 0` as `c → 0`,
  when `f` is almost everywhere finite and `min (f x) 1` has a finite integral.
* `Filter.Tendsto.ae_lt_top_of_frequently_expNeg_le_lintegral`: a function `f` on a probability
  space is almost surely finite if `E e^{-c f} ≥ e^{-κ c}` for arbitrarily small `c > 0`, with
  `κ c → 0` as `c → 0`.
* `AEMeasurable.setLIntegral_Ioi_one_sub_expNeg_measure_eq_top`: if
  `∫⁻ x in {t ≤ f}, f x ∂μ = ∞` for every `t`, then `1 - e^{-μ {t ≤ f}}` has an infinite integral
  over every half-line `t > a`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Integrating a negative exponential against any measure is bounded by total mass, with no
measurability or finiteness hypothesis. -/
theorem lintegral_coe_expNeg_le (f : α → ℝ≥0∞) :
    ∫⁻ x, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ ≤ μ Set.univ :=
  (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans_eq (by simp)

/-- Integrating a negative exponential against a zero or probability measure gives at most one,
with no measurability hypothesis on the integrand. -/
theorem lintegral_coe_expNeg_le_one [IsZeroOrProbabilityMeasure μ] (f : α → ℝ≥0∞) :
    ∫⁻ x, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ ≤ 1 :=
  (lintegral_coe_expNeg_le f).trans prob_le_one

/-- The integral of one minus a negative exponential is the total mass minus the integral
of the exponential. -/
theorem lintegral_one_sub_coe_expNeg [IsFiniteMeasure μ] {u : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) :
    ∫⁻ x, (1 - (ENNReal.expNeg (u x) : ℝ≥0∞)) ∂μ =
      μ Set.univ - ∫⁻ x, (ENNReal.expNeg (u x) : ℝ≥0∞) ∂μ := by
  rw [lintegral_sub' (by fun_prop) ((lintegral_coe_expNeg_le u).trans_lt (measure_lt_top μ _)).ne
    (ae_of_all _ fun x ↦ ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)), lintegral_one]

/-- For a nonnegative integrable `f`, the negative exponential of its Lebesgue integral is the real
exponential of minus its Bochner integral. -/
theorem _root_.MeasureTheory.Integrable.coe_expNeg_lintegral_ofReal {f : α → ℝ}
    (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (f x) ∂μ) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-∫ x, f x ∂μ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf hf0,
    ENNReal.coe_expNeg_ofReal (integral_nonneg_of_ae hf0)]

/-- For nonnegative integrable `f` and `g`, possibly on different measure spaces, the negative
exponential of the sum of their Lebesgue integrals is the real exponential of minus the sum of their
Bochner integrals. -/
theorem _root_.MeasureTheory.Integrable.coe_expNeg_lintegral_ofReal_add {β : Type*}
    [MeasurableSpace β] {ν : Measure β} {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg : Integrable g ν) (hg0 : 0 ≤ᵐ[ν] g) :
    (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (f x) ∂μ + ∫⁻ y, ENNReal.ofReal (g y) ∂ν) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(∫ x, f x ∂μ + ∫ y, g y ∂ν))) := by
  rw [ENNReal.expNeg_add, ENNReal.coe_mul, hf.coe_expNeg_lintegral_ofReal hf0,
    hg.coe_expNeg_lintegral_ofReal hg0, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    neg_add]

/-- The Bochner integral of `exp (-f)`, for a measurable `f` that is finite almost everywhere, is
the real value of the Lebesgue integral. -/
theorem _root_.MeasureTheory.integral_exp_neg_toReal {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hfin : ∀ᵐ x ∂μ, f x ≠ ∞) :
    ∫ x, Real.exp (-(f x).toReal) ∂μ = (∫⁻ x, ENNReal.expNeg (f x) ∂μ).toReal := by
  rw [← integral_toReal (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
  refine integral_congr_ae (hfin.mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.coe_expNeg_eq_ofReal hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The Bochner integral of `1 - exp (-f)`, for a measurable `f` that is finite almost everywhere,
is the real value of the Lebesgue integral. -/
theorem _root_.MeasureTheory.integral_one_sub_exp_neg_toReal {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hfin : ∀ᵐ x ∂μ, f x ≠ ∞) :
    ∫ x, (1 - Real.exp (-(f x).toReal)) ∂μ =
      (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ).toReal := by
  rw [← integral_toReal (by fun_prop)
    (ae_of_all _ fun _ ↦ lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)]
  refine integral_congr_ae (hfin.mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_sub_of_le (by simpa using ENNReal.expNeg_le_one (f x)) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.coe_expNeg_eq_ofReal hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The Bochner integral of `f exp (-t f)`, for `t ≥ 0` and a measurable `f` that is finite almost
everywhere, is the real value of the Lebesgue integral. -/
theorem _root_.MeasureTheory.integral_toReal_mul_exp_neg {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hfin : ∀ᵐ x ∂μ, f x ≠ ∞) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (f x).toReal * Real.exp (-(t * (f x).toReal)) ∂μ =
      (∫⁻ x, f x * ENNReal.expNeg (ENNReal.ofReal t * f x) ∂μ).toReal := by
  rw [← integral_toReal (by fun_prop)
    (hfin.mono fun _ hx ↦ ENNReal.mul_lt_top hx.lt_top ENNReal.coe_lt_top)]
  refine integral_congr_ae (hfin.mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_mul,
    ENNReal.coe_expNeg_eq_ofReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]

/-- Comparison of means through exponential transforms near `0`: if
`𝔼 e^{-T a} ≤ 𝔼 e^{-S b}` along `S → 0` with `T ≤ r S` and `r → 1`, then `𝔼 b ≤ 𝔼 a`. -/
theorem lintegral_le_of_lintegral_expNeg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a b : Ω → ℝ≥0∞}
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {S T r : ι → ℝ≥0∞} (hS₀ : ∀ᶠ n in l, S n ≠ 0)
    (hS : Tendsto S l (𝓝 0)) (hr : Tendsto r l (𝓝 1))
    (hT : ∀ᶠ n in l, T n ≤ r n * S n)
    (h : ∀ᶠ n in l, ∫⁻ ω, (ENNReal.expNeg (T n * a ω) : ℝ≥0∞) ∂P ≤
      ∫⁻ ω, (ENNReal.expNeg (S n * b ω) : ℝ≥0∞) ∂P) :
    ∫⁻ ω, b ω ∂P ≤ ∫⁻ ω, a ω ∂P := by
  have hlim : Tendsto (fun n ↦ r n * ∫⁻ ω, a ω ∂P) l (𝓝 (∫⁻ ω, a ω ∂P)) := by
    simpa using ENNReal.Tendsto.mul_const hr (Or.inl one_ne_zero)
  calc ∫⁻ ω, b ω ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ (S n)⁻¹ * (1 - (ENNReal.expNeg (S n * b ω) : ℝ≥0∞))) l ∂P :=
        lintegral_mono fun ω ↦ ENNReal.le_liminf_inv_mul_one_sub_expNeg hS₀ hS (b ω)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, (S n)⁻¹ * (1 - (ENNReal.expNeg (S n * b ω) : ℝ≥0∞)) ∂P) l :=
        lintegral_liminf_le' fun n ↦ by fun_prop
    _ ≤ liminf (fun n ↦ r n * ∫⁻ ω, a ω ∂P) l := by
        refine liminf_le_liminf ?_
        filter_upwards [hS₀, hT, h, hS.eventually (gt_mem_nhds zero_lt_one)] with n hn₀ ht he hn
        rw [lintegral_const_mul'' _ (by fun_prop), lintegral_one_sub_coe_expNeg (hb.const_mul _)]
        calc (S n)⁻¹ * (P Set.univ - ∫⁻ ω, (ENNReal.expNeg (S n * b ω) : ℝ≥0∞) ∂P)
            ≤ (S n)⁻¹ * (P Set.univ - ∫⁻ ω, (ENNReal.expNeg (T n * a ω) : ℝ≥0∞) ∂P) := by
              exact mul_le_mul_right (tsub_le_tsub_left he _) _
          _ ≤ (S n)⁻¹ * (r n * S n * ∫⁻ ω, a ω ∂P) := by
              rw [← lintegral_one_sub_coe_expNeg (ha.const_mul _), ← lintegral_const_mul'' _ ha]
              gcongr with ω
              exact (ENNReal.one_sub_expNeg_le _).trans (by gcongr)
          _ = r n * ∫⁻ ω, a ω ∂P := by
              rw [mul_comm (r n), mul_assoc, ENNReal.inv_mul_cancel_left hn₀ (ne_top_of_lt hn)]
    _ = ∫⁻ ω, a ω ∂P := hlim.liminf_eq

/-- If `f` is almost everywhere finite and `∫⁻ min (f x) 1 ∂μ < ∞`, then
`∫⁻ (1 - e^{-c f x}) ∂μ → 0` as `c → 0`. -/
theorem _root_.AEMeasurable.tendsto_lintegral_one_sub_expNeg_mul {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hf_top : ∀ᵐ x ∂μ, f x ≠ ∞) (hfin : ∫⁻ x, min (f x) 1 ∂μ ≠ ∞) :
    Tendsto (fun c : ℝ≥0∞ ↦ ∫⁻ x, 1 - (ENNReal.expNeg (c * f x) : ℝ≥0∞) ∂μ) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun c : ℝ≥0∞ ↦ ∫⁻ x, 1 - (ENNReal.expNeg (c * f x) : ℝ≥0∞) ∂μ) (𝓝 0)
      (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x ↦ min (f x) 1)
      (Eventually.of_forall fun c ↦ by fun_prop) ?_ hfin (hf_top.mono fun x hx ↦ ?_)
    · filter_upwards [Iic_mem_nhds zero_lt_one] with c hc
      exact ae_of_all _ fun x ↦ (ENNReal.one_sub_expNeg_le_min _).trans
        (min_le_min_right 1 (mul_le_of_le_one_left' hc))
    · have hmul : Tendsto (fun c : ℝ≥0∞ ↦ c * f x) (𝓝 0) (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const (tendsto_id (x := 𝓝 0)) (Or.inr hx)
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds
        (ENNReal.tendsto_coe.2 ((ENNReal.continuous_expNeg.tendsto _).comp hmul))
        (Or.inl ENNReal.one_ne_top)
  rwa [lintegral_zero] at h

/-- **Almost sure finiteness from the Laplace transform.** If `E e^{-c f} ≥ e^{-κ c}` for
arbitrarily small `c > 0`, with `κ c → 0` as `c → 0`, then `f` is almost surely finite:
`e^{-c ∞} = 0`, so `E e^{-c f}` is at most the probability that `f` is finite. No measurability of
`f` is needed. -/
theorem _root_.Filter.Tendsto.ae_lt_top_of_frequently_expNeg_le_lintegral [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} {κ : ℝ≥0∞ → ℝ≥0∞} (hκ : Tendsto κ (𝓝[>] 0) (𝓝 0))
    (h : ∃ᶠ c in 𝓝[>] 0,
      (ENNReal.expNeg (κ c) : ℝ≥0∞) ≤ ∫⁻ x, (ENNReal.expNeg (c * f x) : ℝ≥0∞) ∂μ) :
    ∀ᵐ x ∂μ, f x < ∞ := by
  have hlim : Tendsto (fun c ↦ (ENNReal.expNeg (κ c) : ℝ≥0∞)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ENNReal.tendsto_coe.2 ((ENNReal.continuous_expNeg.tendsto _).comp hκ)
  have hone : 1 ≤ ∫⁻ x, {x | f x < ∞}.indicator 1 x ∂μ := by
    refine le_of_tendsto_of_frequently hlim ((h.and_eventually self_mem_nhdsWithin).mono ?_)
    rintro c ⟨hc, hc0⟩
    refine hc.trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : f x < ∞
    · simpa [hx] using ENNReal.expNeg_le_one _
    · simp [not_lt_top_iff.1 hx, ENNReal.mul_top (ne_of_gt hc0)]
  -- The indicator of `{f < ∞}` is at most `1`, with at least the same integral, so it is `1` a.e.
  have hle : {x | f x < ∞}.indicator (1 : α → ℝ≥0∞) ≤ 1 :=
    Set.indicator_le_self' fun _ _ ↦ zero_le
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all μ hle)
    (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hle).trans_eq (by simp)))
    aemeasurable_one (by simpa using hone)
  filter_upwards [hae] with x hx
  by_contra hfx
  simp [hfx] at hx

/-- **Divergence of saturated tails.** If the integral of `f` over the superlevel set `{t ≤ f}` is
infinite for every `t`, then `t ↦ 1 - e^{-μ {t ≤ f}}` has an infinite integral over every half-line
`t > a`: passing from the tail `μ {t ≤ f}` of the layer-cake formula to `1 - e^{-μ {t ≤ f}}` does
not make the integral finite. -/
theorem _root_.AEMeasurable.setLIntegral_Ioi_one_sub_expNeg_measure_eq_top {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hfμ : ∀ t : ℝ≥0, ∫⁻ x in {x | t ≤ f x}, f x ∂μ = ∞) (a : ℝ) :
    ∫⁻ t in Set.Ioi a, (1 - (ENNReal.expNeg (μ {x | ENNReal.ofReal t ≤ f x}) : ℝ≥0∞)) = ∞ := by
  have hanti : Antitone fun t : ℝ ↦ μ {x | ENNReal.ofReal t ≤ f x} := fun s t hst ↦
    measure_mono fun x hx ↦ (ENNReal.ofReal_le_ofReal hst).trans hx
  by_cases hsmall : ∃ t : ℝ, μ {x | ENNReal.ofReal t ≤ f x} ≤ 1
  · obtain ⟨t, ht⟩ := hsmall
    set b := max t (max a 0)
    have hab : a ≤ b := (le_max_left a 0).trans (le_max_right _ _)
    have hb0 : 0 ≤ b := (le_max_right a 0).trans (le_max_right _ _)
    set S : Set α := {x | ENNReal.ofReal b ≤ f x}
    have hS : μ S ≤ 1 := (hanti (le_max_left _ _)).trans ht
    -- The layer-cake formula on `S`: the levels up to `b` contribute a finite amount.
    have hint : ∫⁻ t in Set.Ioi b, μ {x | ENNReal.ofReal t ≤ f x} = ∞ := by
      have h1 := hfμ b.toNNReal
      rw [ENNReal.ofNNReal_toNNReal, lintegral_eq_lintegral_measure_ofReal_le _ hf.restrict,
        ← Set.Ioc_union_Ioi_eq_Ioi hb0,
        lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl), ENNReal.add_eq_top] at h1
      have h2 (t : ℝ) : μ.restrict S {x | ENNReal.ofReal t ≤ f x} ≤ (1 : ℝ≥0) :=
        (measure_mono (Set.subset_univ _)).trans
          ((Measure.restrict_apply_univ _).trans_le (by simpa using hS))
      have h3 := h1.resolve_left
        (setLIntegral_lt_top_of_le_nnreal measure_Ioc_lt_top.ne ⟨1, fun t _ ↦ h2 t⟩).ne
      exact top_unique (h3.ge.trans (lintegral_mono fun t ↦ Measure.restrict_apply_le _ _))
    refine top_unique ?_
    calc ∞ = (ENNReal.expNeg 1 : ℝ≥0∞) * ∫⁻ t in Set.Ioi b, μ {x | ENNReal.ofReal t ≤ f x} := by
          rw [hint, ENNReal.mul_top]
          simp
      _ ≤ ∫⁻ t in Set.Ioi b, (ENNReal.expNeg 1 : ℝ≥0∞) * μ {x | ENNReal.ofReal t ≤ f x} :=
          lintegral_const_mul_le _ _
      _ ≤ ∫⁻ t in Set.Ioi b, (1 - (ENNReal.expNeg (μ {x | ENNReal.ofReal t ≤ f x}) : ℝ≥0∞)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          refine le_trans ?_ (ENNReal.mul_expNeg_le_one_sub_expNeg _)
          rw [mul_comm]
          gcongr
          exact ENNReal.antitone_expNeg ((hanti (le_of_lt ht)).trans hS)
      _ ≤ _ := lintegral_mono_set (Set.Ioi_subset_Ioi hab)
  · push Not at hsmall
    refine top_unique ?_
    calc ∞ = ∫⁻ _ in Set.Ioi a, (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) := by
          rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
          exact (tsub_pos_of_lt (ENNReal.expNeg_lt_one one_ne_zero)).ne'
      _ ≤ _ := lintegral_mono fun t ↦ ENNReal.monotone_one_sub_expNeg (hsmall t).le

end TauCeti
