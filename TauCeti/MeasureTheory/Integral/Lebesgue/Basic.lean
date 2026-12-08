/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Additional lemmas for the lower Lebesgue integral

This file records null-measurable monotonicity and constant lower bounds for set Lebesgue integrals,
extending Mathlib's `MeasureTheory.setLIntegral_mono_ae'` and `MeasureTheory.setLIntegral_mono'`
from `MeasurableSet` to `NullMeasurableSet` (parallel to `MeasureTheory.setLIntegral_congr_fun_ae₀`
and `MeasureTheory.setLIntegral_congr_fun₀`). It also records the matching upper bound: if
`μ t ≤ m` and `f x · m ≤ w` on `t`, then `∫_t f dμ ≤ w`, with no measurability assumptions.

## Main statements

* `TauCeti.setLIntegral_mono_ae'₀`: monotonicity of the set Lebesgue integral over a
  null-measurable set from an almost-everywhere bound on the set.
* `TauCeti.setLIntegral_mono'₀`: monotonicity of the set Lebesgue integral over a null-measurable
  set from a pointwise bound on the set.
* `TauCeti.mul_measure_le_setLIntegral_ae₀`: if `c ≤ f x` for `μ`-almost every `x ∈ s` and `s` is
  null-measurable, then `c * μ s ≤ ∫⁻ x in s, f x ∂μ`.
* `TauCeti.mul_measure_le_setLIntegral₀`: pointwise form of
  `TauCeti.mul_measure_le_setLIntegral_ae₀`.
* `TauCeti.setLIntegral_le_of_measure_le_of_forall_mul_le`: if `μ t ≤ m` and `f x * m ≤ w` for
  every `x ∈ t`, then `∫⁻ x in t, f x ∂μ ≤ w`.
* `TauCeti.eq_of_forall_mul_eq_mul_of_lintegral_eq`: two proportional `ℝ≥0`-valued functions
  with the same nonzero finite Lebesgue integral are equal.
* `MeasureTheory.exists_measurable_le_lintegral_rpow_eq`: every `f : α → ℝ≥0∞` has a measurable
  minorant `g ≤ f` with `∫⁻ g ^ p = ∫⁻ f ^ p`, for `p ≥ 0`.
* `TauCeti.lintegral_div_const_rpow`: dividing by a constant `t ≠ 0` scales the integral of a
  `p`-th power, `p ≥ 0`, by `t⁻ᵖ`: `∫⁻ (h / t) ^ p ∂μ = (t ^ p)⁻¹ ∫⁻ h ^ p ∂μ`.
* `TauCeti.measure_ne_top_of_setLIntegral_ne_top`: if `f` is bounded below by a nonzero constant
  outside a set of finite measure, then finite lower integral on `s` forces `μ s ≠ ∞`.
* `TauCeti.setLIntegral_le_add_mul_measure_sdiff`: if `f ≤ c` almost everywhere on `s \ t`, then
  `∫⁻ x in s, f x ∂μ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t)`.
* `TauCeti.setLIntegral_le_of_measure_le` and `TauCeti.setLIntegral_eq_iff_of_measure_eq`: the
  bathtub inequality and its equality characterization for lower Lebesgue integrals.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set
open scoped ENNReal NNReal symmDiff

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Monotonicity of the set Lebesgue integral over a null-measurable set, under an
almost-everywhere bound on the set. This extends Mathlib's `MeasureTheory.setLIntegral_mono_ae'`
from `MeasurableSet` to `NullMeasurableSet`. -/
theorem setLIntegral_mono_ae'₀ {s : Set α} {f g : α → ℝ≥0∞} (hs : NullMeasurableSet s μ)
    (hfg : ∀ᵐ x ∂μ, x ∈ s → f x ≤ g x) : ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ :=
  lintegral_mono_ae <| (ae_restrict_iff'₀ hs).2 hfg

/-- Monotonicity of the set Lebesgue integral over a null-measurable set, under a pointwise bound
on the set. This extends Mathlib's `MeasureTheory.setLIntegral_mono'` from `MeasurableSet` to
`NullMeasurableSet`. -/
theorem setLIntegral_mono'₀ {s : Set α} {f g : α → ℝ≥0∞} (hs : NullMeasurableSet s μ)
    (hfg : ∀ x ∈ s, f x ≤ g x) : ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ :=
  setLIntegral_mono_ae'₀ hs (ae_of_all _ hfg)

/-- If `c ≤ f x` for `μ`-almost every `x ∈ s` and `s` is null-measurable, then
`c * μ s ≤ ∫⁻ x in s, f x ∂μ`. -/
theorem mul_measure_le_setLIntegral_ae₀ {s : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hs : NullMeasurableSet s μ) (hcf : ∀ᵐ x ∂μ, x ∈ s → c ≤ f x) :
    c * μ s ≤ ∫⁻ x in s, f x ∂μ := by
  rw [← setLIntegral_const]
  exact setLIntegral_mono_ae'₀ hs hcf

/-- If `c ≤ f x` for every `x ∈ s` and `s` is null-measurable, then
`c * μ s ≤ ∫⁻ x in s, f x ∂μ`. -/
theorem mul_measure_le_setLIntegral₀ {s : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hs : NullMeasurableSet s μ) (hcf : ∀ x ∈ s, c ≤ f x) :
    c * μ s ≤ ∫⁻ x in s, f x ∂μ :=
  mul_measure_le_setLIntegral_ae₀ hs (ae_of_all _ hcf)

/-- If `μ t ≤ m` and `f x · m ≤ w` on `t`, then the integral of `f` over `t` is at most `w`.
Neither `f` nor `t` needs to be measurable. -/
theorem setLIntegral_le_of_measure_le_of_forall_mul_le {f : α → ℝ≥0∞} {t : Set α} {m w : ℝ≥0∞}
    (hm : μ t ≤ m) (h : ∀ x ∈ t, f x * m ≤ w) : ∫⁻ x in t, f x ∂μ ≤ w := by
  rcases eq_or_ne m 0 with h0 | h0
  · rw [setLIntegral_measure_zero _ _ (nonpos_iff_eq_zero.1 (h0 ▸ hm))]
    exact zero_le
  rcases eq_or_ne w ∞ with htop | htop
  · exact htop ▸ le_top
  calc ∫⁻ x in t, f x ∂μ
    _ ≤ ∫⁻ _ in t, w / m ∂μ := setLIntegral_mono measurable_const fun x hx ↦
        (ENNReal.le_div_iff_mul_le (.inl h0) (.inr htop)).2 (h x hx)
    _ = w / m * μ t := setLIntegral_const t _
    _ ≤ m * (w / m) := by rw [mul_comm]; gcongr
    _ ≤ w := ENNReal.mul_div_le

/-- Two functions `f g : α → ℝ≥0` with `g x * f y = f x * g y` for every `x`, where `f y ≠ 0`
(so `g` is a constant multiple of `f`), and with the same nonzero finite Lebesgue integral, are
equal. -/
theorem eq_of_forall_mul_eq_mul_of_lintegral_eq {f g : α → ℝ≥0} {y : α}
    (hy : f y ≠ 0) (hprop : ∀ x, g x * f y = f x * g y)
    (hmass : ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∫⁻ x, (g x : ℝ≥0∞) ∂μ)
    (hmass₀ : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ 0) (hmass₁ : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ∞) : f = g := by
  set c : ℝ≥0 := g y / f y
  have hc (x : α) : g x = c * f x := by
    rw [div_mul_eq_mul_div, eq_div_iff hy, hprop, mul_comm]
  have hint : ∫⁻ x, (g x : ℝ≥0∞) ∂μ = c * ∫⁻ x, (f x : ℝ≥0∞) ∂μ := by
    simp only [hc, ENNReal.coe_mul]
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have hc1 : (c : ℝ≥0∞) = 1 := by
    refine (ENNReal.mul_left_inj hmass₀ hmass₁).mp ?_
    rw [one_mul, ← hint, ← hmass]
  funext x
  rw [hc x, ENNReal.coe_eq_one.mp hc1, one_mul]

/-- Dividing by a constant: `∫⁻ (h / t) ^ p ∂μ = (t ^ p)⁻¹ ∫⁻ h ^ p ∂μ` for `t ≠ 0` and `p ≥ 0`. -/
theorem lintegral_div_const_rpow (h : α → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x, (h x / t) ^ p ∂μ = (t ^ p)⁻¹ * ∫⁻ x, h x ^ p ∂μ := by
  simp_rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.inv_rpow]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by positivity)), mul_comm]

/-- Every function `f : α → ℝ≥0∞` has a measurable minorant `g ≤ f` with the same integral
`∫⁻ g ^ p = ∫⁻ f ^ p`, for every exponent `p ≥ 0`. -/
theorem _root_.MeasureTheory.exists_measurable_le_lintegral_rpow_eq (f : α → ℝ≥0∞) {p : ℝ}
    (hp : 0 ≤ p) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ f ∧ ∫⁻ a, f a ^ p ∂μ = ∫⁻ a, g a ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨0, measurable_zero, zero_le, by simp only [ENNReal.rpow_zero]⟩
  obtain ⟨u, hu, hu_le, hu_eq⟩ := exists_measurable_le_lintegral_eq μ fun a ↦ f a ^ p
  refine ⟨fun a ↦ u a ^ (1 / p), hu.pow_const _, fun a ↦ ?_, ?_⟩
  · calc u a ^ (1 / p) ≤ (f a ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (hu_le a) (by positivity)
      _ = f a := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  · simp_rw [hu_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- If `f` is bounded below by a nonzero constant `c` almost everywhere outside a set `t` of finite
measure, then any set `s` on which `f` has finite lower integral has finite measure. Neither `f`,
`s`, nor `t` needs to be measurable. -/
theorem measure_ne_top_of_setLIntegral_ne_top {s t : Set α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (ht : μ t ≠ ∞) (hc : c ≠ 0) (hcf : ∀ᵐ x ∂μ, x ∉ t → c ≤ f x)
    (hf : (∫⁻ x in s, f x ∂μ) ≠ ∞) : μ s ≠ ∞ := by
  let N : Set α := {x | ¬ (x ∉ t → c ≤ f x)}
  have hN : μ N = 0 := ae_iff.1 hcf
  let M : Set α := toMeasurable μ (t ∪ N)
  have hMm : MeasurableSet M := measurableSet_toMeasurable μ (t ∪ N)
  have hMfin : μ M < ∞ := by
    rw [measure_toMeasurable]
    exact (measure_union_le t N).trans_lt (ENNReal.add_lt_top.2 ⟨ht.lt_top, by simp [hN]⟩)
  have hle : Mᶜ.indicator (fun _ ↦ c) ≤ f := fun x ↦ by
    by_cases hx : x ∈ M
    · simp [hx]
    · have hx' : x ∉ t ∪ N := fun h ↦ hx (subset_toMeasurable μ (t ∪ N) h)
      have hxt : x ∉ t := fun h ↦ hx' (Or.inl h)
      have hxN : x ∉ N := fun h ↦ hx' (Or.inr h)
      rw [indicator_of_mem hx]
      exact of_not_not hxN hxt
  have htail : c * μ (Mᶜ ∩ s) < ∞ := by
    calc c * μ (Mᶜ ∩ s) = ∫⁻ x in s, Mᶜ.indicator (fun _ ↦ c) x ∂μ := by
          rw [lintegral_indicator hMm.compl, setLIntegral_const, Measure.restrict_apply hMm.compl]
      _ ≤ ∫⁻ x in s, f x ∂μ := lintegral_mono hle
      _ < ∞ := hf.lt_top
  have htail_fin : μ (Mᶜ ∩ s) < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    exact (ENNReal.mul_top hc ▸ h ▸ htail).false
  have hsub : s ⊆ M ∪ (Mᶜ ∩ s) := fun x hx ↦
    (em (x ∈ M)).imp_right fun h ↦ ⟨h, hx⟩
  exact ((measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨hMfin, htail_fin⟩))).ne

/-- Bounding `∫⁻ x in s, f x ∂μ` by `∫⁻ x in t, f x ∂μ` plus an upper bound on `s \ t`: if `f ≤ c`
almost everywhere on `s \ t`, then `∫⁻ x in s, f x ∂μ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t)`.
Neither `f`, `s`, nor `t` needs to be measurable. -/
theorem setLIntegral_le_add_mul_measure_sdiff {f : α → ℝ≥0∞} {s : Set α} (t : Set α)
    {c : ℝ≥0∞} (hfc : ∀ᵐ x ∂μ, x ∈ s \ t → f x ≤ c) :
    ∫⁻ x in s, f x ∂μ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t) := by
  calc ∫⁻ x in s, f x ∂μ
      ≤ ∫⁻ x in t ∪ s \ t, f x ∂μ := lintegral_mono_set (by simp)
    _ ≤ (∫⁻ x in t, f x ∂μ) + ∫⁻ x in s \ t, f x ∂μ := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in t, f x ∂μ) + c * μ (s \ t) := by
        gcongr
        exact (setLIntegral_mono_ae aemeasurable_const hfc).trans_eq (setLIntegral_const _ _)

/-- **Bathtub inequality.** If `I` has finite measure `μ I ≤ μ s` and `f ≤ c` almost everywhere on
`I` while `c ≤ f` almost everywhere outside `I`, then `∫⁻ x in I, f x ∂μ ≤ ∫⁻ x in s, f x ∂μ`.
Neither `f`, `I`, nor `s` needs to be measurable, and `μ s` may be infinite. -/
theorem setLIntegral_le_of_measure_le {I s : Set α} (hfin : μ I ≠ ∞) (hmass : μ I ≤ μ s)
    {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hle : ∀ᵐ x ∂μ, x ∈ I → f x ≤ c) (hge : ∀ᵐ x ∂μ, x ∉ I → c ≤ f x) :
    ∫⁻ x in I, f x ∂μ ≤ ∫⁻ x in s, f x ∂μ := by
  by_cases hsfin : μ s = ∞
  · rcases eq_or_ne c 0 with rfl | hc
    · have hzero : ∫⁻ x in I, f x ∂μ ≤ 0 := by
        simpa using (setLIntegral_mono_ae aemeasurable_const hle).trans_eq (setLIntegral_const I 0)
      exact hzero.trans zero_le
    · have htop : ∫⁻ x in s, f x ∂μ = ∞ :=
        by_contra fun h ↦ measure_ne_top_of_setLIntegral_ne_top hfin hc hge h hsfin
      exact htop ▸ le_top
  · let T : Set α := toMeasurable μ I
    let s' : Set α := toMeasurable μ s
    have hTm : MeasurableSet T := measurableSet_toMeasurable μ I
    have hs'm : MeasurableSet s' := measurableSet_toMeasurable μ s
    have hIT : μ.restrict T = μ.restrict I := Measure.restrict_toMeasurable hfin
    have hss' : μ.restrict s' = μ.restrict s := Measure.restrict_toMeasurable hsfin
    have hdiff : μ (I \ s') ≤ μ (s' \ T) := by
      have h1 : μ (T ∩ s') + μ (T \ s') = μ I := by
        rw [measure_inter_add_sdiff T hs'm, measure_toMeasurable]
      have h2 : μ (T ∩ s') + μ (s' \ T) = μ s := by
        rw [inter_comm, measure_inter_add_sdiff s' hTm, measure_toMeasurable]
      have h3 : μ (T \ s') = μ (I \ s') := by
        rw [Set.sdiff_eq, Set.sdiff_eq, inter_comm T, inter_comm I,
          ← Measure.restrict_apply hs'm.compl, ← Measure.restrict_apply hs'm.compl, hIT]
      have hfin_inter : μ (T ∩ s') ≠ ∞ :=
        ne_top_of_le_ne_top (by rwa [measure_toMeasurable]) (measure_mono inter_subset_left)
      rw [← ENNReal.add_le_add_iff_left hfin_inter, ← h3, h1, h2]
      exact hmass
    have hinter : μ.restrict (I ∩ s') = μ.restrict (s' ∩ T) := by
      rw [inter_comm I, ← Measure.restrict_restrict hs'm,
        ← Measure.restrict_restrict hs'm, hIT]
    have h1 : ∫⁻ x in I \ s', f x ∂μ ≤ c * μ (I \ s') :=
      (setLIntegral_mono_ae (s := I \ s') aemeasurable_const
        (hle.mono fun _ h hx ↦ h hx.1)).trans_eq (setLIntegral_const _ _)
    have h2 : c * μ (s' \ T) ≤ ∫⁻ x in s' \ T, f x ∂μ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono_ae' (hs'm.diff hTm)
        (hge.mono fun _ h hx ↦ h fun hxI ↦ hx.2 (subset_toMeasurable μ I hxI))
    calc ∫⁻ x in I, f x ∂μ
        = (∫⁻ x in I ∩ s', f x ∂μ) + ∫⁻ x in I \ s', f x ∂μ := by
          rw [← lintegral_add_measure, Measure.restrict_inter_add_sdiff I hs'm]
      _ ≤ (∫⁻ x in s' ∩ T, f x ∂μ) + ∫⁻ x in s' \ T, f x ∂μ := by
          rw [hinter]
          grw [h1, hdiff, h2]
      _ = ∫⁻ x in s', f x ∂μ := by
          rw [← lintegral_add_measure, Measure.restrict_inter_add_sdiff s' hTm]
      _ = ∫⁻ x in s, f x ∂μ := by rw [hss']

/-- **Equality in the bathtub inequality.** If `I` and `s` are null-measurable sets of the same
finite measure, `∫⁻ x in I, f x ∂μ ≠ ∞`, `f < c` almost everywhere on `I`, and `c ≤ f` almost
everywhere outside `I`, then `∫⁻ x in I, f x ∂μ = ∫⁻ x in s, f x ∂μ` if and only if
`s =ᵐ[μ] I`. The function `f` need not be measurable and `c` may be `∞`. -/
theorem setLIntegral_eq_iff_of_measure_eq {I s : Set α} (hI : NullMeasurableSet I μ)
    (hs : NullMeasurableSet s μ) (hfin : μ I ≠ ∞) (hmass : μ I = μ s)
    {f : α → ℝ≥0∞} {c : ℝ≥0∞} (hIfin : (∫⁻ x in I, f x ∂μ) ≠ ∞)
    (hlt : ∀ᵐ x ∂μ, x ∈ I → f x < c) (hge : ∀ᵐ x ∂μ, x ∉ I → c ≤ f x) :
    (∫⁻ x in I, f x ∂μ) = (∫⁻ x in s, f x ∂μ) ↔ s =ᵐ[μ] I := by
  refine ⟨fun heq ↦ ?_, fun h ↦ setLIntegral_congr h.symm⟩
  have hdiff : μ (I \ s) = μ (s \ I) :=
    measure_sdiff_symm hI hs hmass (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  have hsplitI : (∫⁻ x in I ∩ s, f x ∂μ) + ∫⁻ x in I \ s, f x ∂μ = ∫⁻ x in I, f x ∂μ := by
    rw [← lintegral_add_measure, Measure.restrict_inter_add_sdiff₀ I hs]
  have hsplits : (∫⁻ x in I ∩ s, f x ∂μ) + ∫⁻ x in s \ I, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
    rw [inter_comm, ← lintegral_add_measure, Measure.restrict_inter_add_sdiff₀ s hI]
  have hinter_fin : (∫⁻ x in I ∩ s, f x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hIfin (lintegral_mono_set inter_subset_left)
  have hseq : (∫⁻ x in I \ s, f x ∂μ) = ∫⁻ x in s \ I, f x ∂μ :=
    (ENNReal.add_right_inj hinter_fin).mp (by rw [hsplitI, hsplits, heq])
  have h1 : ∫⁻ x in I \ s, f x ∂μ ≤ ∫⁻ _ in I \ s, c ∂μ :=
    setLIntegral_mono_ae aemeasurable_const (hlt.mono fun _ h hx ↦ (h hx.1).le)
  have h2 : ∫⁻ _ in I \ s, c ∂μ ≤ ∫⁻ x in s \ I, f x ∂μ := by
    rw [setLIntegral_const, hdiff, ← setLIntegral_const]
    exact setLIntegral_mono_ae'₀ (hs.diff hI) (hge.mono fun _ h hx ↦ h hx.2)
  have hIs_zero : μ (I \ s) = 0 := by
    by_contra hne
    have hlt_int : ∫⁻ x in I \ s, f x ∂μ < ∫⁻ _ in I \ s, c ∂μ :=
      lintegral_strict_mono (by simp [Measure.restrict_eq_zero, hne]) aemeasurable_const
        (ne_top_of_le_ne_top hIfin (lintegral_mono_set sdiff_subset))
        ((ae_restrict_iff'₀ (hI.diff hs)).2 (hlt.mono fun _ h hx ↦ h hx.1))
    exact hlt_int.ne (le_antisymm h1 (h2.trans_eq hseq.symm))
  have hsI_zero : μ (s \ I) = 0 := hdiff ▸ hIs_zero
  exact measure_symmDiff_eq_zero_iff.mp <| le_antisymm
    ((measure_union_le (s \ I) (I \ s)).trans (by simp [hsI_zero, hIs_zero])) zero_le

end TauCeti
