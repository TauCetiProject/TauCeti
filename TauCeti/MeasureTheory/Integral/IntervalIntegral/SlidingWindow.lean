/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Sliding-window integrals on the line

For `f : ℝ → ℝ≥0∞` and `h : ℝ`, integrating the window integrals `∫⁻ r in Ioc t (t + h), f r`
over all `t` gives `ENNReal.ofReal h * ∫⁻ r, f r`. For `0 ≤ h` this is Tonelli's theorem: the
windows `Ioc t (t + h)` of length `h` cover each point of the line for a set of `t` of length `h`;
for `h < 0` the windows are empty and both sides vanish. Restricted to the starting points
`t ∈ Ioc a (b - h)`, whose windows lie in `Ioc a b`, this bounds the integrated window integrals by
`ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r`.

This is the averaging step that turns pointwise bounds of a difference quotient over a window of
length `h > 0` by `h⁻¹ * ∫⁻ r in Ioc t (t + h), f r` into a bound of its integral by `∫⁻ f`.

## Main results

* `TauCeti.lintegral_setLIntegral_Ioc_add`:
  `∫⁻ t, ∫⁻ r in Ioc t (t + h), f r = ENNReal.ofReal h * ∫⁻ r, f r`.
* `TauCeti.setLIntegral_setLIntegral_Ioc_add_le`: the windows starting in `Ioc a (b - h)` give at
  most `ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r`.
* `MeasureTheory.IntegrableOn.setIntegral_Ioo_lt_mul_of_monotoneOn`:
  a nonconstant monotone integrable function
  on `(p, q)` has a strictly smaller average on `(p, β)` for `p < β < q`.
* `TauCeti.exists_setIntegral_Ioo_eq_mul_of_monotoneOn`: for a monotone integrable function on
  a nonempty interval, an interior window carries any fraction `α ∈ [0, 1)` of length and integral.

The strict-average and fixed-fraction window lemmas are adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Inference/IntervalTestConstruction.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- Integrating the integrals of `f` over the sliding windows `Ioc t (t + h)` over all starting
points `t` gives `ENNReal.ofReal h` times the integral of `f`: for `0 ≤ h` this is `h` times the
integral, and for `h < 0` the windows are empty and both sides vanish. -/
theorem lintegral_setLIntegral_Ioc_add {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f) (h : ℝ) :
    ∫⁻ t, ∫⁻ r in Ioc t (t + h), f r = ENNReal.ofReal h * ∫⁻ r, f r := by
  have hmeas : AEMeasurable (Function.uncurry fun t r ↦ (Ioc t (t + h)).indicator f r)
      (volume.prod volume) := by
    have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ q.1 + h} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const h))
    convert hf.comp_snd.indicator hS using 1
    ext ⟨t, r⟩
    simp [indicator, mem_Ioc]
  -- The window `Ioc t (t + h)` contains `r` exactly when `t ∈ Ico (r - h) r`.
  have hswap (t r : ℝ) :
      (Ioc t (t + h)).indicator f r = (Ico (r - h) r).indicator (fun _ ↦ f r) t := by
    grind [indicator]
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [hswap, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_sub_cancel]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- Integrating the integrals of `f` over the sliding windows `Ioc t (t + h)` that lie in
`Ioc a b`, that is over the starting points `t ∈ Ioc a (b - h)`, gives at most `ENNReal.ofReal h`
times the integral of `f` over `Ioc a b`. -/
theorem setLIntegral_setLIntegral_Ioc_add_le {f : ℝ → ℝ≥0∞} {a b : ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioc a b))) (h : ℝ) :
    ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), f r ≤
      ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r := by
  -- Inside `Ioc a b`, `f` agrees with its extension by zero, to which the global identity applies.
  calc ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), f r
      = ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), (Ioc a b).indicator f r :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ setLIntegral_congr_fun
          measurableSet_Ioc fun r hr ↦ (indicator_of_mem (by grind) f).symm
    _ ≤ ∫⁻ t, ∫⁻ r in Ioc t (t + h), (Ioc a b).indicator f r := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r := by
      rw [lintegral_setLIntegral_Ioc_add ((aemeasurable_indicator_iff measurableSet_Ioc).2 hf),
        lintegral_indicator measurableSet_Ioc]

end TauCeti

/-- For `h` integrable and monotone on `(p, q)` and not almost everywhere constant there, its
average over `(p, β)` is strictly below its average over `(p, q)` whenever `p < β < q`,
stated without division. -/
theorem MeasureTheory.IntegrableOn.setIntegral_Ioo_lt_mul_of_monotoneOn {h : ℝ → ℝ} {p q : ℝ}
    (hh : IntegrableOn h (Ioo p q))
    (hmono : MonotoneOn h (Ioo p q))
    (hnc : ¬ ∃ c, ∀ᵐ v ∂volume.restrict (Ioo p q), h v = c) {β : ℝ} (hβ : β ∈ Ioo p q) :
    (q - p) * ∫ v in Ioo p β, h v < (β - p) * ∫ v in Ioo p q, h v := by
  set c := h β
  have h1 : IntegrableOn h (Ioo p β) := hh.mono_set (Ioo_subset_Ioo le_rfl hβ.2.le)
  have h2 : IntegrableOn h (Ioo β q) := hh.mono_set (Ioo_subset_Ioo hβ.1.le le_rfl)
  have hle₁ : ∀ v ∈ Ioo p β, 0 ≤ c - h v := fun v hv ↦
    sub_nonneg.2 (hmono ⟨hv.1, hv.2.trans hβ.2⟩ hβ hv.2.le)
  have hle₂ : ∀ v ∈ Ioo β q, 0 ≤ h v - c := fun v hv ↦
    sub_nonneg.2 (hmono hβ ⟨hβ.1.trans hv.1, hv.2⟩ hv.1.le)
  set A := ∫ v in Ioo p β, (c - h v) with hAdef
  set B := ∫ v in Ioo β q, (h v - c) with hBdef
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo hle₁
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo hle₂
  have hA : A = (β - p) * c - ∫ v in Ioo p β, h v := by
    rw [hAdef, integral_sub (integrableOn_const (by simp)) h1, setIntegral_const]
    simp [Real.volume_real_Ioo_of_le hβ.1.le]
  have hB : B = (∫ v in Ioo β q, h v) - (q - β) * c := by
    rw [hBdef, integral_sub h2 (integrableOn_const (by simp)), setIntegral_const]
    simp [Real.volume_real_Ioo_of_le hβ.2.le]
  rw [← hh.setIntegral_Ioo_add_setIntegral_Ioo hβ.1.le hβ.2.le]
  by_contra hle
  replace hle := not_lt.1 hle
  have hsum : (q - β) * A + (β - p) * B ≤ 0 := by rw [hA, hB]; nlinarith
  have hA' : A = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hβ.1.le) hB0, hβ.2]
  have hB' : B = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hβ.2.le) hA0, hβ.1]
  have hae1 : ∀ᵐ v ∂volume.restrict (Ioo p β), h v = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hle₁))
      ((integrableOn_const (by simp)).sub h1)).1 hA'] with v hv
    simpa [sub_eq_zero, eq_comm] using hv
  have hae2 : ∀ᵐ v ∂volume.restrict (Ioo β q), h v = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hle₂))
      (h2.sub (integrableOn_const (by simp)))).1 hB'] with v hv
    simpa [sub_eq_zero] using hv
  refine hnc ⟨c, ?_⟩
  have hsub : Ioo p q ⊆ Ioo p β ∪ Ioo β q ∪ {β} := fun v hv ↦ by
    rcases lt_trichotomy v β with h | h | h
    · exact Or.inl (Or.inl ⟨hv.1, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨h, hv.2⟩)
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  rw [ae_restrict_union_iff, ae_restrict_union_iff]
  exact ⟨⟨hae1, hae2⟩, by simp [c]⟩

namespace TauCeti

/-- A monotone integrable function on a nonempty interval `(p, q)` has an interior window
occupying any prescribed fraction `α ∈ [0, 1)` of both the interval length and the integral. -/
theorem exists_setIntegral_Ioo_eq_mul_of_monotoneOn {h : ℝ → ℝ} {p q : ℝ}
    (hpq : p < q) (hh : IntegrableOn h (Ioo p q)) (hmono : MonotoneOn h (Ioo p q))
    {α : ℝ} (hα : α ∈ Ico 0 1) :
    ∃ a, p < a ∧ a + α * (q - p) < q ∧
      ∫ v in Ioo a (a + α * (q - p)), h v = α * ∫ v in Ioo p q, h v := by
  set l := α * (q - p) with hl
  have hl0 : 0 ≤ l := mul_nonneg hα.1 (sub_pos.mpr hpq).le
  have hlq : l < q - p := by dsimp [l]; nlinarith [hα.2, hpq]
  by_cases hnc : ∃ c, ∀ᵐ v ∂volume.restrict (Ioo p q), h v = c
  · -- Every window works for an almost everywhere constant function; choose the centred one.
    obtain ⟨c, hc⟩ := hnc
    have hconst {x y : ℝ} (hx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ q) :
        ∫ v in Ioo x y, h v = (y - x) * c := by
      rw [setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).1 (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo hx hy) hc)), setIntegral_const, Real.volume_real_Ioo_of_le hxy,
        smul_eq_mul]
    refine ⟨(p + q - l) / 2, by linarith, by linarith, ?_⟩
    rw [hconst (by linarith) (by linarith) (by linarith), hconst le_rfl hpq.le le_rfl, hl]
    ring
  rcases hl0.eq_or_lt with he | hlpos
  · rw [← he]
    exact ⟨(p + q) / 2, by linarith, by linarith, by
      have : α = 0 := (mul_eq_zero.mp he.symm).resolve_right (sub_pos.mpr hpq).ne'
      simp [this]⟩
  set H : ℝ → ℝ := fun u ↦ (∫ v in p..(u + l), h v) - ∫ v in p..u, h v
  have hprim := intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    hh (left_mem_Icc.2 hpq.le)
  have hHc : ContinuousOn H (Icc p (q - l)) :=
    (hprim.comp (s := Icc p (q - l)) (continuous_id.add_const l).continuousOn
      (fun u hu ↦ ⟨hu.1.trans (le_add_of_nonneg_right hl0), le_sub_iff_add_le.mp hu.2⟩)).sub
      (hprim.mono (Icc_subset_Icc le_rfl (by linarith)))
  have hHeq (u : ℝ) (hu : p ≤ u) (huq : u + l ≤ q) : H u = ∫ v in Ioo u (u + l), h v :=
    (hh.setIntegral_Ioo_eq_sub (left_mem_Icc.2 hpq.le) hu (by linarith) huq).symm
  have hH0 : H p < α * ∫ v in Ioo p q, h v := by
    rw [hHeq p le_rfl (by linarith)]
    have he := hh.setIntegral_Ioo_lt_mul_of_monotoneOn hmono hnc
      (β := p + l) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left, hl] at he
    nlinarith [hpq]
  have hH1 : α * ∫ v in Ioo p q, h v < H (q - l) := by
    rw [hHeq (q - l) (by linarith) (by linarith), sub_add_cancel]
    have hβ : q - l ∈ Ioo p q := ⟨by linarith, by linarith⟩
    have h1 := hh.setIntegral_Ioo_lt_mul_of_monotoneOn hmono hnc hβ
    have h2 := hh.setIntegral_Ioo_add_setIntegral_Ioo hβ.1.le hβ.2.le
    rw [hl] at h1
    nlinarith [hpq]
  obtain ⟨a, ha, hHa⟩ := intermediate_value_Ioo (by linarith : p ≤ q - l)
    hHc ⟨hH0, hH1⟩
  exact ⟨a, ha.1, by linarith [ha.2], (hHeq a ha.1.le (by linarith [ha.2])).symm.trans hHa⟩

end TauCeti
