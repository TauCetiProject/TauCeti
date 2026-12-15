/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integration of a coboundary without a size bound

A leaf volume can be arbitrarily small. Its logarithm need not be integrable.
For two real functions with the same distribution, the positive and negative
parts of the difference have the same integral. This follows by counting the
crossings of each real level in both directions and then applying Tonelli.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℝ}

private theorem lintegral_ofReal_sub (μ : Measure X) [SFinite μ]
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (f x - g x) ∂μ =
      ∫⁻ t, μ ({x | t ≤ f x} \ {x | t ≤ g x}) := by
  let F : X → ℝ → ℝ≥0∞ := fun x ↦ (Ioc (g x) (f x)).indicator 1
  have hF : Measurable (Function.uncurry F) := by
    let s : Set (X × ℝ) := {p | g p.1 < p.2 ∧ p.2 ≤ f p.1}
    have hs : MeasurableSet s :=
      (measurableSet_lt (hg.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hf.comp measurable_fst))
    exact measurable_one.indicator hs
  have hF₁ (x : X) : ∫⁻ t, F x t = ENNReal.ofReal (f x - g x) :=
    (lintegral_indicator_one measurableSet_Ioc).trans Real.volume_Ioc
  have hF₂ (t : ℝ) : ∫⁻ x, F x t ∂μ = μ ({x | t ≤ f x} \ {x | t ≤ g x}) := by
    have he : (fun x ↦ F x t) = ({x | t ≤ f x} \ {x | t ≤ g x}).indicator 1 := by
      ext x
      simp [F, indicator, and_comm]
    rw [he]
    exact lintegral_indicator_one ((measurableSet_le measurable_const hf).diff
      (measurableSet_le measurable_const hg))
  simp_rw [← hF₁, ← hF₂]
  exact lintegral_lintegral_swap hF.aemeasurable

/-- A stationary real observable has equal total upward and downward variation
over one step. Either integral may be infinite. -/
theorem lintegral_sub_symm (hf : Measurable f) (hg : Measurable g)
    (he : μ.map f = μ.map g) :
    ∫⁻ x, ENNReal.ofReal (f x - g x) ∂μ = ∫⁻ x, ENNReal.ofReal (g x - f x) ∂μ := by
  rw [lintegral_ofReal_sub μ hf hg, lintegral_ofReal_sub μ hg hf]
  apply lintegral_congr
  intro t
  have h : μ {x | t ≤ f x} = μ {x | t ≤ g x} := by
    change μ (f ⁻¹' Ici t) = μ (g ⁻¹' Ici t)
    rw [← Measure.map_apply hf measurableSet_Ici, he, Measure.map_apply hg measurableSet_Ici]
  apply ENNReal.add_right_inj (measure_ne_top μ ({x | t ≤ f x} ∩ {x | t ≤ g x})) |>.mp
  rw [measure_inter_add_sdiff _ (measurableSet_le measurable_const hg), inter_comm,
    measure_inter_add_sdiff _ (measurableSet_le measurable_const hf)]
  exact h

private theorem ofReal_add_sub_balance {a b c : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ c + a - b) :
    ENNReal.ofReal (c + a - b) + ENNReal.ofReal (b - a) =
      ENNReal.ofReal c + ENNReal.ofReal (a - b) := by
  rcases le_total a b with h | h
  · rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr h),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero]
    congr 1
    ring
  · rw [← ENNReal.ofReal_add hc (sub_nonneg.mpr h),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero, add_sub_assoc]

/-- A constant plus a coboundary has the same integral as the
constant when the sum is nonnegative. The transfer function can be unbounded. -/
theorem lintegral_add_sub_eq (hf : Measurable f) (hg : Measurable g)
    (he : μ.map f = μ.map g) {c : ℝ}
    (hp : ∀ᵐ x ∂μ, 0 ≤ c + f x - g x) :
    ∫⁻ x, ENNReal.ofReal (c + f x - g x) ∂μ = ENNReal.ofReal c * μ univ := by
  by_cases hc : 0 ≤ c
  case neg =>
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hc), zero_mul]
    apply le_antisymm _ bot_le
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x - g x) ∂μ := by
        exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by linarith)
      _ = ∫⁻ x, ENNReal.ofReal (g x - f x) ∂μ := lintegral_sub_symm hf hg he
      _ = 0 := by
        rw [← lintegral_zero (μ := μ)]
        apply lintegral_congr_ae
        filter_upwards [hp] with x hx using ENNReal.ofReal_of_nonpos (by linarith)
  have hfin : (∫⁻ x, ENNReal.ofReal (g x - f x) ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _x, ENNReal.ofReal c ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hp] with x hx using ENNReal.ofReal_le_ofReal (by linarith)
      _ < ∞ := by rw [lintegral_const]; finiteness
  apply (ENNReal.add_left_inj hfin).mp
  have hgf : Measurable (fun x ↦ ENNReal.ofReal (g x - f x)) := (hg.sub hf).ennreal_ofReal
  have hfg : Measurable (fun x ↦ ENNReal.ofReal (f x - g x)) := (hf.sub hg).ennreal_ofReal
  rw [← lintegral_add_right _ hgf, ← lintegral_const,
    ← lintegral_sub_symm hf hg he, ← lintegral_add_right _ hfg]
  apply lintegral_congr_ae
  filter_upwards [hp] with x hx using ofReal_add_sub_balance hc hx

/-- The mean of a nonnegative shifted coboundary under a probability
equals the shift. -/
theorem lintegral_coboundary {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X}
    (hT : MeasurePreserving T ν ν) (hf : Measurable f) {c : ℝ}
    (hp : ∀ᵐ x ∂ν, 0 ≤ c + f x - f (T x)) :
    ∫⁻ x, ENNReal.ofReal (c + f x - f (T x)) ∂ν = ENNReal.ofReal c := by
  have he : ν.map f = ν.map (f ∘ T) := by rw [← Measure.map_map hf hT.measurable, hT.map_eq]
  simpa only [measure_univ, mul_one, Function.comp_apply] using
    lintegral_add_sub_eq hf (hf.comp hT.measurable) he hp

end MeasureTheory
