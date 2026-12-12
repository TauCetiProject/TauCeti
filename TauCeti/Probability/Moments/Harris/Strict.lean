/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Harris.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib

/-!
# Strict variance reduction for antithetic pairs

On a linearly ordered probability space, monotonicity fixes the sign of the product of two
independent increments. For a measure-preserving antitone transformation, integrating that
product gives the exact strictness criterion for the variance of the paired average.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace TauCeti.Probability

private theorem integrable_two_copy_sub_mul_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    let D := fun z : α × α ↦ (f z.1 - f z.2) * (g z.2 - g z.1)
    Integrable D (μ.prod μ) ∧ (∫ z, D z ∂μ.prod μ) = -2 * covariance f g μ := by
  intro D
  have hf' := hf.integrable (by norm_num)
  have hg' := hg.integrable (by norm_num)
  have hfg := hf.integrable_mul hg
  have he : D = fun z ↦ (f z.1 * g z.2 + g z.1 * f z.2) -
      ((f * g) z.1 + (f * g) z.2) := by
    funext z
    simp only [D, Pi.mul_apply]
    ring
  rw [he]
  have ha := (hf'.mul_prod hg').add (hg'.mul_prod hf')
  have hb := (hfg.comp_fst μ).add (hfg.comp_snd μ)
  refine ⟨ha.sub hb, ?_⟩
  change Integrable (fun z : α × α ↦ f z.1 * g z.2 + g z.1 * f z.2) (μ.prod μ) at ha
  change Integrable (fun z : α × α ↦ (f * g) z.1 + (f * g) z.2) (μ.prod μ) at hb
  rw [integral_sub ha hb, integral_add (hf'.mul_prod hg') (hg'.mul_prod hf'),
    integral_add (hfg.comp_fst μ) (hfg.comp_snd μ), integral_prod_mul, integral_prod_mul,
    integral_fun_fst, integral_fun_snd, covariance_eq_sub hf hg]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- On a totally ordered law the antithetic pair improves strictly on the independent-pair
variance exactly when a positive-measure set of two-copy increments has opposite signs. -/
theorem variance_add_comp_antitone_div_two_lt_iff {α : Type*} [LinearOrder α]
    [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {T : α → α}
    (hfm : Monotone f) (hf : MemLp f 2 μ) (hTm : Antitone T) (hT : MeasurePreserving T μ μ) :
    variance (fun x ↦ (f x + f (T x)) / 2) μ < variance f μ / 2 ↔
      0 < (μ.prod μ) {z : α × α | (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) < 0} := by
  let g := f ∘ T
  let D := fun z : α × α ↦ (f z.1 - f z.2) * (g z.2 - g z.1)
  have hg : MemLp g 2 μ := hf.comp_measurePreserving hT
  have hgm : Antitone g := hfm.comp_antitone hTm
  have hD (z : α × α) : 0 ≤ D z := by
    rcases le_total z.1 z.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfm h)) (sub_nonpos.mpr (hgm h))
    · exact mul_nonneg (sub_nonneg.mpr (hfm h)) (sub_nonneg.mpr (hgm h))
  obtain ⟨hI, he⟩ := integrable_two_copy_sub_mul_sub hf hg
  have hs : Function.support D =
      {z : α × α | (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) < 0} := by
    ext z
    change D z ≠ 0 ↔ (f z.1 - f z.2) * (g z.1 - g z.2) < 0
    rw [show (f z.1 - f z.2) * (g z.1 - g z.2) = -D z by dsimp [D]; ring,
      neg_lt_zero, lt_iff_le_and_ne]
    simp [hD z, ne_comm]
  have hc := integral_pos_iff_support_of_nonneg hD hI
  rw [hs] at hc
  change (∫ z, D z ∂μ.prod μ) = _ at he
  rw [he] at hc
  have hv : variance g μ = variance f μ := hT.variance_fun_comp hf.aemeasurable
  have hav (x) : (f x + f (T x)) / 2 = (1 / 2 : ℝ) * (f + g) x := by
    simp only [g, Pi.add_apply, Function.comp_apply]
    ring
  simp_rw [hav]
  rw [variance_const_mul, variance_add hf hg, hv]
  exact (by constructor <;> intro h <;> linarith : _ ↔ 0 < -2 * covariance f g μ).trans hc

/-- If almost every pair agrees in at least one coordinate, one coordinate is
essentially constant. -/
private theorem ae_const_or_ae_const {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (f x - f y) * (g x - g y) = 0) :
    (∃ c : ℝ, ∀ᵐ x ∂μ, f x = c) ∨ ∃ c : ℝ, ∀ᵐ x ∂μ, g x = c := by
  by_cases hf : ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c
  · exact Or.inl hf
  right
  have hnon (c : ℝ) : ∃ᶠ x in ae μ, f x ≠ c :=
    not_eventually.mp fun hc ↦ hf ⟨c, hc⟩
  obtain ⟨x, _, hx⟩ := ((hnon 0).and_eventually h).exists
  obtain ⟨y, hxy, hy, hx'⟩ := ((hnon (f x)).and_eventually (h.and hx)).exists
  have hgxy : g x = g y := sub_eq_zero.mp <|
    (mul_eq_zero.mp hx').resolve_left (sub_ne_zero.mpr hxy.symm)
  refine ⟨g x, ?_⟩
  filter_upwards [hx, hy] with z h1 h2
  by_cases hfx : f x = f z
  · have hfy : f y ≠ f z := by rwa [← hfx]
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hfy))
    exact he.symm.trans hgxy.symm
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hfx))).symm

/-- For a measure-preserving antitone transformation on a total order, an antithetic pair
improves strictly on the independent-pair variance exactly when the observable is not
almost everywhere constant. -/
theorem variance_add_comp_antitone_div_two_lt_iff_not_ae_const {α : Type*} [LinearOrder α]
    [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {T : α → α}
    (hfm : Monotone f) (hf : MemLp f 2 μ) (hTm : Antitone T) (hT : MeasurePreserving T μ μ) :
    variance (fun x ↦ (f x + f (T x)) / 2) μ < variance f μ / 2 ↔
      ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c := by
  constructor
  · intro h ⟨c, hc⟩
    have hv := variance_congr (Y := fun _ ↦ c) hc
    have hzero : variance (fun _ : α ↦ c) μ = 0 := by
      simp [variance_eq_integral]
    rw [hv, hzero, zero_div] at h
    exact (variance_nonneg _ _).not_gt h
  · intro h
    rw [variance_add_comp_antitone_div_two_lt_iff hfm hf hTm hT]
    by_contra! hnull
    have hae : ∀ᵐ z ∂μ.prod μ, ¬ (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) < 0 := by
      rw [ae_iff]
      simpa only [not_not] using (nonpos_iff_eq_zero.mp hnull)
    have hxy : ∀ᵐ z ∂μ.prod μ, (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) = 0 := by
      filter_upwards [hae] with z hz
      have hn : ¬ (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) < 0 := by simpa using hz
      apply le_antisymm _ (le_of_not_gt hn)
      rcases le_total z.1 z.2 with he | he
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfm he))
          (sub_nonneg.mpr (hfm (hTm he)))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hfm he))
          (sub_nonpos.mpr (hfm (hTm he)))
    rcases ae_const_or_ae_const (g := f ∘ T) (Measure.ae_ae_of_ae_prod hxy) with he | ⟨c, hc⟩
    · exact h he
    · have h0 : IdentDistrib T id μ μ :=
        ⟨hT.measurable.aemeasurable, measurable_id.aemeasurable, by rw [hT.map_eq, Measure.map_id]⟩
      have h1 := h0.comp_of_aemeasurable (u := f) (by rw [hT.map_eq]; exact hf.aemeasurable)
      exact h ⟨c, h1.ae_snd (measurableSet_singleton c) hc⟩

end TauCeti.Probability
