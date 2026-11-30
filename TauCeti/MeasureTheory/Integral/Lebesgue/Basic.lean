/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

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
* `TauCeti.lintegral_eq_ite_of_forall_lt_top_eq_zero`,
  `TauCeti.setLIntegral_eq_ite_of_forall_lt_top_eq_zero`, and
  `TauCeti.setLIntegral_eq_of_forall_lt_top_eq_zero_of_eq_zero_iff`: on a `{0, ∞}`-valued
  measure (or set), any a.e. measurable, a.e. positive function has integral `0` on null sets and
  `∞` otherwise, so two a.e. measurable functions with the same a.e. zero set have equal set
  integrals.
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal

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

/-- If `μ` takes only the values `0` and `∞` on measurable sets, then any `μ`-a.e. measurable
function that is `μ`-a.e. positive has lower Lebesgue integral `0` when `μ Set.univ = 0` and `∞`
otherwise. -/
theorem lintegral_eq_ite_of_forall_lt_top_eq_zero
    (hzero : ∀ C, MeasurableSet C → μ C < ∞ → μ C = 0)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) (hgpos : ∀ᵐ x ∂μ, 0 < g x) :
    ∫⁻ x, g x ∂μ = if μ Set.univ = 0 then 0 else ∞ := by
  by_cases hμ0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [this]
  simp only [hμ0, ↓reduceIte]
  let C : ℕ → Set α := fun n ↦ {x | (n : ℝ≥0∞)⁻¹ ≤ hg.mk g x}
  have hCm (n : ℕ) : MeasurableSet (C n) := measurableSet_le measurable_const hg.measurable_mk
  have hCsub : ∀ᵐ x ∂μ, x ∈ ⋃ n, C n := by
    filter_upwards [hgpos, hg.ae_eq_mk] with x hpos hmk
    rw [hmk] at hpos
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have h_ne : ∃ n, μ (C n) ≠ 0 := by
    by_contra! hnull
    have hsub : Set.univ ≤ᵐ[μ] ⋃ n, C n := hCsub.mono fun _ hx _ ↦ hx
    have hunion : μ (⋃ n, C n) = 0 := measure_iUnion_null hnull
    exact hμ0 (le_antisymm ((measure_mono_ae hsub).trans hunion.le) bot_le)
  obtain ⟨n, hn⟩ := h_ne
  have hn_top : μ (C n) = ∞ := by
    by_contra hlt
    exact hn (hzero (C n) (hCm n) (lt_top_iff_ne_top.mpr hlt))
  have hposc : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  refine top_unique ?_
  calc
    (∞ : ℝ≥0∞) = (n : ℝ≥0∞)⁻¹ * μ (C n) := by rw [hn_top, ENNReal.mul_top hposc]
    _ ≤ ∫⁻ x in C n, hg.mk g x ∂μ := by
      simpa only [setLIntegral_const] using setLIntegral_mono' (hCm n) fun _ hx ↦ hx
    _ ≤ ∫⁻ x, hg.mk g x ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, g x ∂μ := lintegral_congr_ae hg.ae_eq_mk.symm

/-- If every measurable subset of `S` has measure either `0` or `∞`, then any function that is
a.e. measurable and a.e. positive on `μ.restrict S` has set Lebesgue integral `0` over `S` when
`μ S = 0` and `∞` otherwise. -/
theorem setLIntegral_eq_ite_of_forall_lt_top_eq_zero {S : Set α}
    (hS : MeasurableSet S) (hzero : ∀ C, MeasurableSet C → C ⊆ S → μ C < ∞ → μ C = 0)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) (hgpos : ∀ᵐ x ∂(μ.restrict S), 0 < g x) :
    ∫⁻ x in S, g x ∂μ = if μ S = 0 then 0 else ∞ := by
  have hzero' : ∀ C, MeasurableSet C → (μ.restrict S) C < ∞ → (μ.restrict S) C = 0 := by
    intro C hC hCt
    rw [Measure.restrict_apply hC] at hCt ⊢
    exact hzero (C ∩ S) (hC.inter hS) Set.inter_subset_right hCt
  simpa [Measure.restrict_apply .univ] using
    lintegral_eq_ite_of_forall_lt_top_eq_zero hzero' hg hgpos

/-- If every measurable subset of `S` has measure either `0` or `∞`, then any two functions that are
a.e. measurable on `μ.restrict S` and vanish on the same points `μ.restrict S`-almost everywhere
have the same set Lebesgue integral over `S`. -/
theorem setLIntegral_eq_of_forall_lt_top_eq_zero_of_eq_zero_iff {S : Set α}
    (hS : MeasurableSet S) (hzero : ∀ C, MeasurableSet C → C ⊆ S → μ C < ∞ → μ C = 0)
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u (μ.restrict S)) (hv : AEMeasurable v (μ.restrict S))
    (huv : ∀ᵐ x ∂(μ.restrict S), u x = 0 ↔ v x = 0) :
    ∫⁻ x in S, u x ∂μ = ∫⁻ x in S, v x ∂μ := by
  let T : Set α := {x | 0 < hu.mk u x}
  have hT : MeasurableSet T := measurableSet_lt measurable_const hu.measurable_mk
  rw [← lintegral_inter_add_sdiff u S hT, ← lintegral_inter_add_sdiff v S hT]
  congr 1
  · have hpos_u : ∀ᵐ x ∂(μ.restrict (S ∩ T)), 0 < u x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hu.ae_eq_mk,
        ae_restrict_mem (hS.inter hT)] with x hx hmem
      simpa [T, hx] using hmem.2
    have hpos_v : ∀ᵐ x ∂(μ.restrict (S ∩ T)), 0 < v x := by
      filter_upwards [hpos_u,
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left huv] with x hux heq
      exact pos_iff_ne_zero.mpr (mt heq.mpr hux.ne')
    have hzero_ST : ∀ C, MeasurableSet C → C ⊆ S ∩ T → μ C < ∞ → μ C = 0 :=
      fun C hC hCT hCt ↦ hzero C hC (hCT.trans Set.inter_subset_left) hCt
    rw [setLIntegral_eq_ite_of_forall_lt_top_eq_zero (hS.inter hT) hzero_ST
        (hu.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)) hpos_u,
      setLIntegral_eq_ite_of_forall_lt_top_eq_zero (hS.inter hT) hzero_ST
        (hv.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)) hpos_v]
  · have hu0 : ∀ᵐ x ∂(μ.restrict (S \ T)), u x = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hu.ae_eq_mk,
        ae_restrict_mem (hS.diff hT)] with x hx hmem
      simpa [T, hx] using hmem.2
    have hv0 : ∀ᵐ x ∂(μ.restrict (S \ T)), v x = 0 := by
      filter_upwards [hu0,
        ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset huv] with x hux heq
      exact heq.mp hux
    rw [lintegral_congr_ae hu0, lintegral_congr_ae hv0]

end TauCeti
