/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals over growing time windows are càdlàg

For a measure `μ` on `ℝ≥0 × E`, a measurable set `B ⊆ E` and a function `g` integrable on every
window `(0, t] × B`, dominated convergence over pointwise converging sets
(`MeasureTheory.tendsto_setIntegral_of_eventually_mem_iff`) makes the function
`t ↦ ∫_{(0,t] × B} g dμ` càdlàg (`MeasureTheory.isCadlag_setIntegral_Ioc_prod`), with left limit
`∫_{(0,t) × B} g dμ` at `t` (`MeasureTheory.tendsto_setIntegral_Ioc_prod_nhdsLT`). Its increment
over `(s, t]` is the integral over `(s, t] × B`
(`MeasureTheory.setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod`); for `g = 1` this is the increment
of the measure of the window (`MeasureTheory.measureReal_Ioc_prod_sub_measureReal_Ioc_prod`).
Applied to a random measure, this makes the paths of a sum of marks of its points over `(0, t]`
càdlàg.

An integral over a rectangle `S × B` is the integral over the strip `S × E` with the function of the
mark replaced by its product with the indicator of `B`
(`MeasureTheory.setIntegral_prod_eq_setIntegral_prod_univ_indicator`).

If `μ` has no mass at time `0`, the windows `[0, t] × B` and `(0, t] × B` have the same measure,
also after removing a null set of marks from `B`
(`MeasureTheory.measure_Iic_prod_eq_measure_Ioc_prod_sdiff`).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [MeasurableSpace E] {μ : Measure (ℝ≥0 × E)} {g : ℝ≥0 × E → F} {B : Set E}

/-- The integral of `g` over the window `(0, u] × B` tends to the integral over `(0, t) × B` as
`u` increases to `t`. -/
theorem tendsto_setIntegral_Ioc_prod_nhdsLT (hB : MeasurableSet B) {t : ℝ≥0}
    (hg : IntegrableOn g (Ioc 0 t ×ˢ B) μ) :
    Tendsto (fun u ↦ ∫ p in Ioc 0 u ×ˢ B, g p ∂μ) (𝓝[<] t)
      (𝓝 (∫ p in Ioo 0 t ×ˢ B, g p ∂μ)) := by
  refine tendsto_setIntegral_of_eventually_mem_iff (.of_forall fun _ ↦ measurableSet_Ioc.prod hB)
    (measurableSet_Ioo.prod hB) (measurableSet_Ioc.prod hB) hg ?_ (.of_forall fun p ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
    exact prod_mono (Ioc_subset_Ioc_right hu.le) subset_rfl
  · rcases lt_or_ge p.1 t with h | h
    · filter_upwards [Ioo_mem_nhdsLT h] with u hu
      simp only [mem_prod, mem_Ioc, mem_Ioo]
      exact ⟨fun h' ↦ ⟨⟨h'.1.1, h⟩, h'.2⟩, fun h' ↦ ⟨⟨h'.1.1, hu.1.le⟩, h'.2⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
      simp only [mem_prod, mem_Ioc, mem_Ioo]
      exact ⟨fun h' ↦ absurd (h'.1.2.trans_lt hu) (not_lt.2 h),
        fun h' ↦ absurd h'.1.2 (not_lt.2 h)⟩

/-- **Integrals over growing time windows are càdlàg.** For a measure `μ` on `ℝ≥0 × E` and a
function `g` integrable on every `(0, t] × B`, the function `t ↦ ∫_{(0,t] × B} g dμ` is càdlàg.
Its left limit at `t` is given by `MeasureTheory.tendsto_setIntegral_Ioc_prod_nhdsLT`. -/
theorem isCadlag_setIntegral_Ioc_prod (hB : MeasurableSet B)
    (hg : ∀ t, IntegrableOn g (Ioc 0 t ×ˢ B) μ) :
    IsCadlag fun t ↦ ∫ p in Ioc 0 t ×ˢ B, g p ∂μ := by
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, tendsto_setIntegral_Ioc_prod_nhdsLT hB (hg t)⟩⟩
  refine tendsto_setIntegral_of_eventually_mem_iff (.of_forall fun _ ↦ measurableSet_Ioc.prod hB)
    (measurableSet_Ioc.prod hB) (measurableSet_Ioc.prod hB) (hg (t + 1)) ?_
    (.of_forall fun p ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_one t)] with u hu
    exact prod_mono (Ioc_subset_Ioc_right hu.2.le) subset_rfl
  · rcases le_or_gt p.1 t with h | h
    · filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
      simp only [mem_prod, mem_Ioc]
      exact ⟨fun h' ↦ ⟨⟨h'.1.1, h⟩, h'.2⟩, fun h' ↦ ⟨⟨h'.1.1, h.trans hu.le⟩, h'.2⟩⟩
    · filter_upwards [Ioo_mem_nhdsGT h] with u hu
      simp only [mem_prod, mem_Ioc]
      exact ⟨fun h' ↦ absurd h'.1.2 (not_le.2 hu.2), fun h' ↦ absurd h'.1.2 (not_le.2 h)⟩

/-- When `g` is integrable on `(0, t] × B`, the increment of `u ↦ ∫_{(0,u] × B} g dμ` over
`(s, t]` is the integral of `g` over `(s, t] × B`. -/
theorem setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod (hB : MeasurableSet B) {s t : ℝ≥0}
    (hst : s ≤ t) (hg : IntegrableOn g (Ioc 0 t ×ˢ B) μ) :
    ∫ p in Ioc 0 t ×ˢ B, g p ∂μ - ∫ p in Ioc 0 s ×ˢ B, g p ∂μ = ∫ p in Ioc s t ×ˢ B, g p ∂μ := by
  have hU : Ioc 0 t ×ˢ B = Ioc 0 s ×ˢ B ∪ Ioc s t ×ˢ B := by
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc zero_le hst]
  rw [hU] at hg ⊢
  rw [setIntegral_union ((Ioc_disjoint_Ioc_of_le le_rfl).set_prod_left _ _)
    (measurableSet_Ioc.prod hB) (hg.mono_set subset_union_left) (hg.mono_set subset_union_right),
    add_sub_cancel_left]

/-- When `(0, t] × B` has finite measure, the increment of `u ↦ μ ((0, u] × B)` over `(s, t]` is the
measure of `(s, t] × B`. -/
theorem measureReal_Ioc_prod_sub_measureReal_Ioc_prod (hB : MeasurableSet B) {s t : ℝ≥0}
    (hst : s ≤ t) (hμ : μ (Ioc 0 t ×ˢ B) < ∞) :
    μ.real (Ioc 0 t ×ˢ B) - μ.real (Ioc 0 s ×ˢ B) = μ.real (Ioc s t ×ˢ B) := by
  simpa using setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod (g := fun _ ↦ (1 : ℝ)) hB hst
    (integrableOn_const hμ.ne)

/-- The integral over `S × B` of a function `f` of the second coordinate is the integral over
`S × E` of `f` times the indicator of `B`. -/
theorem setIntegral_prod_eq_setIntegral_prod_univ_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × E)) (S : Set α) (hB : MeasurableSet B) (f : E → F) :
    ∫ p in S ×ˢ B, f p.2 ∂μ = ∫ p in S ×ˢ univ, B.indicator f p.2 ∂μ := by
  simp only [← indicator_comp_right (s := B) (g := f) Prod.snd]
  rw [setIntegral_indicator (measurable_snd hB), ← univ_prod, prod_inter_prod, inter_univ,
    univ_inter]
  rfl

/-- For a measure without mass at time `0` or at the marks in `N`, these may be left out of the
window `[0, t] × A`. -/
theorem measure_Iic_prod_eq_measure_Ioc_prod_sdiff {N : Set E} (h0 : μ ({0} ×ˢ univ) = 0)
    (hN : μ (univ ×ˢ N) = 0) (t : ℝ≥0) (A : Set E) :
    μ (Iic t ×ˢ A) = μ (Ioc 0 t ×ˢ (A \ N)) := by
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, measure_eq_zero_iff_ae_notMem.1 hN]
    with p hp hp'
  simp only [mem_prod, mem_singleton_iff, mem_univ, and_true, true_and] at hp hp'
  simp [hp, hp', pos_iff_ne_zero]

end MeasureTheory
