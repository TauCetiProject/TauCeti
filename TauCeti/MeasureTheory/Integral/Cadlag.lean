/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.Indicator

/-!
# Integrals over growing time windows are càdlàg

If sets `S u` eventually lie in a measurable set on which `g` is integrable, and every point
eventually lies in `S u` exactly when it lies in `S₀`, then the integrals of `g` over `S u` tend to
the integral over `S₀` (`MeasureTheory.tendsto_setIntegral_of_eventually_mem_iff`), by dominated
convergence.

For a measure `μ` on `ℝ≥0 × E`, a measurable set `B ⊆ E` and a function `g` integrable on every
window `(0, t] × B`, this makes the function `t ↦ ∫_{(0,t] × B} g dμ` càdlàg
(`MeasureTheory.isCadlag_setIntegral_Ioc_prod`), with left limit `∫_{(0,t) × B} g dμ` at `t`
(`MeasureTheory.tendsto_setIntegral_Ioc_prod_nhdsLT`). Its increment over `(s, t]` is the integral
over `(s, t] × B` (`MeasureTheory.setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod`). Applied to a
random measure, this makes the paths of a sum of marks of its points over `(0, t]` càdlàg.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Set integrals over pointwise converging sets.** If the sets `S u` eventually lie in a
measurable set `T` on which `g` is integrable, and every point eventually lies in `S u` exactly
when it lies in `S₀`, then the integrals of `g` over `S u` tend to the integral over `S₀`. -/
theorem tendsto_setIntegral_of_eventually_mem_iff {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated] {S : ι → Set α} {S₀ T : Set α}
    {g : α → F} (hS : ∀ u, MeasurableSet (S u)) (hS₀ : MeasurableSet S₀) (hT : MeasurableSet T)
    (hg : IntegrableOn g T μ) (hST : ∀ᶠ u in l, S u ⊆ T)
    (h : ∀ p, ∀ᶠ u in l, (p ∈ S u ↔ p ∈ S₀)) :
    Tendsto (fun u ↦ ∫ p in S u, g p ∂μ) l (𝓝 (∫ p in S₀, g p ∂μ)) := by
  simp_rw [← integral_indicator (hS _), ← integral_indicator hS₀]
  exact tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖T.indicator g p‖)
    (hST.mono fun u hu ↦ ((hg.mono_set hu).integrable_indicator (hS u)).aestronglyMeasurable)
    (hST.mono fun u hu ↦ .of_forall fun p ↦ norm_indicator_le_of_subset hu g p)
    (hg.integrable_indicator hT).norm
    (.of_forall fun p ↦ tendsto_indicator_apply_of_eventually_mem_iff (h p))

variable {E : Type*} [MeasurableSpace E] {μ : Measure (ℝ≥0 × E)} {g : ℝ≥0 × E → F} {B : Set E}

/-- The integral of `g` over the window `(0, u] × B` tends to the integral over `(0, t) × B` as
`u` increases to `t`. -/
theorem tendsto_setIntegral_Ioc_prod_nhdsLT (hB : MeasurableSet B) {t : ℝ≥0}
    (hg : IntegrableOn g (Ioc 0 t ×ˢ B) μ) :
    Tendsto (fun u ↦ ∫ p in Ioc 0 u ×ˢ B, g p ∂μ) (𝓝[<] t)
      (𝓝 (∫ p in Ioo 0 t ×ˢ B, g p ∂μ)) := by
  refine tendsto_setIntegral_of_eventually_mem_iff (fun _ ↦ measurableSet_Ioc.prod hB)
    (measurableSet_Ioo.prod hB) (measurableSet_Ioc.prod hB) hg ?_ fun p ↦ ?_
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
  refine tendsto_setIntegral_of_eventually_mem_iff (fun _ ↦ measurableSet_Ioc.prod hB)
    (measurableSet_Ioc.prod hB) (measurableSet_Ioc.prod hB) (hg (t + 1)) ?_ fun p ↦ ?_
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

end MeasureTheory
