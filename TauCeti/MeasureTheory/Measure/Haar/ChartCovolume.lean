/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.SmallSets
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.Filter.ENNReal

/-!
# The covolume of a chart

Suppose that a probability measure in local coordinates is the volume
measure divided by the total volume of the orbit. If the volume density
at the origin is one, the ratio of coordinate volume to probability
converges to this total volume on shrinking compact neighborhoods.

We use the upper limit of the ratios. It obeys the change of variables
formula even before one proves that the density is continuous. A linear
change of coordinates takes compact neighborhoods to compact neighborhoods.
Using all of them avoids a restriction on the shape of their images.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Notation 2.15.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [TopologicalSpace E]

/-- Compact neighborhoods of `x` that shrink to `x`, with no restriction on shape. -/
def shrinkingCompactNhds (x : E) : Filter (Set E) :=
  (𝓝 x).smallSets ⊓ 𝓟 {s | IsCompact s ∧ s ∈ 𝓝 x}

theorem eventually_shrinkingCompactNhds {x : E} {p : Set E → Prop} :
    (∀ᶠ s in shrinkingCompactNhds x, p s) ↔
      ∃ U ∈ 𝓝 x, ∀ s ⊆ U, IsCompact s → s ∈ 𝓝 x → p s := by
  simp only [shrinkingCompactNhds, eventually_inf_principal, eventually_smallSets,
    mem_ofPred_eq, and_imp]

instance [LocallyCompactSpace E] (x : E) : NeBot (shrinkingCompactNhds x) := by
  apply forall_mem_nonempty_iff_neBot.mp
  intro S hS
  obtain ⟨U, hu, h⟩ := eventually_shrinkingCompactNhds.mp (show ∀ᶠ s in
    shrinkingCompactNhds x, s ∈ S from hS)
  obtain ⟨K, hk, hku, hc⟩ := LocallyCompactSpace.local_compact_nhds x U hu
  exact ⟨K, h K hku hc hk⟩

end TauCeti

open TauCeti

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

private theorem tendsto_image_shrinkingCompactNhds (e : E ≃ₜ F) (x : E) :
    Tendsto (image e) (shrinkingCompactNhds x) (shrinkingCompactNhds (e x)) := by
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨V, hv, h⟩ := eventually_shrinkingCompactNhds.mp (show ∀ᶠ s in
    shrinkingCompactNhds (e x), s ∈ S from hS)
  exact eventually_shrinkingCompactNhds.mpr ⟨e ⁻¹' V, e.continuous.continuousAt hv,
    fun s hs hc hn ↦ h _ (image_subset_iff.mpr hs) (hc.image e.continuous)
      (e.isOpenMap.image_mem_nhds hn)⟩

/-- Taking images under a homeomorphism transports the full filter of compact neighborhoods. -/
theorem Homeomorph.map_shrinkingCompactNhds (e : E ≃ₜ F) (x : E) :
    Filter.map (Set.image e) (shrinkingCompactNhds x) = shrinkingCompactNhds (e x) := by
  refine map_eq_of_inverse (Set.image e.symm) ?_ (tendsto_image_shrinkingCompactNhds e x) ?_
  · funext s
    simp only [Function.comp_apply, image_image, Homeomorph.apply_symm_apply, image_id', id_eq]
  · simpa only [Homeomorph.symm_apply_apply] using
      tendsto_image_shrinkingCompactNhds e.symm (e x)

namespace MeasureTheory

variable [MeasurableSpace E] [OpensMeasurableSpace E] [T2Space E]
  {m : Measure E} [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m]
  {f : E → ℝ≥0∞} {x : E}

/-- The mean of a function continuous at `x` converges to its value on arbitrary
shrinking compact neighborhoods. This also holds at an infinite value. -/
theorem _root_.ContinuousAt.tendsto_setLAverage_shrinkingCompactNhds (hf : ContinuousAt f x)
    (m : Measure E) [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m] :
    Tendsto (fun s ↦ ⨍⁻ y in s, f y ∂m) (shrinkingCompactNhds x) (𝓝 (f x)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c, hbc, hc⟩ := exists_between hb
    refine eventually_shrinkingCompactNhds.mpr
      ⟨{y | c < f y}, hf (lt_mem_nhds hc), fun s hs hk hn ↦ hbc.trans_le ?_⟩
    rw [← setLAverage_const (m.measure_pos_of_mem_nhds hn).ne' hk.measure_lt_top.ne c]
    exact laverage_mono_ae ((ae_restrict_mem hk.measurableSet).mono fun y hy ↦
      (show c < f y from hs hy).le)
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    refine eventually_shrinkingCompactNhds.mpr
      ⟨{y | f y < c}, hf (gt_mem_nhds hc), fun s hs hk hn ↦ lt_of_le_of_lt ?_ hcb⟩
    rw [← setLAverage_const (m.measure_pos_of_mem_nhds hn).ne' hk.measure_lt_top.ne c]
    exact laverage_mono_ae ((ae_restrict_mem hk.measurableSet).mono fun y hy ↦
      (show f y < c from hs hy).le)

namespace Measure

variable {X : Type*} [MeasurableSpace X]

/-- Coordinate volume per unit of mass near a point of a chart. -/
@[expose]
noncomputable def chartCovolume (m : Measure E) (μ : Measure X) (φ : E → X) (x : E) : ℝ≥0∞ :=
  limsup (fun s ↦ m s / μ (φ '' s)) (shrinkingCompactNhds x)

/-- With a continuous local density, the chart covolume is its reciprocal at the center. -/
theorem chartCovolume_eq_inv_of_continuousAt [LocallyCompactSpace E]
    (μ : Measure X) (φ : E → X) (hf : ContinuousAt f x)
    (h : ∀ᶠ s in shrinkingCompactNhds x, μ (φ '' s) = ∫⁻ y in s, f y ∂m) :
    m.chartCovolume μ φ x = (f x)⁻¹ := by
  have ht := (hf.tendsto_setLAverage_shrinkingCompactNhds m).inv
  apply Tendsto.limsup_eq
  apply ht.congr'
  obtain ⟨U, hu, hU⟩ := eventually_shrinkingCompactNhds.mp h
  refine eventually_shrinkingCompactNhds.mpr ⟨U, hu, fun s hs hc hn ↦ ?_⟩
  dsimp only
  rw [setLAverage_eq, ENNReal.inv_div (.inl hc.measure_lt_top.ne)
    (.inl (m.measure_pos_of_mem_nhds hn).ne'), hU s hs hc hn]

end Measure
end MeasureTheory

namespace MeasureTheory.Measure

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] [MeasurableSpace Y]

/-- Changing coordinates by `T` multiplies chart covolume by the absolute determinant.
A measurable equivalence on the target transports both the chart and the measure. -/
theorem chartCovolume_map (m : Measure V) [m.IsAddHaarMeasure] (μ : Measure X)
    (e : X ≃ᵐ Y) (T : V ≃ₗ[ℝ] V) (φ : V → X) (ψ : V → Y)
    (h : ∀ v, ψ (T v) = e (φ v)) :
    m.chartCovolume (μ.map e) ψ 0 =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| * m.chartCovolume μ φ 0 := by
  have hm : Filter.map (image T) (shrinkingCompactNhds 0) = shrinkingCompactNhds (0 : V) := by
    exact (T.toContinuousLinearEquiv.toHomeomorph.map_shrinkingCompactNhds 0).trans
      (congrArg shrinkingCompactNhds (T.map_zero))
  unfold chartCovolume
  rw [← hm, ← limsup_comp, hm, ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  apply limsup_congr
  filter_upwards with s
  have he : ψ '' (T '' s) = e '' (φ '' s) := by simp only [image_image, h]
  have hv : m (T '' s) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * m s :=
    m.addHaar_image_linearMap T.toLinearMap s
  simp only [Function.comp_apply, hv, he, MeasurableEquiv.map_apply,
    preimage_image_eq _ e.injective, div_eq_mul_inv, mul_assoc]

end MeasureTheory.Measure
