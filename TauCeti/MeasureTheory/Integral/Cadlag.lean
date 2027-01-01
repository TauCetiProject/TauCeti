/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Integrals and càdlàg functions

## Integrals over growing time windows are càdlàg

For a measure `μ` on `ℝ≥0 × E`, a measurable set `B ⊆ E` and a function `g` integrable on every
window `(0, t] × B`, dominated convergence over pointwise converging sets
(`MeasureTheory.tendsto_setIntegral_of_eventually_mem_iff`) makes the function
`t ↦ ∫_{(0,t] × B} g dμ` càdlàg (`MeasureTheory.isCadlag_setIntegral_Ioc_prod`), with left limit
`∫_{(0,t) × B} g dμ` at `t` (`MeasureTheory.tendsto_setIntegral_Ioc_prod_nhdsLT`). Its jump at
`t > 0` is the integral over the slice `{t} × B`
(`MeasureTheory.setIntegral_Ioc_prod_sub_leftLim`), and its increment over `(s, t]` is the integral
over `(s, t] × B` (`MeasureTheory.setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod`); for `g = 1` this
is the increment of the measure of the window
(`MeasureTheory.measureReal_Ioc_prod_sub_measureReal_Ioc_prod`), with a version for the windows
`(r, r' ∧ t] × B` cut out of a rectangle
(`MeasureTheory.measureReal_Ioc_min_prod_sub_measureReal_Ioc_min_prod`). The integral over
`(0, t] × E` of a constant on the rectangle `(r, r'] × B` is that constant times the measure of such
a window (`MeasureTheory.setIntegral_Ioc_prod_univ_indicator_mul_const_mul_indicator`). Applied to a
random measure, càdlàg window integrals make the paths of a sum of marks of its points over `(0, t]`
càdlàg.

Integrals over the windows `(s, s + t] × B` are integrals over `(0, t] × B` against the measure
moved to the left by `s` (`MeasureTheory.setIntegral_Ioc_prod_map_sub`), and similarly for the
masses of these windows (`MeasureTheory.Measure.map_prodMap_sub_Ioc_prod`).

If `μ` has no mass at time `0`, the windows `[0, t] × B` and `(0, t] × B` have the same measure,
also after removing a null set of marks from `B`
(`MeasureTheory.measure_Iic_prod_eq_measure_Ioc_prod_sdiff`). If `μ` is finite on the windows
`[0, t] × B` with `ν B < ∞`, for a σ-finite measure `ν` on `E`, then `μ` is σ-finite
(`MeasureTheory.sigmaFinite_of_measure_Iic_prod_lt_top`).

## Integrability of the left values

The left values `w(s-)` of a càdlàg function `w` on a linear order whose closed intervals are
compact are integrable on `(a, t]` against every measure which is finite on `(a, t]`
(`IsCadlag.integrableOn_Ioc_of_tendsto_coe_Iio`). They are described, as in
`TauCeti.Topology.Order.Cadlag`, by a function `w'` with
`Tendsto (fun x : Iio s ↦ w x) atTop (𝓝 (w' s))` for `s ∈ (a, t]`.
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

/-- When `g` is integrable on `(0, t] × B`, the jump of `u ↦ ∫_{(0,u] × B} g dμ` at the time
`t > 0` is the integral of `g` over the slice `{t} × B`. -/
theorem setIntegral_Ioc_prod_sub_leftLim (hB : MeasurableSet B) {t : ℝ≥0} (ht : 0 < t)
    (hg : IntegrableOn g (Ioc 0 t ×ˢ B) μ) :
    ∫ p in Ioc 0 t ×ˢ B, g p ∂μ - Function.leftLim (fun u ↦ ∫ p in Ioc 0 u ×ˢ B, g p ∂μ) t =
      ∫ p in {t} ×ˢ B, g p ∂μ := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hU : Ioc 0 t ×ˢ B = Ioo 0 t ×ˢ B ∪ {t} ×ˢ B := by
    rw [← union_prod, Ioo_union_right ht]
  rw [leftLim_eq_of_tendsto (tendsto_setIntegral_Ioc_prod_nhdsLT hB hg)]
  rw [hU] at hg ⊢
  rw [setIntegral_union (Disjoint.set_prod_left (by simp) _ _)
    ((measurableSet_singleton t).prod hB) (hg.mono_set subset_union_left)
    (hg.mono_set subset_union_right), add_sub_cancel_left]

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

/-- The integral over `(0, t] × B` against the measure `μ` moved to the left by `s` in time is an
integral over `(s, s + t] × B` against `μ`. -/
theorem setIntegral_Ioc_prod_map_sub (hB : MeasurableSet B) (s t : ℝ≥0)
    (hg : AEStronglyMeasurable g (μ.map (Prod.map (· - s) id))) :
    ∫ p in Ioc 0 t ×ˢ B, g p ∂μ.map (Prod.map (· - s) id) =
      ∫ p in Ioc s (s + t) ×ˢ B, g (p.1 - s, p.2) ∂μ := by
  have hσ : Measurable (Prod.map (· - s) id : ℝ≥0 × E → ℝ≥0 × E) :=
    (by fun_prop : Measurable fun u : ℝ≥0 ↦ u - s).prodMap measurable_id
  have hpre : Prod.map (· - s) id ⁻¹' (Ioc 0 t ×ˢ B) = Ioc s (s + t) ×ˢ B := by
    ext ⟨u, r⟩
    simp [add_comm s t]
  rw [setIntegral_map (measurableSet_Ioc.prod hB) hg hσ.aemeasurable, hpre]
  simp only [Prod.map_apply', id_eq]

/-- The measure `μ` moved to the left by `s` in time gives the window `(0, t] × B` the mass which
`μ` gives to `(s, s + t] × B`, also if `B` is not measurable. -/
theorem Measure.map_prodMap_sub_Ioc_prod (μ : Measure (ℝ≥0 × E)) (s t : ℝ≥0) (B : Set E) :
    μ.map (Prod.map (· - s) id) (Ioc 0 t ×ˢ B) = μ (Ioc s (s + t) ×ˢ B) := by
  have hσ : Measurable (Prod.map (· - s) id : ℝ≥0 × E → ℝ≥0 × E) :=
    (by fun_prop : Measurable fun u : ℝ≥0 ↦ u - s).prodMap measurable_id
  refine le_antisymm ?_ ((measure_mono ?_).trans (Measure.le_map_apply hσ.aemeasurable _))
  · -- Move a measurable hull `W` of `(s, s + t] × B` to the left, after removing the times `≤ s`.
    let W := toMeasurable μ (Ioc s (s + t) ×ˢ B)
    have hM : MeasurableSet (Prod.map (s + ·) id ⁻¹' W ∩ Ioi 0 ×ˢ univ) :=
      (((measurable_const_add s).prodMap measurable_id)
        (measurableSet_toMeasurable _ _)).inter (measurableSet_Ioi.prod .univ)
    calc μ.map (Prod.map (· - s) id) (Ioc 0 t ×ˢ B)
        ≤ μ.map (Prod.map (· - s) id) (Prod.map (s + ·) id ⁻¹' W ∩ Ioi 0 ×ˢ univ) :=
          measure_mono fun p ⟨hp, hpB⟩ ↦ ⟨subset_toMeasurable _ _
            ⟨⟨lt_add_of_pos_right s hp.1, add_le_add_right hp.2 s⟩, hpB⟩, hp.1, mem_univ _⟩
      _ ≤ μ W := by
          rw [Measure.map_apply hσ hM]
          refine measure_mono fun p ⟨hpW, hp, _⟩ ↦ ?_
          have hs : s + (p.1 - s) = p.1 := add_tsub_cancel_of_le (tsub_pos_iff_lt.1 hp).le
          simpa only [mem_preimage, Prod.map_apply', id_eq, hs] using hpW
      _ = μ (Ioc s (s + t) ×ˢ B) := measure_toMeasurable _
  · exact fun p ⟨hp, hpB⟩ ↦ ⟨⟨tsub_pos_of_lt hp.1, tsub_le_iff_left.2 hp.2⟩, hpB⟩

/-- When `(0, t] × B` has finite measure, the increment of `u ↦ μ ((0, u] × B)` over `(s, t]` is the
measure of `(s, t] × B`. -/
theorem measureReal_Ioc_prod_sub_measureReal_Ioc_prod (hB : MeasurableSet B) {s t : ℝ≥0}
    (hst : s ≤ t) (hμ : μ (Ioc 0 t ×ˢ B) < ∞) :
    μ.real (Ioc 0 t ×ˢ B) - μ.real (Ioc 0 s ×ˢ B) = μ.real (Ioc s t ×ˢ B) := by
  simpa using setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod (g := fun _ ↦ (1 : ℝ)) hB hst
    (integrableOn_const hμ.ne)

/-- When `(r, r' ∧ t] × B` has finite measure, the increment of `u ↦ μ ((r, r' ∧ u] × B)` over
`(s, t]` is the measure of `(r ∨ s, r' ∧ t] × B`, the part of `(r, r'] × B` in the times
`(s, t]`. -/
theorem measureReal_Ioc_min_prod_sub_measureReal_Ioc_min_prod (hB : MeasurableSet B)
    {r r' s t : ℝ≥0} (hst : s ≤ t) (hμ : μ (Ioc r (min r' t) ×ˢ B) ≠ ∞) :
    μ.real (Ioc r (min r' t) ×ˢ B) - μ.real (Ioc r (min r' s) ×ˢ B) =
      μ.real (Ioc (max r s) (min r' t) ×ˢ B) := by
  have hU : Ioc r (min r' t) ×ˢ B = Ioc r (min r' s) ×ˢ B ∪ Ioc (max r s) (min r' t) ×ˢ B := by
    rw [← union_prod]
    congr 1
    ext x
    simp only [mem_union, mem_Ioc, le_min_iff, max_lt_iff]
    grind
  have hd : Disjoint (Ioc r (min r' s) ×ˢ B) (Ioc (max r s) (min r' t) ×ˢ B) :=
    (Ioc_disjoint_Ioc_of_le ((min_le_right _ _).trans (le_max_right _ _))).set_prod_left _ _
  rw [hU] at hμ ⊢
  rw [measureReal_union hd (measurableSet_Ioc.prod hB)
    (measure_ne_top_of_subset subset_union_left hμ)
    (measure_ne_top_of_subset subset_union_right hμ), add_sub_cancel_left]

/-- The integral over `(0, t] × E` of the function `1_{(r, r']}(s) c 1_B(y)`, a constant on a
rectangle, is `c μ((r, r' ∧ t] × B)`. -/
theorem setIntegral_Ioc_prod_univ_indicator_mul_const_mul_indicator (μ : Measure (ℝ≥0 × E))
    (r r' t : ℝ≥0) (c : ℝ) (hB : MeasurableSet B) :
    ∫ z in Ioc 0 t ×ˢ univ, (Ioc r r').indicator 1 z.1 * c * B.indicator 1 z.2 ∂μ =
      c * μ.real (Ioc r (min r' t) ×ˢ B) := by
  have hf : (fun z : ℝ≥0 × E ↦ (Ioc r r').indicator 1 z.1 * c * B.indicator 1 z.2) =
      fun z ↦ c * (Ioc r r' ×ˢ B).indicator 1 z := by
    ext ⟨s, y⟩
    rw [indicator_prod_one]
    ring
  rw [hf, integral_const_mul, integral_indicator_one (measurableSet_Ioc.prod hB),
    measureReal_restrict_apply (measurableSet_Ioc.prod hB), prod_inter_prod, Ioc_inter_Ioc,
    inter_univ, sup_of_le_left zero_le]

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

/-- A measure on `ℝ≥0 × E` which is finite on the windows `[0, t] × B` with `B` measurable and
`ν B < ∞`, for a σ-finite measure `ν`, is σ-finite. It may charge time `0`. -/
theorem sigmaFinite_of_measure_Iic_prod_lt_top {ν : Measure E} [SigmaFinite ν]
    (h : ∀ (t : ℝ≥0) (B : Set E), MeasurableSet B → ν B < ∞ → μ (Iic t ×ˢ B) < ∞) :
    SigmaFinite μ := by
  refine ⟨⟨⟨fun n : ℕ ↦ Iic (n : ℝ≥0) ×ˢ spanningSets ν n, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · exact h n _ (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top ν n)
  · rw [iUnion_prod_of_monotone (fun _ _ h ↦ Iic_subset_Iic.2 (Nat.cast_le.2 h))
        (monotone_spanningSets ν),
      iUnion_Iic_of_not_bddAbove_range (not_bddAbove_of_tendsto_atTop tendsto_natCast_atTop_atTop),
      iUnion_spanningSets, univ_prod_univ]

end MeasureTheory

open MeasureTheory in
/-- **The left values of a càdlàg function are integrable** on `(a, t]` against every measure which
is finite on `(a, t]`. The closed intervals of the time set are assumed to be compact, but its
topology need not be second countable. For a vector measure, see
`IsCadlag.vectorMeasure_integrableOn_Ioc_of_tendsto_coe_Iio`. -/
theorem IsCadlag.integrableOn_Ioc_of_tendsto_coe_Iio {X E : Type*}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [CompactIccSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {a t : X} {w w' : X → E} (hw : IsCadlag w)
    (hw' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ w x) atTop (𝓝 (w' s))) {ν : Measure X}
    (hν : ν (Ioc a t) ≠ ⊤) : IntegrableOn w' (Ioc a t) ν := by
  classical
  have : IsFiniteMeasure (ν.restrict (Ioc a t)) := isFiniteMeasure_restrict.2 hν
  -- `w'` is a uniform limit on `(a, t]` of step functions on finite grids.
  refine integrable_of_forall_exists_norm_sub_le fun ε hε ↦ ?_
  obtain ⟨P, haP, htP, hP⟩ := hw.exists_finset_forall_gridNext_dist_le hw' hε
  refine ⟨fun x ↦ ∑ s ∈ {s ∈ P | s ∈ Ico a t}, (Ioc s (P.gridNext s)).indicator (fun _ ↦ w s) x,
    integrable_finsetSum _ fun s _ ↦ (integrable_const _).indicator measurableSet_Ioc,
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_⟩
  rw [← Finset.biUnion_Ioc_gridNext haP htP] at hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  have hsP := Finset.mem_filter.1 hs
  dsimp only
  rw [Finset.sum_indicator_apply_of_mem
    (P.pairwiseDisjoint_Ioc_gridNext.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    hs hxs, ← dist_eq_norm]
  exact (hP s hsP.1 hsP.2).2 x hxs
