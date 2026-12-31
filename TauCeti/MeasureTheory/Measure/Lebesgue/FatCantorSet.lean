/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet
import TauCeti.Topology.Instances.CantorSpace.Characterization
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import TauCeti.Topology.Order.IntermediateValue

/-!
# Fat Cantor sets

The copies of Cantor space in the unit interval have exactly the Lebesgue measures in
`[0, 1)` (`TauCeti.exists_subset_unitInterval_volume_eq_homeomorph_cantor_iff`).
The middle-thirds set realizes zero. The positive values give the *fat Cantor sets*
mentioned in the discussion of meagre sets in `Mathlib.MeasureTheory.Measure.OpenPos`.

More generally, a null-measurable set in a second countable conditionally complete
linear order contains a copy of Cantor space of any strictly smaller positive
measure, for a σ-finite Borel measure with null singletons. We cut a compact set
avoiding a countable dense set at a prescribed level using
`TauCeti.exists_setLIntegral_Iic_eq_and_forall_le_iff`. Mathlib's Cantor–Bendixson
decomposition removes a countable set, leaving a perfect set of the same measure to
which Brouwer's characterization applies.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

/-- A null-measurable set contains copies of Cantor space of every strictly smaller positive
measure. In particular, the ambient set may have infinite measure. -/
theorem MeasureTheory.NullMeasurableSet.exists_subset_measure_eq_homeomorph_cantor
    {X : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [SigmaFinite μ]
    [NullSingletonClass μ] {s : Set X} (hs : NullMeasurableSet s μ)
    {r : ℝ≥0∞} (hr : 0 < r) (hrs : r < μ s) :
    ∃ K ⊆ s, μ K = r ∧ Nonempty (K ≃ₜ (ℕ → Bool)) := by
  -- Avoid a dense null set so that every subset of the compact approximation has empty interior.
  obtain ⟨D, hD, hd⟩ := exists_countable_dense X
  obtain ⟨t, hts, ht, hte⟩ := hs.exists_measurable_subset_ae_eq
  have hlarge : r < μ (t \ D) := by
    rwa [measure_sdiff_null (hD.measure_zero μ), measure_congr hte]
  obtain ⟨u, hu, hut, hru, hfin⟩ :=
    μ.exists_subset_measure_lt_top (ht.diff hD.measurableSet) hlarge
  have : PolishSpace X := TauCeti.polishSpace_of_compactIccSpace X
  obtain ⟨C, hCu, hC, hrC⟩ := hu.exists_lt_isCompact hru
  have hCt := hCu.trans hut
  -- The cumulative mass restricted to C attains r before its maximum point.
  obtain ⟨b, hb⟩ := hC.exists_isGreatest (nonempty_of_measure_ne_zero (hr.trans hrC).ne')
  have htotal : ∫⁻ _ in Iic b, 1 ∂μ.restrict C = μ C := by
    rw [setLIntegral_one, Measure.restrict_apply measurableSet_Iic,
      inter_eq_self_of_subset_right hb.2]
  obtain ⟨x, -, hx, -⟩ := TauCeti.exists_setLIntegral_Iic_eq_and_forall_le_iff hr
    (hrC.trans_eq htotal.symm) (htotal.trans_ne (measure_lt_top_mono hCu hfin).ne)
  rw [setLIntegral_one, Measure.restrict_apply measurableSet_Iic] at hx
  -- Discard the countable part without changing the mass.
  obtain ⟨V, K, hV, hK, heq⟩ :=
    exists_countable_union_perfect_of_isClosed (isClosed_Iic (a := x) |>.inter hC.isClosed)
  have hKC : K ⊆ C := (subset_union_right.trans heq.ge).trans inter_subset_right
  have hmass : μ K = r := by
    rwa [heq, measure_congr (union_ae_eq_right_of_ae_eq_empty
      (ae_eq_empty.2 (hV.measure_zero μ)))] at hx
  refine ⟨K, fun y hy ↦ hts (hCt (hKC hy)).1, hmass,
    (TauCeti.nonempty_homeomorph_cantor_iff_of_metrizableSpace K).2
      ⟨nonempty_of_measure_ne_zero (hmass.trans_ne hr.ne'),
        hC.of_isClosed_subset hK.isClosed hKC, hK,
        TauCeti.isTotallyDisconnected_of_interior_eq_empty
          (interior_eq_empty_iff_dense_compl.2 ?_)⟩⟩
  exact hd.mono fun y hy hyK ↦ (hCt (hKC hyK)).2 hy

/-- A copy of Cantor space in the real unit interval can have any Lebesgue measure
strictly below one, and cannot have full measure. -/
theorem TauCeti.exists_subset_unitInterval_volume_eq_homeomorph_cantor_iff {r : ℝ≥0∞} :
    (∃ K ⊆ Icc (0 : ℝ) 1, volume K = r ∧ Nonempty (K ≃ₜ (ℕ → Bool))) ↔ r < 1 := by
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp
  constructor
  · rintro ⟨K, hsub, rfl, he⟩
    obtain ⟨-, hK, -, hint⟩ := (TauCeti.nonempty_homeomorph_cantor_iff_of_real K).1 he
    obtain ⟨x, hx, hxo⟩ := (interior_eq_empty_iff_dense_compl.1 hint).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.2 (zero_lt_one : (0 : ℝ) < 1))
    have hpos : 0 < volume (Icc (0 : ℝ) 1 \ K) :=
      lt_of_lt_of_le ((isOpen_Ioo.sdiff hK.isClosed).measure_pos volume ⟨x, hxo, hx⟩)
        (measure_mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self))
    rwa [measure_sdiff hsub hK.measurableSet.nullMeasurableSet hK.measure_ne_top,
      hvol, tsub_pos_iff_lt] at hpos
  · intro hr
    rcases eq_or_ne r 0 with rfl | h
    · exact ⟨cantorSet, cantorSet_subset_unitInterval, TauCeti.volume_cantorSet,
        ⟨cantorSetHomeomorphNatToBool⟩⟩
    exact measurableSet_Icc.nullMeasurableSet.exists_subset_measure_eq_homeomorph_cantor
      (pos_iff_ne_zero.2 h) (hr.trans_eq hvol.symm)
