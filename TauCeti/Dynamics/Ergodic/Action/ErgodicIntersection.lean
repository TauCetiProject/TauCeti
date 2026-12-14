/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Topology.Order.IsLUB

/-!
# Positive intersections under ergodic actions

A countable subfamily of any family of measurable sets has a union that contains
each set up to a null set. For the translates of a set of positive measure,
ergodicity makes this union conull. This argument needs no topology on the group.
-/

public section

open Set Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- A countable union of members of a family covers each member almost everywhere.
The exceptional null set can depend on the member. -/
theorem exists_countable_ae_subset_biUnion {ι : Type*} (s : ι → Set X)
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∃ t : Set ι, t.Countable ∧ ∀ i, s i ≤ᵐ[μ] ⋃ j ∈ t, s j := by
  let V (t : Set ι) := μ.toFinite (⋃ j ∈ t, s j)
  let R := V '' {t : Set ι | t.Countable}
  have hR : R.Nonempty := ⟨_, ∅, countable_empty, rfl⟩
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sSup hR (OrderTop.bddAbove _)
  choose t ht he using hmem
  let T := ⋃ n, t n
  have hT : T.Countable := countable_iUnion ht
  have hm : NullMeasurableSet (⋃ j ∈ T, s j) μ.toFinite :=
    NullMeasurableSet.biUnion hT fun i _ ↦ (hs i).mono_ac (toFinite_absolutelyContinuous μ)
  have hmax : sSup R ≤ V T := by
    refine le_of_tendsto hu (.of_forall fun n ↦ ?_)
    rw [← he n]
    exact measure_mono (biUnion_subset_biUnion_left (subset_iUnion t n))
  refine ⟨T, hT, fun i ↦ ?_⟩
  have hle : V (insert i T) ≤ V T :=
    (le_sSup (s := R) ⟨_, hT.insert i, rfl⟩).trans hmax
  have heq := ae_eq_of_subset_of_measure_ge
    (biUnion_subset_biUnion_left (subset_insert i T)) hle hm (measure_ne_top _ _)
  rw [ae_toFinite] at heq
  filter_upwards [heq] with x hx hxi
  exact (show (x ∈ ⋃ j ∈ T, s j) ↔ x ∈ ⋃ j ∈ insert i T, s j from hx).mpr
    (mem_iUnion₂.mpr ⟨i, mem_insert i T, hxi⟩)

variable (G : Type*) [Group G] [MulAction G X] [MeasurableConstSMul G X]
  [ErgodicSMul G X μ]

/-- Countably many translates of a set of positive measure cover almost every point. -/
theorem exists_countable_smul_cover_ae {B : Set X} (hb : μ B ≠ 0)
    (hm : NullMeasurableSet B μ) :
    ∃ t : Set G, t.Countable ∧ ∀ᵐ x ∂μ, ∃ g ∈ t, g • x ∈ B := by
  let s (g : G) := (g • ·) ⁻¹' B
  have hs (g : G) : NullMeasurableSet (s g) μ :=
    hm.preimage (measurePreserving_smul g μ).quasiMeasurePreserving
  obtain ⟨t, ht, h⟩ := exists_countable_ae_subset_biUnion s hs
  let S := ⋃ g ∈ t, s g
  have hmS : NullMeasurableSet S μ := NullMeasurableSet.biUnion ht fun g _ ↦ hs g
  have hp (g : G) : ∀ᵐ x ∂μ, g • x ∈ S → x ∈ S := by
    have hall : ∀ᵐ x ∂μ, ∀ a ∈ t, x ∈ s (a * g) → x ∈ S :=
      (ae_ball_iff ht).mpr fun a _ ↦ h (a * g)
    filter_upwards [hall] with x hx hmem
    obtain ⟨a, ha, ha'⟩ := mem_iUnion₂.mp hmem
    exact hx a ha (by simpa only [s, mem_preimage, mul_smul] using ha')
  have hi (g : G) : (g • ·) ⁻¹' S =ᵐ[μ] S := by
    filter_upwards [hp g, (tendsto_smul_ae μ g).eventually (hp g⁻¹)] with x hl hr
    exact ⟨hl, fun hx ↦ hr (by simpa using hx)⟩
  have hfull := aeconst_of_forall_preimage_smul_ae_eq G hmS hi
  refine ⟨t, ht, ?_⟩
  rcases eventuallyEmptyOrUniv_iff.mp hfull with hS | hS
  · filter_upwards [hS] with x hx
    obtain ⟨g, hg, hg'⟩ := mem_iUnion₂.mp hx
    exact ⟨g, hg, hg'⟩
  · exfalso
    apply hb
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hS, h 1] with x hx hx' hB
    exact hx (hx' (by simpa [s] using hB))

/-- Some element of an ergodic group moves a positive part of the first set
into the second. Only the second set needs to be null measurable. -/
theorem exists_smul_inter_ne_zero {A B : Set X} (ha : μ A ≠ 0) (hb : μ B ≠ 0)
    (hm : NullMeasurableSet B μ) : ∃ g : G, μ (A ∩ (g • ·) ⁻¹' B) ≠ 0 := by
  obtain ⟨t, ht, hfull⟩ := exists_countable_smul_cover_ae G hb hm
  by_contra! hall
  have h : ∀ᵐ x ∂μ, ∀ g ∈ t, x ∉ A ∩ (g • ·) ⁻¹' B :=
    (ae_ball_iff ht).mpr fun g _ ↦ measure_eq_zero_iff_ae_notMem.mp (hall g)
  apply ha
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h, hfull] with x hx hmem hxA
  obtain ⟨g, hg, hg'⟩ := hmem
  exact hx g hg ⟨hxA, hg'⟩

end MeasureTheory
