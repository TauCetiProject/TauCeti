/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Dynamics.Ergodic.Action.AEInvariants

/-!
# Positive intersections under ergodic actions

For an s-finite measure, countably many translates of a null measurable set of
positive measure cover almost every point if the group action is ergodic.
If `A` and `B` have positive measure and `B` is null measurable, there is
some `g` such that `μ (A ∩ (g • ·) ⁻¹' B) ≠ 0`. The group needs no topology.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Set Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable (G : Type*) [Group G] [MulAction G X] [MeasurableConstSMul G X]
  [ErgodicSMul G X μ]

/-- For an s-finite measure, countably many translates of a null measurable set of
positive measure cover almost every point under an ergodic group action. -/
theorem exists_countable_smul_cover_ae {B : Set X} (hb : μ B ≠ 0)
    (hm : NullMeasurableSet B μ) :
    ∃ t : Set G, t.Countable ∧ ∀ᵐ x ∂μ, ∃ g ∈ t, g • x ∈ B := by
  let s (g : G) := (g • ·) ⁻¹' B
  have hs (g : G) : NullMeasurableSet (s g) μ :=
    hm.preimage (measurePreserving_smul g μ).quasiMeasurePreserving
  obtain ⟨t, ht, h⟩ :=
    Measure.exists_ae_subset_biUnion_countable_of_nullMeasurableSet s hs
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
  have h1 : s 1 = B := by ext x; simp [s]
  have hB : B ≤ᵐ[μ] S := h1 ▸ h 1
  have hS : μ S ≠ 0 := fun hz ↦ hb (measure_mono_null_ae hB hz)
  refine ⟨t, ht, ?_⟩
  filter_upwards [ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero hmS hi hS] with x hx
  obtain ⟨g, hg, hg'⟩ := mem_iUnion₂.mp hx
  exact ⟨g, hg, hg'⟩

/-- Some element of an ergodic group moves a positive part of the first set
into the second. Only the second set needs to be null measurable. -/
theorem exists_measure_inter_preimage_smul_ne_zero {A B : Set X} (ha : μ A ≠ 0) (hb : μ B ≠ 0)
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
