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
For the same s-finite measure and ergodic action, if `A` and `B` have positive measure
and `B` is null measurable, there is some `g` such that `μ (A ∩ (g • ·) ⁻¹' B) ≠ 0`.
The group needs no topology.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Set Filter
open scoped Pointwise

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
    μ.exists_ae_subset_biUnion_countable_of_nullMeasurableSet s hs
  let S := ⋃ g ∈ t, s g
  have hmS : NullMeasurableSet S μ := NullMeasurableSet.biUnion ht fun g _ ↦ hs g
  have hp (g : G) : (g • ·) ⁻¹' S ≤ᵐ[μ] S := by
    unfold S
    rw [preimage_iUnion₂]
    refine (EventuallySubset.countable_bUnion (t := fun _ _ ↦ S) ht ?_).trans
      (Eventually.of_forall (iUnion₂_subset fun _ _ ↦ Subset.rfl))
    intro a _
    simpa only [s, preimage_preimage, Function.comp_def, mul_smul] using h (a * g)
  have hi (g : G) : (g • ·) ⁻¹' S =ᵐ[μ] S := by
    refine eventuallySubset_antisymm_iff.mpr ⟨hp g, ?_⟩
    have ht := (smul_set_ae_le (μ := μ) g⁻¹).mpr (hp g⁻¹)
    simpa only [preimage_smul, inv_inv, inv_smul_smul] using ht
  have h1 : s 1 = B := by ext x; simp [s]
  have hB : B ≤ᵐ[μ] S := h1 ▸ h 1
  have hS : μ S ≠ 0 := fun hz ↦ hb (measure_mono_null_ae hB hz)
  refine ⟨t, ht, ?_⟩
  filter_upwards [ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero hmS hi hS] with x hx
  obtain ⟨g, hg, hg'⟩ := mem_iUnion₂.mp hx
  exact ⟨g, hg, hg'⟩

/-- For an s-finite measure and an ergodic group action, some group element
moves a positive part of the first set into the second.
Only the second set needs to be null measurable. -/
theorem exists_measure_inter_preimage_smul_ne_zero {A B : Set X} (ha : μ A ≠ 0) (hb : μ B ≠ 0)
    (hm : NullMeasurableSet B μ) : ∃ g : G, μ (A ∩ (g • ·) ⁻¹' B) ≠ 0 := by
  obtain ⟨t, ht, hfull⟩ := exists_countable_smul_cover_ae G hb hm
  by_contra! hall
  let S := ⋃ g ∈ t, (g • ·) ⁻¹' B
  have hS : S =ᵐ[μ] univ := by
    apply ae_eq_univ.mpr
    apply ae_iff.mp
    filter_upwards [hfull] with x hx
    obtain ⟨g, hg, hb'⟩ := hx
    exact mem_iUnion₂.mpr ⟨g, hg, hb'⟩
  apply ha
  rw [← measure_congr (inter_ae_eq_left_of_ae_eq_univ (s := A) hS)]
  unfold S
  rw [inter_iUnion₂]
  exact (measure_biUnion_null_iff ht).mpr fun g _ ↦ hall g

end MeasureTheory
