/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Disjointed

/-!
# Measurable selection for finite covers

A finite measurable cover of a space admits a measurable choice of a cover index containing
each point.
-/

public section

open Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- A finite measurable cover has a measurable selector of a set containing each point. -/
theorem exists_measurable_mem_fin_cover {n : ℕ} {F : Fin n → Set X}
    (hF : ∀ i, MeasurableSet (F i)) (hcover : ∀ x, ∃ i, x ∈ F i) :
    ∃ a : X → Fin n, Measurable a ∧ ∀ x, x ∈ F (a x) := by
  classical
  have hmem (x : X) : ∃ i, x ∈ disjointed F i := by
    simpa only [← mem_iUnion, iUnion_disjointed] using hcover x
  choose a ha using hmem
  refine ⟨a, measurable_to_countable' fun i ↦ ?_, fun x ↦ disjointed_subset F (a x) (ha x)⟩
  have hpre : a ⁻¹' {i} = disjointed F i := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ ha x, fun hx ↦ by
      by_contra h
      exact Set.disjoint_left.1 (disjoint_disjointed F h) (ha x) hx⟩
  rw [hpre, disjointed_eq_inter_compl]
  exact (hF i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hF j).compl)

end MeasureTheory
