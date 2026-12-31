/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.Selection.Expectation
import Mathlib.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Probability.RandomClosedSet.Selection.Convex

/-!
# Worked examples: integrable selections and the selection expectation

These examples test the definitions of `MeasureTheory.Measure.integrableSelections`,
`MeasureTheory.Measure.IsIntegrablyBounded` and `MeasureTheory.Measure.selectionExpectation`
against the standard examples of Molchanov, *Theory of Random Sets*, §2.1.2.

* The empty set-valued map is integrably bounded but has no integrable selection, so
  nonemptiness is needed for a selection to exist.
* For a non-integrable real random variable `η`, the map `{0, η}` has the integrable selection
  `0` but is not integrably bounded, and the map `{-η, η}` has no integrable selection at all
  (Molchanov, p. 241), so integrable boundedness is needed for a selection to exist.
* On a one-point probability space, the deterministic set `{0, 1} ⊆ ℝ` is its own selection
  expectation, which is not convex: without an atomless measure or almost surely convex values
  the selection expectation need not be convex (Molchanov, Example 2.1.23).
* On the unit interval with Lebesgue measure, which has no atoms, the same deterministic set
  `{0, 1}` has the segment `[0, 1]` as its selection expectation (Molchanov, Theorem 2.1.30).
-/

public section

open MeasureTheory Measure Set

namespace TauCeti.Examples.SelectionExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The empty set-valued map -/

/-- The empty set-valued map is integrably bounded: the supremum over the empty set is `0`. -/
example {E : Type*} [NormedAddCommGroup E] : P.IsIntegrablyBounded fun _ ↦ (∅ : Set E) := by
  simp [isIntegrablyBounded_iff]

/-- For a nonzero measure, the empty set-valued map has no integrable selection. -/
example {E : Type*} [NormedAddCommGroup E] (hP : P ≠ 0) :
    P.integrableSelections (fun _ ↦ (∅ : Set E)) = ∅ := by
  refine eq_empty_of_forall_notMem fun ξ hξ ↦ hP ?_
  simpa using (mem_integrableSelections_iff.1 hξ).2

/-! ### Integrable boundedness is needed for a selection -/

/-- For a non-integrable real random variable `η`, the map `{0, η}` has the integrable selection
`0` but is not integrably bounded. -/
example {η : Ω → ℝ} (hη : AEStronglyMeasurable η P) (hni : ¬ Integrable η P) :
    0 ∈ P.integrableSelections (fun ω ↦ {0, η ω}) ∧
      ¬ P.IsIntegrablyBounded fun ω ↦ ({0, η ω} : Set ℝ) :=
  ⟨mem_integrableSelections_iff.2 ⟨integrable_zero Ω ℝ P, ae_of_all _ fun _ ↦ mem_insert _ _⟩,
    fun hb ↦ hni (hb.integrable hη (ae_of_all _ fun _ ↦ mem_insert_of_mem _ rfl))⟩

/-- For a non-integrable real random variable `η`, the map `{-η, η}` has no integrable selection:
a selection has the norm of `η`, so it would make `η` integrable. -/
example {η : Ω → ℝ} (hη : AEStronglyMeasurable η P) (hni : ¬ Integrable η P) :
    P.integrableSelections (fun ω ↦ {-η ω, η ω}) = ∅ := by
  refine eq_empty_of_forall_notMem fun ξ hξ ↦ ?_
  rw [mem_integrableSelections_iff] at hξ
  refine hni (hξ.1.congr' hη ?_)
  filter_upwards [hξ.2] with ω hω
  rw [mem_insert_iff, mem_singleton_iff] at hω
  rcases hω with hω | hω <;> simp [hω]

/-! ### A non-convex selection expectation -/

/-- On a one-point probability space, the selection expectation of the deterministic set
`{0, 1} ⊆ ℝ` is `{0, 1}`. -/
theorem selectionExpectation_dirac_unit_pair :
    (dirac ()).selectionExpectation (fun _ : Unit ↦ ({0, 1} : Set ℝ)) = {0, 1} := by
  have hclosed : IsClosed ({0, 1} : Set ℝ) := (toFinite _).isClosed
  refine subset_antisymm ((selectionExpectation_subset_iff hclosed).2 fun ξ hξ ↦ ?_) ?_
  · obtain ⟨⟨⟩, hξ⟩ := (mem_integrableSelections_iff.1 hξ).2.exists
    rwa [integral_dirac]
  · simpa only [hclosed.closure_eq] using
      closure_subset_selectionExpectation (P := dirac ()) (K := ({0, 1} : Set ℝ))
        (Filter.Eventually.of_forall fun _ ↦ subset_rfl)

/-- The selection expectation of `{0, 1}` on a one-point probability space is not convex. -/
example : ¬ Convex ℝ ((dirac ()).selectionExpectation (fun _ : Unit ↦ ({0, 1} : Set ℝ))) := by
  rw [selectionExpectation_dirac_unit_pair]
  intro h
  have := h.add_smul_sub_mem (x := 0) (y := 1) (by simp) (by simp)
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at this

/-! ### An atomless measure convexifies -/

/-- On the unit interval with Lebesgue measure, which has no atoms, the selection expectation of
the deterministic set `{0, 1} ⊆ ℝ` is the segment `[0, 1]`. -/
example : (volume : Measure unitInterval).selectionExpectation (fun _ ↦ ({0, 1} : Set ℝ)) =
    Icc 0 1 := by
  have : NoAtoms (volume : Measure unitInterval) := noAtoms_of_nullSingletonClass
  have hhull : closedConvexHull ℝ ({0, 1} : Set ℝ) = Icc 0 1 := by
    rw [closedConvexHull_eq_closure_convexHull, convexHull_pair, segment_eq_Icc zero_le_one,
      closure_Icc]
  refine subset_antisymm
    (hhull ▸ selectionExpectation_subset_closedConvexHull (ae_of_all _ fun _ ↦ subset_rfl)) ?_
  have h01 : ({0, 1} : Set ℝ) ⊆
      (volume : Measure unitInterval).selectionExpectation (fun _ ↦ ({0, 1} : Set ℝ)) :=
    subset_closure.trans (closure_subset_selectionExpectation (ae_of_all _ fun _ ↦ subset_rfl))
  rw [← segment_eq_Icc zero_le_one]
  exact convex_selectionExpectation_of_noAtoms.segment_subset (h01 (by simp)) (h01 (by simp))

end TauCeti.Examples.SelectionExpectation
