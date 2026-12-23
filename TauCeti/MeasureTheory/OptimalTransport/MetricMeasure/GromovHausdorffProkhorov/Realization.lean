/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Cost

/-!
# Compact realizations of finite metric couplings

A finite metric coupling of two compact pseudometric spaces is realized by isometries into a
compact metric space carrying its Borel sigma-algebra. The realization is the metric separation
quotient of the disjoint sum with the glued pseudometric. The two carrier images cover the
glued sum, whose continuous quotient is therefore compact. Both the Hausdorff and Lévy–Prokhorov
terms contract under the quotient map.

The reduction is Abraham–Delmas–Hoscheit, Lemma 4.1, (9), pp. 6–7; the compact realization itself
is proved here. The cross distances are extended-valued, with finiteness supplied explicitly.

## Main result

* `TauCeti.exists_compact_realization`: a finite metric coupling of compact spaces has a compact
  metric realization whose Gromov–Hausdorff–Prokhorov cost is at most the coupling's cost.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u v

namespace TauCeti.GhpRealization

variable {X : Type u} {Y : Type v}

/-- Open sets for the glued topology are measurable for the sum sigma-algebra. -/
private theorem measurableSet_of_isOpen [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    letI : TopologicalSpace (X ⊕ Y) :=
      hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
    ∀ {s : Set (X ⊕ Y)}, IsOpen s → MeasurableSet s := by
  let _ := hf.pseudoEMetricSpace
  let _ : TopologicalSpace (X ⊕ Y) :=
    hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  intro s hs
  exact measurableSet_sum_iff.2
    ⟨(hs.preimage hf.isometry_inl.continuous).measurableSet,
      (hs.preimage hf.isometry_inr.continuous).measurableSet⟩

/-- Taking the separation quotient does not increase either term of a metric coupling's cost. -/
private theorem cost_map_mk_le [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) (μ : Measure X) (ν : Measure Y) :
    letI := hf.pseudoEMetricSpace
    letI : TopologicalSpace (X ⊕ Y) :=
      hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace (SeparationQuotient (X ⊕ Y)) := borel (SeparationQuotient (X ⊕ Y))
    hausdorffEDist (range (SeparationQuotient.mk ∘ Sum.inl : X → SeparationQuotient (X ⊕ Y)))
        (range (SeparationQuotient.mk ∘ Sum.inr : Y → SeparationQuotient (X ⊕ Y))) +
      levyProkhorovEDist (μ.map (SeparationQuotient.mk ∘ Sum.inl))
        (ν.map (SeparationQuotient.mk ∘ Sum.inr)) ≤ ghpCost hf μ ν := by
  let _ := hf.pseudoEMetricSpace
  let _ : TopologicalSpace (X ⊕ Y) := hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (SeparationQuotient (X ⊕ Y)) := borel (SeparationQuotient (X ⊕ Y))
  let _ : BorelSpace (SeparationQuotient (X ⊕ Y)) := ⟨rfl⟩
  let _ : OpensMeasurableSpace (X ⊕ Y) := opensMeasurableSpace_iff_forall_measurableSet.2
    fun _ ↦ measurableSet_of_isOpen hf
  have hmk : Measurable (SeparationQuotient.mk : X ⊕ Y → SeparationQuotient (X ⊕ Y)) :=
    SeparationQuotient.continuous_mk.measurable
  have hLip : LipschitzWith 1 (SeparationQuotient.mk : X ⊕ Y → SeparationQuotient (X ⊕ Y)) :=
    LipschitzWith.of_edist_le fun z z' ↦ (SeparationQuotient.edist_mk z z').le
  rw [ghpCost_def, range_comp, range_comp, ← Measure.map_map hmk measurable_inl,
    ← Measure.map_map hmk measurable_inr]
  refine add_le_add ?_
    ((hLip.levyProkhorovEDist_map_le hmk.aemeasurable hmk.aemeasurable).trans_eq (by simp))
  simpa only [ENNReal.coe_one, one_mul] using
    hLip.hausdorffEDist_image_le one_ne_zero (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr)

end TauCeti.GhpRealization

namespace TauCeti

variable {X : Type u} {Y : Type v}

/-- A finite metric coupling of two compact pseudometric spaces is realized by isometries into a
compact metric space, in the universe of the two carriers, whose cost is at most that of the
coupling. -/
theorem exists_compact_realization [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f) (hfin : ∀ x y, f x y ≠ ∞)
    (μ : Measure X) (ν : Measure Y) :
    ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
      (_ : BorelSpace W) (T : X → W) (S : Y → W), Isometry T ∧ Isometry S ∧
      (∀ x y, edist (T x) (S y) = f x y) ∧
      hausdorffEDist (range T) (range S) + levyProkhorovEDist (μ.map T) (ν.map S) ≤
        ghpCost hf μ ν := by
  let _ := hf.pseudoEMetricSpace
  let _ : TopologicalSpace (X ⊕ Y) := hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : PseudoMetricSpace (X ⊕ Y) :=
    PseudoEMetricSpace.toPseudoMetricSpace (hf.edist_sum_ne_top hfin)
  let _ : CompactSpace (X ⊕ Y) := hf.compactSpace
  let W := SeparationQuotient (X ⊕ Y)
  let _ : CompactSpace W :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  let _ : MeasurableSpace W := borel W
  let _ : BorelSpace W := ⟨rfl⟩
  have hmk : Isometry (SeparationQuotient.mk : X ⊕ Y → W) := fun z z' ↦
    SeparationQuotient.edist_mk z z'
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance,
    SeparationQuotient.mk ∘ Sum.inl, SeparationQuotient.mk ∘ Sum.inr, ?_, ?_, ?_, ?_⟩
  · exact hmk.comp hf.isometry_inl
  · exact hmk.comp hf.isometry_inr
  · exact fun x y ↦ (SeparationQuotient.edist_mk _ _).trans
      (hf.pseudoEMetricSpace_edist_inl_inr x y)
  · exact GhpRealization.cost_map_mk_le hf μ ν

end TauCeti
