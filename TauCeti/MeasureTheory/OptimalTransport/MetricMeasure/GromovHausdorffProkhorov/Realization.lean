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
glued sum, whose continuous quotient is therefore compact. The metric coupling induced by the two
isometries is the given one, so its Gromov–Hausdorff–Prokhorov cost can be computed in the
realization.

The reduction is Abraham–Delmas–Hoscheit, Lemma 4.1, (9), pp. 6–7; the compact realization itself
is proved here. The cross distances are extended-valued, with finiteness supplied explicitly.

## Main result

* `TauCeti.exists_compact_realization`: a finite metric coupling of compact spaces has a compact
  metric realization in which its Gromov–Hausdorff–Prokhorov cost is computed exactly.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u v

namespace TauCeti

variable {X : Type u} {Y : Type v}

/-- A finite metric coupling of two compact pseudometric spaces is realized by isometries into a
compact metric space, in the universe of the two carriers, in which the cost of the coupling is
the Hausdorff edistance of the images plus the Lévy–Prokhorov edistance of the pushed measures. -/
theorem exists_compact_realization [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f) (hfin : ∀ x y, f x y ≠ ∞)
    (μ : Measure X) (ν : Measure Y) :
    ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
      (_ : BorelSpace W) (T : X → W) (S : Y → W), Isometry T ∧ Isometry S ∧
      (∀ x y, edist (T x) (S y) = f x y) ∧
      hausdorffEDist (range T) (range S) + levyProkhorovEDist (μ.map T) (ν.map S) =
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
  have hT : Isometry (SeparationQuotient.mk ∘ Sum.inl : X → W) := hmk.comp hf.isometry_inl
  have hS : Isometry (SeparationQuotient.mk ∘ Sum.inr : Y → W) := hmk.comp hf.isometry_inr
  have hTS (x : X) (y : Y) : edist (SeparationQuotient.mk (.inl x) : W)
      (SeparationQuotient.mk (.inr y)) = f x y :=
    (SeparationQuotient.edist_mk _ _).trans (hf.pseudoEMetricSpace_edist_inl_inr x y)
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, _, _, hT, hS, hTS, ?_⟩
  rw [← ghpCost_of_isometry hT hS hT.continuous.aemeasurable hS.continuous.aemeasurable]
  congr 1
  exact funext₂ hTS

end TauCeti
