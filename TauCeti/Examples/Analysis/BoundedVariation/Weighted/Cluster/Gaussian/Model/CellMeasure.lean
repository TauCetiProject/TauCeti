/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.CellMeasure

/-!
# Checks: Gaussian measures of the model cells at the origin

Checks for `TauCeti.weightedMeasure_modelCell`:

* for `q = 3` the three model cells with apex `0` have Gaussian measure `1/3` each, so the
  measure vector of the model cluster is `(1/3, 1/3, 1/3)`;
* for `q = 2` the two cells are the half-lines on either side of `0`, each of measure
  `1/2 = Φ(0)`;
* the transposition of the first two coordinates exchanges the first two cells for `q = 3` and
  fixes the third.
-/

public section

noncomputable section

open Set MeasureTheory TauCeti
open scoped ENNReal

namespace TauCeti.Examples.GaussianModelCellMeasure

/-- For `q = 3` the measure vector of the model cluster with apex `0` is `(1/3, 1/3, 1/3)`. -/
example (i : Fin 3) :
    weightedMeasure (gaussianWeight (simplexTangent (Fin 3)))
      ((modelCluster (q := 3) (by norm_num) 0).cell i) = 3⁻¹ := by
  rw [modelCluster_cell, translatedModelCell_zero, weightedMeasure_modelCell (by norm_num)]
  norm_num

/-- For `q = 2` each model cell with apex `0` has Gaussian measure `1/2`. -/
example (i : Fin 2) :
    weightedMeasure (gaussianWeight (simplexTangent (Fin 2))) (modelCell 2 i) = 2⁻¹ := by
  rw [weightedMeasure_modelCell le_rfl]
  norm_num

/-- The transposition of the first two labels exchanges the first two model cells. -/
example : permSimplexTangent (Equiv.swap (0 : Fin 3) 1) ⁻¹' modelCell 3 1 = modelCell 3 0 := by
  simpa using preimage_permSimplexTangent_modelCell (Equiv.swap (0 : Fin 3) 1) 0

/-- The transposition of the first two labels fixes the third model cell. -/
example : permSimplexTangent (Equiv.swap (0 : Fin 3) 1) ⁻¹' modelCell 3 2 = modelCell 3 2 := by
  have h : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simpa only [h] using preimage_permSimplexTangent_modelCell (Equiv.swap (0 : Fin 3) 1) 2

end TauCeti.Examples.GaussianModelCellMeasure
