/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Basic
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic

/-!
# The model cells at the origin have Gaussian measure `1/q`

A permutation `σ` of the labels permutes the coordinates of `simplexTangent ι`, a linear isometry
equivalence (`TauCeti.permSimplexTangent σ`). It carries the model cell `Ω^m_i` onto
`Ω^m_{σ(i)}` (`TauCeti.preimage_permSimplexTangent_modelCell`) and, being an isometry, preserves
the standard Gaussian measure, so all model cells at the apex `0` have the same Gaussian measure.
As they partition the tangent space up to a null set, each has Gaussian measure `1/q`
(`TauCeti.weightedMeasure_modelCell`): the measure vector of the model cluster with apex `0` is
the barycentre of the probability simplex, all of whose coordinates are `1/q`.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), §2.1.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- A permutation `σ` of the labels carries the model cell `Ω^m_{σ⁻¹(j)}` onto `Ω^m_j`. -/
@[simp]
theorem preimage_permSimplexTangent_modelCell {q : ℕ} (σ : Equiv.Perm (Fin q)) (j : Fin q) :
    permSimplexTangent σ ⁻¹' modelCell q j = modelCell q (σ.symm j) := by
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [Equiv.symm_apply_apply]
  ext z
  simp only [mem_preimage, mem_modelCell, permSimplexTangent_apply, Equiv.symm_apply_apply]
  constructor
  · intro h j hj
    simpa using h (σ j) (σ.injective.ne hj)
  · intro h j hj
    exact h (σ.symm j) fun h' => hj (by rw [← h', Equiv.apply_symm_apply])

/-- **The model cells at the origin have Gaussian measure `1/q`.** For `2 ≤ q`, every model cell
`Ω^m_i` has measure `1/q` for the standard Gaussian measure `e^{−W} · volume` of
`simplexTangent (Fin q)`. -/
theorem weightedMeasure_modelCell {q : ℕ} (hq : 2 ≤ q) (i : Fin q) :
    weightedMeasure (gaussianWeight (simplexTangent (Fin q))) (modelCell q i) = (q : ℝ≥0∞)⁻¹ := by
  have hmeas (j : Fin q) : MeasurableSet (modelCell q j) := by
    simpa [translatedModelCell_zero] using
      (isOpen_translatedModelCell (0 : simplexTangent (Fin q)) j).measurableSet
  -- The coordinate permutation is a linear isometry, so it preserves the standard Gaussian measure.
  have hperm (σ : Equiv.Perm (Fin q)) (j : Fin q) :
      weightedMeasure (gaussianWeight (simplexTangent (Fin q))) (modelCell q (σ j)) =
        weightedMeasure (gaussianWeight (simplexTangent (Fin q))) (modelCell q j) := by
    rw [weightedMeasure_def, withDensity_exp_neg_gaussianWeight]
    nth_rw 1 [← ProbabilityTheory.stdGaussian_map (permSimplexTangent σ)]
    rw [Measure.map_apply (permSimplexTangent σ).continuous.measurable (hmeas (σ j)),
      preimage_permSimplexTangent_modelCell, Equiv.symm_apply_apply]
  have hall (j : Fin q) :
      weightedMeasure (gaussianWeight (simplexTangent (Fin q))) (modelCell q j) =
        weightedMeasure (gaussianWeight (simplexTangent (Fin q))) (modelCell q ⟨0, by omega⟩) := by
    simpa using hperm (Equiv.swap ⟨0, by omega⟩ j) ⟨0, by omega⟩
  have hsum := (modelCluster hq 0).sum_weightedMeasure_cell
  simp only [modelCluster_cell, translatedModelCell_zero, hall, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hone : weightedMeasure (gaussianWeight (simplexTangent (Fin q))) univ = 1 := by
    rw [weightedMeasure_def, withDensity_exp_neg_gaussianWeight, measure_univ]
  rw [hone] at hsum
  rw [hall]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

end TauCeti
