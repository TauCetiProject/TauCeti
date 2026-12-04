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
`Ω^m_{σ(i)}` (`TauCeti.preimage_permSimplexTangent_modelCell`) and preserves the Gaussian
weight, so all model cells at the apex `0` have the same Gaussian measure. As they partition the
tangent space up to a null set, each has Gaussian measure `1/q`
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

variable {ι : Type*} [Fintype ι]

/-- The permutation of coordinates `z ↦ z ∘ σ⁻¹` by a permutation `σ` of the labels, as a linear
isometry equivalence of the simplex tangent space `simplexTangent ι`. -/
def permSimplexTangent (σ : Equiv.Perm ι) : simplexTangent ι ≃ₗᵢ[ℝ] simplexTangent ι where
  toFun z := ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ z, by
    rw [mem_simplexTangent, ← mem_simplexTangent.1 z.property]
    simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    exact Equiv.sum_comp σ.symm (z : EuclideanSpace ℝ ι)⟩
  invFun z := ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm z, by
    rw [mem_simplexTangent, ← mem_simplexTangent.1 z.property]
    simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm]
    exact Equiv.sum_comp σ (z : EuclideanSpace ℝ ι)⟩
  map_add' z w := Subtype.ext (map_add _ _ _)
  map_smul' c z := Subtype.ext (map_smul _ _ _)
  left_inv z := Subtype.ext <| by
    simp only [← LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.symm_apply_apply]
  right_inv z := Subtype.ext <| by
    simp only [← LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.apply_symm_apply]
  norm_map' z := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).norm_map (z : EuclideanSpace ℝ ι)

/-- The coordinates of the permuted vector: `(σ · z)_k = z_{σ⁻¹ k}`. -/
@[simp]
theorem permSimplexTangent_apply (σ : Equiv.Perm ι) (z : simplexTangent ι) (k : ι) :
    (permSimplexTangent σ z).val k = z.val (σ.symm k) :=
  (rfl)

/-- A permutation `σ` of the labels carries the model cell `Ω^m_i` onto `Ω^m_{σ(i)}`. -/
theorem preimage_permSimplexTangent_modelCell {q : ℕ} (σ : Equiv.Perm (Fin q)) (i : Fin q) :
    permSimplexTangent σ ⁻¹' modelCell q (σ i) = modelCell q i := by
  ext z
  simp only [mem_preimage, mem_modelCell, permSimplexTangent_apply, Equiv.symm_apply_apply]
  constructor
  · intro h j hj
    simpa using h (σ j) (σ.injective.ne hj)
  · intro h j hj
    exact h (σ.symm j) fun h' => hj (by rw [← h', Equiv.apply_symm_apply])

/-- **The model cells at the origin have Gaussian measure `1/q`.** For `2 ≤ q`, every model cell
`Ω^m_i` has measure `1/q` for the standard Gaussian measure `e^{−W} · volume` of
`simplexTangent (Fin q)`: the cells are exchanged by the permutations of the coordinates, which
preserve the Gaussian weight, and they cover the tangent space up to a null set. -/
theorem weightedMeasure_modelCell {q : ℕ} (hq : 2 ≤ q) (i : Fin q) :
    weightedMeasure (gaussianWeight (simplexTangent (Fin q))) (modelCell q i) = (q : ℝ≥0∞)⁻¹ := by
  have hmeas (j : Fin q) : MeasurableSet (modelCell q j) := by
    simpa [translatedModelCell_zero] using
      (isOpen_translatedModelCell (0 : simplexTangent (Fin q)) j).measurableSet
  -- A permutation of the coordinates preserves the Gaussian measure of the cells.
  have hperm (σ : Equiv.Perm (Fin q)) (j : Fin q) :
      weightedMeasure (gaussianWeight (simplexTangent (Fin q))) (modelCell q (σ j)) =
        weightedMeasure (gaussianWeight (simplexTangent (Fin q))) (modelCell q j) := by
    have hm := hmeas (σ j)
    have he := (permSimplexTangent σ).measurePreserving.setLIntegral_comp_preimage hm
      (f := fun z => ENNReal.ofReal (Real.exp (-gaussianWeight (simplexTangent (Fin q)) z)))
      continuous_exp_neg_gaussianWeight.measurable.ennreal_ofReal
    simp only [LinearIsometryEquiv.gaussianWeight_apply,
      preimage_permSimplexTangent_modelCell] at he
    rw [weightedMeasure_def, withDensity_apply _ hm, withDensity_apply _ (hmeas j), he]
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
