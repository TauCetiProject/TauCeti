/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Interface
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The closed faces of canonical Gaussian model cells have positive area

On the tangent space `simplexTangent (Fin q)` of the probability simplex, of dimension `q - 1`,
the closed face `x + Σ^m_ij` (`TauCeti.modelInterface`) of two distinct labels `i ≠ j` contains a
relatively open piece of the hyperplane `{z | (z - x)_i = (z - x)_j}` through its apex: the points
of the hyperplane at which no third coordinate of `z - x` reaches the common value of the
coordinates `i` and `j`. That hyperplane is the orthogonal complement of the normal
`e_j - e_i` (`TauCeti.modelCellNormal`), of dimension `q - 2`, and the codimension-one Euclidean
Hausdorff measure `H^{q−2}` restricts on it to its Lebesgue measure. Hence every closed face has
positive `H^{q−2}`-measure (`TauCeti.euclideanHausdorffMeasure_vadd_modelInterface_pos`), and so
positive `e^{−W} H^{q−2}`-measure for every positive weight: the model interface areas
`A^m_ij(x)` of the canonical Gaussian model cluster are positive.

The piece used is `{z | (z - x)_i = (z - x)_j > (z - x)_k for all k ≠ i, j}`, open in the
hyperplane and nonempty: it contains `x + modelCellRay i + modelCellRay j`, whose difference from
`x` has coordinates `q - 2` at `i` and `j` and `-2` elsewhere.

## Main statements

* `TauCeti.euclideanHausdorffMeasure_vadd_modelInterface_pos`: for distinct labels the translated
  closed face has positive `H^{q−2}`-measure.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), §2.1.
-/

public section

noncomputable section

open Set MeasureTheory Module
open scoped ENNReal Pointwise RealInnerProductSpace

namespace TauCeti

/-- **Closed faces have positive area.** For distinct labels `i ≠ j`, the translated closed face
`x + Σ^m_ij` of the canonical model cells has positive codimension-one Euclidean Hausdorff
measure `H^{q−2}`: it contains a relatively open piece of a hyperplane of the `(q - 1)`-dimensional
tangent space. -/
theorem euclideanHausdorffMeasure_vadd_modelInterface_pos {q : ℕ} (x : simplexTangent (Fin q))
    {i j : Fin q} (hij : i ≠ j) : 0 < μHE[q - 2] (x +ᵥ modelInterface q i j) := by
  classical
  set n := modelCellNormal i j
  set T : Submodule ℝ (simplexTangent (Fin q)) := (ℝ ∙ n)ᗮ
  have hq : 2 ≤ q := by
    simpa [Finset.card_insert_of_notMem, hij] using
      (Finset.card_le_univ ({i, j} : Finset (Fin q)))
  -- The hyperplane `T` has dimension `q - 2`.
  have hT : finrank ℝ T = q - 2 := by
    have : Fact (finrank ℝ (simplexTangent (Fin q)) = (q - 2) + 1) :=
      ⟨by rw [finrank_simplexTangent, Fintype.card_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton (modelCellNormal_ne_zero hij.symm)
  have hmemT {w : T} : (w : simplexTangent (Fin q)).val i = (w : simplexTangent (Fin q)).val j := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.property
    rw [real_inner_comm, inner_modelCellNormal] at h
    linarith
  -- The relatively open piece `U` of `T` where no third coordinate reaches coordinate `i`.
  set U : Set T := {w | ∀ k, k ≠ i → k ≠ j →
    (w : simplexTangent (Fin q)).val k < (w : simplexTangent (Fin q)).val i}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    refine isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt ?_ ?_ <;> fun_prop
  have hw₀ : modelCellRay i + modelCellRay j ∈ T := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, inner_modelCellNormal]
    simp [modelCellRay_apply, hij, hij.symm]
    ring
  have hU₀ : (⟨_, hw₀⟩ : T) ∈ U := by
    intro k hki hkj
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    simp [modelCellRay_apply, hki, hkj, hij]
    linarith
  -- Translating `U` by the apex lands in the face.
  have hsub : (fun w : T => x + (w : simplexTangent (Fin q))) '' U ⊆ x +ᵥ modelInterface q i j := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_vadd_modelInterface, add_sub_cancel_left, mem_modelInterface]
    refine ⟨hmemT, fun k => ?_⟩
    by_cases hki : k = i
    · rw [hki]
    by_cases hkj : k = j
    · rw [hkj, hmemT]
    exact (hw k hki hkj).le
  have hiso : Isometry fun w : T => x + (w : simplexTangent (Fin q)) :=
    (isometry_add_left x).comp isometry_subtypeVal
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [hiso.euclideanHausdorffMeasure_image, ← hT,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := T)]
  exact hU.measure_pos volume ⟨_, hU₀⟩

end TauCeti
