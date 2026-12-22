/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Derivative
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.TwoCells
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Diffeomorph
import TauCeti.Analysis.BoundedVariation.Weighted.HalfSpace
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# The Gaussian model profile

The **model profile** `I_m(v)` (`TauCeti.modelProfile`) of a vector `v` of the open simplex
`{v | v_i > 0 for all i, Σ_i v_i = 1}` is the total Gaussian perimeter of the translated model
cluster `x + Ω^m` whose cells have measures `v`. With `Ψ` the measure map
(`TauCeti.modelMeasureMap`), `x = Ψ⁻¹(v)` and `I_m(v) = Σ_{i<j} A^m_ij(Ψ⁻¹(v))`, the sum of the
model interface areas. Off the range of `Ψ` the value is `0`.

## Main statements

* `TauCeti.modelProfile_modelMeasureMap`: `I_m(Ψ(x)) = Σ_{i<j} A^m_ij(x)`;
* `TauCeti.modelProfile_modelMeasureMap_eq_toReal_perimeter`: `I_m(Ψ(x)) = P_γ(x + Ω^m)`, for
  `2 ≤ q`;
* `TauCeti.modelProfile_pos`: for `2 ≤ q` the model profile is positive on the open simplex;
* `TauCeti.modelProfile_one`: for one cell it vanishes;
* `TauCeti.modelProfile_two`: `I_m(Φ(−t), Φ(t)) = φ(t)`.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Definition 2.2.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti

variable {q : ℕ}

open scoped Classical in
/-- The **model profile** `I_m(v) = Σ_{i<j} A^m_ij(Ψ⁻¹(v))` for `v` in the range of the measure map
`Ψ`, which for `2 ≤ q` is the open simplex (`TauCeti.range_modelMeasureMap`), and `0` elsewhere. In
particular it is `0`, and not the limit from the interior, on the boundary of the simplex. -/
def modelProfile (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) : ℝ :=
  if h : ∃ x, modelMeasureMap q x = v then
    ∑ i, ∑ j ∈ Finset.Ioi i, (modelInterfaceArea q i j h.choose).toReal
  else 0

/-- The model profile at the measure vector of `x + Ω^m` is the sum of the model interface
areas at `x`. -/
@[simp]
theorem modelProfile_modelMeasureMap (x : simplexTangent (Fin q)) :
    modelProfile q (modelMeasureMap q x) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (modelInterfaceArea q i j x).toReal := by
  have h : ∃ y, modelMeasureMap q y = modelMeasureMap q x := ⟨x, rfl⟩
  rw [modelProfile, dite_eq_left_of_eq_true (eq_true h), modelMeasureMap_injective q h.choose_spec]

/-- For `2 ≤ q`, the model profile vanishes off the open simplex. -/
theorem modelProfile_eq_zero (hq : 2 ≤ q) {v : EuclideanSpace ℝ (Fin q)}
    (hv : ¬((∀ i, 0 < v i) ∧ ∑ i, v i = 1)) : modelProfile q v = 0 := by
  refine dite_eq_right_of_eq_false (eq_false fun h => hv ?_)
  exact (range_modelMeasureMap hq).le h

/-- The total Gaussian perimeter of the model cluster with two cells is its interface area. -/
private theorem modelCluster_two_perimeter (x : simplexTangent (Fin 2)) :
    (modelCluster le_rfl x).perimeter = modelInterfaceArea 2 0 1 x := by
  rw [← inner_smul_modelInterfaceNormal_one_zero x]
  set t := ⟪x, modelInterfaceNormal 1 0⟫
  have hn : ‖(modelInterfaceNormal 0 1 : simplexTangent (Fin 2))‖ = 1 := by
    rw [← Submodule.norm_coe, norm_modelInterfaceNormal zero_ne_one]
  have hcell : translatedModelCell (t • modelInterfaceNormal (1 : Fin 2) 0) 0 =
      {z | ⟪z, modelInterfaceNormal 0 1⟫ < -t} := by
    rw [translatedModelCell_two_smul_zero]
    ext z
    rw [mem_preimage, mem_Ioi, mem_ofPred_eq, ← neg_modelInterfaceNormal 1 0,
      inner_neg_right z (modelInterfaceNormal 1 0), neg_lt_neg_iff]
  rw [Cluster.perimeter_eq_weightedPerimeter_cell_zero contDiff_gaussianWeight,
    ← gaussianPerimeter_def, modelCluster_cell, hcell, gaussianPerimeter_setOf_inner_lt hn,
    gaussianPDFReal_zero_neg, modelInterfaceArea_two_smul]

/-- **The model profile is the perimeter of the model cluster.** For `2 ≤ q`, the model profile at
the measure vector of `x + Ω^m` is the total Gaussian perimeter `P_γ(x + Ω^m)`. -/
theorem modelProfile_modelMeasureMap_eq_toReal_perimeter (hq : 2 ≤ q)
    (x : simplexTangent (Fin q)) :
    modelProfile q (modelMeasureMap q x) = (modelCluster hq x).perimeter.toReal := by
  rw [modelProfile_modelMeasureMap]
  obtain rfl | hq3 := hq.eq_or_lt
  · have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [modelCluster_two_perimeter, Fin.sum_univ_two, h0, h1, Finset.sum_singleton,
      Finset.sum_empty, add_zero]
  · have hne (i : Fin q) : ∀ j ∈ Finset.Ioi i, modelInterfaceArea q i j x ≠ ⊤ := fun j hj =>
      modelInterfaceArea_ne_top hq3 x (Finset.mem_Ioi.1 hj).ne
    rw [modelCluster_perimeter hq3,
      ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.2 (hne i)]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.toReal_sum (hne i)).symm

/-- **The model profile is positive on the open simplex**, for `2 ≤ q`. -/
theorem modelProfile_pos (hq : 2 ≤ q) {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 < v i)
    (hv1 : ∑ i, v i = 1) : 0 < modelProfile q v := by
  obtain ⟨x, rfl⟩ := (range_modelMeasureMap hq).ge ⟨hv, hv1⟩
  rw [modelProfile_modelMeasureMap]
  have h01 : (⟨0, by omega⟩ : Fin q) < ⟨1, by omega⟩ := by simp
  exact Finset.sum_pos'
    (fun i _ => Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.sum_pos
      (fun j hj => toReal_modelInterfaceArea_pos hq x (Finset.mem_Ioi.1 hj).ne)
      ⟨_, Finset.mem_Ioi.2 h01⟩⟩

/-- For one cell there are no interfaces, and the model profile vanishes. -/
@[simp]
theorem modelProfile_one (v : EuclideanSpace ℝ (Fin 1)) : modelProfile 1 v = 0 := by
  have h (i : Fin 1) : Finset.Ioi i = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  simp [modelProfile, h]

/-- **The model profile for two cells**: `I_m(Φ(−t), Φ(t)) = φ(t)`. -/
theorem modelProfile_two (t : ℝ) :
    modelProfile 2 !₂[cdf (gaussianReal 0 1) (-t), cdf (gaussianReal 0 1) t] =
      gaussianPDFReal 0 1 t := by
  have hv : !₂[cdf (gaussianReal 0 1) (-t), cdf (gaussianReal 0 1) t] =
      modelMeasureMap 2 (t • modelInterfaceNormal 1 0) := by
    ext i
    fin_cases i
    · exact (modelMeasureMap_two_smul_zero t).symm
    · exact (modelMeasureMap_two_smul_one t).symm
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [hv, modelProfile_modelMeasureMap, Fin.sum_univ_two, h0, h1, Finset.sum_singleton,
    Finset.sum_empty, add_zero, modelInterfaceArea_two_smul,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]

end TauCeti
