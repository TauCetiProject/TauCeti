/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Profile
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Derivative
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Perimeter
import TauCeti.Analysis.BoundedVariation.Weighted.Translation

/-!
# The Gaussian model profile as a first moment

Let `x + Ω^m` be the canonical model cluster with apex `x` in the tangent space
`simplexTangent (Fin q)` of the simplex, `γ` the standard Gaussian measure there, `Ψ` the measure
map (`TauCeti.modelMeasureMap`) and `A^m_ij(x)` the model interface areas. Moving the cell
`x + Ω^m_i` in the direction of the `i`-th unit vector changes its Gaussian measure at the rate
`−∫_{x + Ω^m_i} z_i dγ(z)`, and also at the rate `−(√2)⁻¹ Σ_{j ≠ i} A^m_ij(x)`. Hence the total
perimeter of the model cluster is a first moment of its cells:

`I_m(Ψ(x)) = (√2)⁻¹ Σ_i ∫_{x + Ω^m_i} z_i dγ(z)`.

Unlike the interface areas, the moments are integrals over open sets, and they depend continuously
on the cells also when some of the cells become empty.

## Main statements

* `TauCeti.setIntegral_translatedModelCell`: `∫_{x + Ω^m_i} z_i dγ(z) = (√2)⁻¹ Σ_{j ≠ i} A^m_ij(x)`;
* `TauCeti.modelProfile_modelMeasureMap_eq_sum_setIntegral`: the model profile as a first moment.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

variable {q : ℕ}

/-- The `i`-th coordinate of a sum-zero vector is its inner product with `q⁻¹` times the cell
ray `q e_i − (1, …, 1)`. -/
private theorem inner_inv_smul_modelCellRay (z : simplexTangent (Fin q)) (i : Fin q) :
    ⟪z, (q : ℝ)⁻¹ • modelCellRay i⟫ = z.val i := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  exact (real_inner_smul_right z _ _).trans (by rw [inner_modelCellRay, inv_mul_cancel_left₀ hq])

private theorem hasDerivAt_modelMeasureMap_cellRay (x : simplexTangent (Fin q)) (i : Fin q) :
    HasDerivAt (fun t : ℝ => modelMeasureMap q (x + t • ((q : ℝ)⁻¹ • modelCellRay i)) i)
      (-((√2)⁻¹ * ∑ j ∈ Finset.univ.erase i, (modelInterfaceArea q i j x).toReal)) 0 := by
  convert hasDerivAt_modelMeasureMap_apply x ((q : ℝ)⁻¹ • modelCellRay i) i using 1
  rw [← Finset.filter_ne', Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, inner_inv_smul_modelCellRay, modelInterfaceNormal_apply]
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj, hj.symm]

/-- **The first moment of a model cell.** The integral of the `i`-th coordinate over the model cell
`x + Ω^m_i` is `(√2)⁻¹` times the total area of its interfaces with the other cells. -/
theorem setIntegral_translatedModelCell (x : simplexTangent (Fin q)) (i : Fin q) :
    ∫ z in translatedModelCell x i, z.val i ∂stdGaussian (simplexTangent (Fin q)) =
      (√2)⁻¹ * ∑ j ∈ Finset.univ.erase i, (modelInterfaceArea q i j x).toReal := by
  have h := hasDerivAt_measureReal_stdGaussian_smul_vadd_setIntegral
    (translatedModelCell x i) ((q : ℝ)⁻¹ • modelCellRay i)
  simp only [inner_inv_smul_modelCellRay] at h
  refine neg_injective (h.unique ?_)
  convert hasDerivAt_modelMeasureMap_cellRay x i using 1
  funext t
  rw [modelMeasureMap_apply, translatedModelCell_eq_vadd, translatedModelCell_eq_vadd,
    vadd_vadd, add_comm x, measureReal_def]

/-- **The model profile is a first moment.** The total Gaussian perimeter of the model cluster
`x + Ω^m` is `(√2)⁻¹ Σ_i ∫_{x + Ω^m_i} z_i dγ(z)`. -/
theorem modelProfile_modelMeasureMap_eq_sum_setIntegral (x : simplexTangent (Fin q)) :
    modelProfile q (modelMeasureMap q x) = (√2)⁻¹ *
      ∑ i, ∫ z in translatedModelCell x i, z.val i ∂stdGaussian (simplexTangent (Fin q)) := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ * 2 = (1 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt two_pos.le, inv_mul_cancel₀ two_ne_zero]
  rw [Finset.sum_congr rfl fun i _ => setIntegral_translatedModelCell x i, ← Finset.mul_sum,
    Finset.sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi _ fun i j => by rw [modelInterfaceArea_comm],
    modelProfile_modelMeasureMap, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, ← mul_assoc, h2,
    one_mul]

end TauCeti
