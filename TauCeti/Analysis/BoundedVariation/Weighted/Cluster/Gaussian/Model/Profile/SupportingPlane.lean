/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Profile
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Diffeomorph
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Smoothness and supporting planes of the Gaussian model profile

The sum of the integrals of `z_i` over the respective cells `i` is `√2 I_m(Ψ(x))` by the
translation derivative of the measure map `Ψ`. The diagonal sum of this derivative is smooth,
so the smooth inverse of `Ψ` gives smoothness of the profile on the open simplex.
Almost every `z` belongs to the cell maximizing `z_i - x_i`. Integrating this inequality
gives a global supporting plane of slope `x / √2` at `Ψ(x)`.

## References

* E. Milman and J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Proposition 2.4 and equations (1.3)–(1.4).
-/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

variable {q : ℕ}

/-! ### The diagonal of the derivative of the measure map -/

private theorem fderiv_modelMeasureMap_single (x : simplexTangent (Fin q)) (i : Fin q) :
    fderiv ℝ (modelMeasureMap q) x
        ((simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)) i =
      -(√2)⁻¹ * ∑ j ∈ Finset.univ.erase i, (modelInterfaceArea q i j x).toReal := by
  let w := (simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)
  rw [fderiv_modelMeasureMap_apply_apply, Finset.mul_sum]
  rw [← Finset.sum_erase (a := i) (f := fun j => ⟪w, modelInterfaceNormal i j⟫ *
    (modelInterfaceArea q i j x).toReal) Finset.univ (by simp)]
  dsimp only [w]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    EuclideanSpace.inner_single_left, modelInterfaceNormal_apply]
  simp [Ne.symm (Finset.mem_erase.mp hj).1]

private theorem sum_fderiv_modelMeasureMap_single (x : simplexTangent (Fin q)) :
    ∑ i, fderiv ℝ (modelMeasureMap q) x
        ((simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)) i =
      -√2 * modelProfile q (modelMeasureMap q x) := by
  simp_rw [fderiv_modelMeasureMap_single]
  rw [← Finset.mul_sum, Finset.sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi _
    (fun i j => by rw [modelInterfaceArea_comm]), modelProfile_modelMeasureMap, two_nsmul]
  field_simp
  ring_nf
  simp [Real.sq_sqrt]

/-- The model perimeter is smooth as a function of the apex of the cluster. -/
theorem contDiff_modelProfile_modelMeasureMap (q : ℕ) :
    ContDiff ℝ ∞ (fun x => modelProfile q (modelMeasureMap q x)) := by
  have h : ContDiff ℝ ∞ (fun x => ∑ i, fderiv ℝ (modelMeasureMap q) x
      ((simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)) i) := by
    refine ContDiff.sum fun i _ => ?_
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).contDiff.comp
      (((contDiff_modelMeasureMap q).fderiv_right (by simp)).clm_apply contDiff_const)
  simp_rw [sum_fderiv_modelMeasureMap_single] at h
  simpa [← mul_assoc] using h.const_smul (-√2)⁻¹

/-- The Gaussian model profile is smooth on the relative interior of the simplex. -/
theorem contDiffOn_modelProfile (q : ℕ) :
    ContDiffOn ℝ ∞ (modelProfile q) {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1} := by
  refine ((contDiff_modelProfile_modelMeasureMap q).comp_contDiffOn
    (contDiffOn_invFun_modelMeasureMap q)).congr fun v hv => ?_
  simp only [Function.comp_apply, modelMeasureMap_invFun hv.1 hv.2]

/-! ### Supporting planes -/

private theorem integrable_coordinate_sub_mul (x : simplexTangent (Fin q)) (i : Fin q) :
    Integrable fun z : simplexTangent (Fin q) =>
      (z.val i - x.val i) * Real.exp (-gaussianWeight _ z) := by
  have h := integrable_inner_mul_exp_neg_gaussianWeight
    ((simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1))
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
  simp_rw [sub_mul]
  exact h.sub (integrable_exp_neg_gaussianWeight.const_mul (x.val i))

private theorem sum_integral_translatedModelCell (x y : simplexTangent (Fin q)) :
    ∑ i, ∫ z in translatedModelCell y i,
        (z.val i - x.val i) * Real.exp (-gaussianWeight _ z) =
      √2 * modelProfile q (modelMeasureMap q y) - ⟪x.val, modelMeasureMap q y⟫ := by
  have hsum := congrArg Neg.neg (sum_fderiv_modelMeasureMap_single y)
  rw [neg_mul, neg_neg, ← Finset.sum_neg_distrib] at hsum
  rw [← hsum, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w := (simplexTangent (Fin q)).orthogonalProjectionOnto (EuclideanSpace.single i 1)
  have heq (z : simplexTangent (Fin q)) : ⟪z, w⟫ = z.val i := by
    simp only [w, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hm : modelMeasureMap q y i =
      ∫ z in translatedModelCell y i, Real.exp (-gaussianWeight _ z) := by
    rw [modelMeasureMap_apply, ← measureReal_def, ← withDensity_exp_neg_gaussianWeight]
    exact MeasureTheory.measureReal_withDensity_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (isOpen_translatedModelCell y i).measurableSet.nullMeasurableSet
      continuous_exp_neg_gaussianWeight.aemeasurable
  rw [← integral_inner_mul_exp_neg_gaussianWeight_translatedModelCell, hm]
  simp_rw [← heq, sub_mul]
  rw [integral_sub (integrable_inner_mul_exp_neg_gaussianWeight w).integrableOn
    (integrable_exp_neg_gaussianWeight.const_mul _).integrableOn, integral_const_mul]
  simp only [w, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, RCLike.inner_apply, mul_comm]

private theorem sum_indicator_translatedModelCell {x z : simplexTangent (Fin q)}
    {i : Fin q} (hi : z ∈ translatedModelCell x i)
    (f : Fin q → simplexTangent (Fin q) → ℝ) :
    ∑ j, (translatedModelCell x j).indicator (f j) z = f i z := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), indicator_of_mem hi]
  intro j _ hji
  have hq : 2 ≤ q := by omega
  have hd := (modelCluster hq x).pairwise_disjoint hji.symm
  simp only [modelCluster_cell] at hd
  exact indicator_of_notMem (disjoint_left.mp hd hi) _

/-- The affine functional of slope `x / √2` through the profile at `Ψ(x)` dominates it at
every other model mass vector. -/
theorem modelProfile_modelMeasureMap_sub_le (x y : simplexTangent (Fin q)) :
    modelProfile q (modelMeasureMap q y) - modelProfile q (modelMeasureMap q x) ≤
      (√2)⁻¹ * ⟪x.val, modelMeasureMap q y - modelMeasureMap q x⟫ := by
  by_cases hq : q ≤ 1
  · have := subsingleton_simplexTangent (ι := Fin q) (by simpa)
    simp [Subsingleton.elim x y]
  have hq2 : 2 ≤ q := by omega
  let f (i : Fin q) (z : simplexTangent (Fin q)) :=
    (z.val i - x.val i) * Real.exp (-gaussianWeight _ z)
  let g (a : simplexTangent (Fin q)) (i : Fin q) := (translatedModelCell a i).indicator (f i)
  have hint (a : simplexTangent (Fin q)) (i : Fin q) : Integrable (g a i) :=
    (integrable_coordinate_sub_mul x i).indicator (isOpen_translatedModelCell a i).measurableSet
  have heq (a : simplexTangent (Fin q)) :
      ∫ z, ∑ i, g a i z =
        √2 * modelProfile q (modelMeasureMap q a) - ⟪x.val, modelMeasureMap q a⟫ := by
    rw [integral_finsetSum _ (fun i _ => hint a i), ← sum_integral_translatedModelCell]
    exact Finset.sum_congr rfl fun i _ =>
      integral_indicator (isOpen_translatedModelCell a i).measurableSet
  have hmem (a : simplexTangent (Fin q)) : ∀ᵐ z ∂volume, ∃ i, z ∈ translatedModelCell a i := by
    have h := mem_ae_iff.mpr (modelCluster hq2 a).volume_compl_iUnion
    filter_upwards [h] with z hz
    simpa only [mem_iUnion, modelCluster_cell] using hz
  have hle : ∫ z, ∑ i, g y i z ≤ ∫ z, ∑ i, g x i z := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hint y i)
      (integrable_finsetSum _ fun i _ => hint x i) ?_
    filter_upwards [hmem x, hmem y] with z hx hy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    dsimp only [g]
    rw [sum_indicator_translatedModelCell hj, sum_indicator_translatedModelCell hi]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    obtain rfl | hji := eq_or_ne j i
    · exact le_rfl
    exact ((mem_modelCell.mp (mem_translatedModelCell.mp hi)) j hji).le
  rw [heq, heq] at hle
  rw [inner_sub_right, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < √2)]
  linarith

end TauCeti
