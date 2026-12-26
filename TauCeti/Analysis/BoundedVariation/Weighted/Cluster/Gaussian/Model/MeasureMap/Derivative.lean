/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Area
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.InterfaceOperator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Perimeter
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.TwoCells
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.BoundedVariation.Weighted.Translation

/-!
# The derivative of the measure map of the canonical Gaussian model clusters

Let `Ψ(x) = γ(x + Ω^m)` be the measure map of the canonical model clusters
(`TauCeti.modelMeasureMap`) on the tangent space `simplexTangent (Fin q)`. This file proves that `Ψ`
is `C^∞` (`TauCeti.contDiff_modelMeasureMap`) and that its derivative at every apex `x` is
`−L_{A^m(x)}/√2` (`TauCeti.hasFDerivAt_modelMeasureMap`), where
`L_A = Σ_{i<j} A_ij (e_i − e_j)(e_i − e_j)ᵀ` is the interface operator
(`TauCeti.interfaceOperator`) of the model interface areas `A^m_ij(x)`
(`TauCeti.modelInterfaceArea`).

The derivative of `t ↦ γ(t w + s)` at `0` is the Gaussian flux of `w` out of `s`. The reduced
boundary of the cell `x + Ω^m_i` is, up to an `H^{q−2}`-null set, the union of the interfaces with
the other cells, and the outer normal on the interface with `x + Ω^m_j` is `n_ij = (e_j − e_i)/√2`.
So `∂_w Ψ_i(x) = Σ_{j ≠ i} ⟨w, n_ij⟩ A^m_ij(x)`, which is the `i`-th coordinate of
`−L_{A^m(x)} w/√2`. This needs the dimension `q − 1` of the tangent space to be at least `2`; for
`q = 2` the tangent space is a line and the same formula is read off from the explicit
`Ψ(t u) = (Φ(−t), Φ(t))` and `A^m_01(t u) = φ(t)`. For `q ≤ 1` the tangent space is trivial.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Lemma 2.1.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory Module Filter
open scoped ContDiff ENNReal Pointwise RealInnerProductSpace

namespace TauCeti

variable {q : ℕ}

/-- **The measure map is `C^∞`.** -/
theorem contDiff_modelMeasureMap (q : ℕ) : ContDiff ℝ ∞ (modelMeasureMap q) := by
  rw [contDiff_euclidean]
  intro i
  have h (x : simplexTangent (Fin q)) : modelMeasureMap q x i =
      (stdGaussian (simplexTangent (Fin q))).real (x +ᵥ modelCell q i) := by
    rw [modelMeasureMap_apply, translatedModelCell_eq_vadd, measureReal_def]
  simp only [h]
  exact contDiff_measureReal_stdGaussian_vadd _

/-- **The outer normal along a face of the model cluster.** If `z` is a simple tie of the face `ij`
and lies on the reduced boundary of the cell `x + Ω^m_i`, then the outer normal of the cell at `z`
is `n_ij = (e_j − e_i)/√2`. -/
theorem outerNormal_translatedModelCell_of_simpleTie (hq : 3 ≤ q) {i j : Fin q}
    {x z : simplexTangent (Fin q)} (hz : z ∈ x +ᵥ modelInterface q i j)
    (hsimple : ∀ k, k ≠ i → k ≠ j → (z - x).val k < (z - x).val i)
    (hzr : z ∈ reducedBoundary volume ⊤ (translatedModelCell x i)) :
    outerNormal volume ⊤ (translatedModelCell x i) z = modelInterfaceNormal i j := by
  obtain rfl | hij := eq_or_ne i j
  · -- For `i = j` the point `z` lies in the open cell, not on its boundary.
    have hmem : z ∈ translatedModelCell x i :=
      mem_translatedModelCell.2 (mem_modelCell.2 fun k hk => hsimple k hk hk)
    have hfr := reducedBoundary_subset_frontier hzr
    rw [(isOpen_translatedModelCell x i).frontier_eq] at hfr
    exact absurd hmem hfr.2
  have hn : 2 ≤ finrank ℝ (simplexTangent (Fin q)) :=
    two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
  have hnorm : ‖(modelInterfaceNormal i j : simplexTangent (Fin q))‖ = 1 := by
    rw [← Submodule.norm_coe, norm_modelInterfaceNormal hij]
  refine outerNormal_eq_of_eventually_mem_iff_inner_sub_lt hn hnorm hzr ?_
  filter_upwards [(translatedModelCell_eventuallyEq_halfSpace_of_simpleTie hij.symm
    hsimple).mem_iff] with y hy
  have h2 : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hyz : ⟪y - z, modelInterfaceNormal i j⟫ =
      (√2)⁻¹ * (⟪y, modelCellNormal i j⟫ - ⟪x, modelCellNormal i j⟫) := by
    rw [inner_sub_left, inner_modelInterfaceNormal_eq_of_mem_vadd_modelInterface hz,
      modelInterfaceNormal_def, real_inner_smul_right y, real_inner_smul_right x, mul_sub]
  rw [hy, hyz]
  exact sub_neg.symm.trans (smul_neg_iff_of_pos_left h2).symm

/-- The Gaussian density is integrable on the interfaces of the model cluster. -/
private theorem integrableOn_modelCluster_interface (hq : 3 ≤ q) (x : simplexTangent (Fin q))
    {i j : Fin q} (hij : i ≠ j) :
    IntegrableOn (fun z => Real.exp (-gaussianWeight (simplexTangent (Fin q)) z))
      ((modelCluster (Nat.le_of_succ_le hq) x).interface i j)
      μHE[finrank ℝ (simplexTangent (Fin q)) - 1] := by
  refine ⟨continuous_exp_neg_gaussianWeight.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← Cluster.interfaceArea_def, modelCluster_interfaceArea (Nat.le_of_succ_le hq) x hij]
  exact (modelInterfaceArea_ne_top x hij).lt_top

/-- On the interface `ij` of the model cluster the outer normal of the cell `i` is `n_ij`, up to an
`H^{q−2}`-null set. -/
private theorem ae_outerNormal_eq_of_mem_interface (hq : 3 ≤ q) (x : simplexTangent (Fin q))
    {i j : Fin q} (hij : i ≠ j) :
    ∀ᵐ z ∂(μHE[finrank ℝ (simplexTangent (Fin q)) - 1]).restrict
      ((modelCluster (Nat.le_of_succ_le hq) x).interface i j),
      outerNormal volume ⊤ (translatedModelCell x i) z = modelInterfaceNormal i j := by
  have hdim : finrank ℝ (simplexTangent (Fin q)) - 1 = q - 2 := by
    rw [finrank_simplexTangent, Fintype.card_fin]
    omega
  have hsub := modelCluster_interface_subset_vadd_modelInterface (Nat.le_of_succ_le hq) x i j
  rw [hdim]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_vadd_modelInterface_simpleTie x hij),
    ae_restrict_mem (Cluster.measurableSet_interface _ i j)] with z hsimple hz
  refine outerNormal_translatedModelCell_of_simpleTie hq (hsub hz) hsimple ?_
  simpa only [modelCluster_cell] using (Cluster.mem_interface.1 hz).1

/-- Up to an `H^{q−2}`-null set, the reduced boundary of a cell of the model cluster is the union of
the interfaces with the other cells. -/
private theorem reducedBoundary_translatedModelCell_ae_eq (hq : 3 ≤ q)
    (x : simplexTangent (Fin q)) (i : Fin q) :
    reducedBoundary volume ⊤ (translatedModelCell x i)
      =ᵐ[μHE[finrank ℝ (simplexTangent (Fin q)) - 1]]
        ⋃ j : {j // j ≠ i}, (modelCluster (Nat.le_of_succ_le hq) x).interface i j := by
  have h := (modelCluster (Nat.le_of_succ_le hq) x).reducedBoundary_biUnion_cell_ae_eq
    contDiff_gaussianWeight {i}
  have hU : ⋃ p ∈ ({i} : Finset (Fin q)) ×ˢ {i}ᶜ,
      (modelCluster (Nat.le_of_succ_le hq) x).interface p.1 p.2 =
        ⋃ j : {j // j ≠ i}, (modelCluster (Nat.le_of_succ_le hq) x).interface i j := by
    ext z
    simp
  rwa [Finset.set_biUnion_singleton, modelCluster_cell, hU] at h

/-- **The Gaussian flux of a constant field out of a model cell.** For `3 ≤ q`, the flux of `w` out
of the cell `x + Ω^m_i` is `Σ_j ⟨w, n_ij⟩ A^m_ij(x)`; the term `j = i` vanishes because
`n_ii = 0`. -/
theorem integral_reducedBoundary_translatedModelCell (hq : 3 ≤ q)
    (x w : simplexTangent (Fin q)) (i : Fin q) :
    ∫ z in reducedBoundary volume ⊤ (translatedModelCell x i),
        ⟪w, outerNormal volume ⊤ (translatedModelCell x i) z⟫ *
          Real.exp (-gaussianWeight (simplexTangent (Fin q)) z)
        ∂μHE[finrank ℝ (simplexTangent (Fin q)) - 1] =
      ∑ j, ⟪w, modelInterfaceNormal i j⟫ * (modelInterfaceArea q i j x).toReal := by
  classical
  set Ω := modelCluster (Nat.le_of_succ_le hq) x
  set f : simplexTangent (Fin q) → ℝ := fun z =>
    ⟪w, outerNormal volume ⊤ (translatedModelCell x i) z⟫ *
      Real.exp (-gaussianWeight (simplexTangent (Fin q)) z)
  have hbd := reducedBoundary_translatedModelCell_ae_eq hq x i
  have hf (j : {j // j ≠ i}) : f =ᵐ[(μHE[finrank ℝ (simplexTangent (Fin q)) - 1]).restrict
      (Ω.interface i j)] fun z => ⟪w, modelInterfaceNormal i j⟫ *
        Real.exp (-gaussianWeight (simplexTangent (Fin q)) z) := by
    filter_upwards [ae_outerNormal_eq_of_mem_interface hq x j.property.symm] with z hz
    simp only [f, hz]
  have hint : IntegrableOn f (⋃ j : {j // j ≠ i}, Ω.interface i j)
      μHE[finrank ℝ (simplexTangent (Fin q)) - 1] :=
    integrableOn_finite_iUnion.2 fun j =>
      ((integrableOn_modelCluster_interface hq x j.property.symm).const_mul _).congr (hf j).symm
  have hdisj : Pairwise (Function.onFun (AEDisjoint μHE[finrank ℝ (simplexTangent (Fin q)) - 1])
      fun j : {j // j ≠ i} => Ω.interface i j) := fun j k hjk =>
    Ω.aedisjoint_interface contDiff_gaussianWeight j.property.symm k.property.symm
      fun h => hjk (Subtype.ext (Sym2.congr_right.1 h))
  rw [setIntegral_congr_set hbd, integral_iUnion_ae (s := fun j : {j // j ≠ i} => Ω.interface i j)
    (fun j => (Ω.measurableSet_interface i j).nullMeasurableSet) hdisj hint, tsum_fintype]
  have hval (j : {j // j ≠ i}) : ∫ z in Ω.interface i j, f z
      ∂μHE[finrank ℝ (simplexTangent (Fin q)) - 1] =
        ⟪w, modelInterfaceNormal i j⟫ * (modelInterfaceArea q i j x).toReal := by
    rw [integral_congr_ae (hf j), integral_const_mul, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
      continuous_exp_neg_gaussianWeight.aestronglyMeasurable, ← Cluster.interfaceArea_def,
      modelCluster_interfaceArea (Nat.le_of_succ_le hq) x j.property.symm]
  -- The term `j = i` of the full sum vanishes.
  rw [Finset.sum_congr rfl fun j _ => hval j,
    ← Finset.sum_subtype (Finset.univ.erase i) (by simp) fun j =>
      ⟪w, modelInterfaceNormal i j⟫ * (modelInterfaceArea q i j x).toReal]
  exact Finset.sum_erase _ (by simp)

/-- The directional derivatives of the measure map for two cells. -/
private theorem hasDerivAt_modelMeasureMap_two_apply (x w : simplexTangent (Fin 2)) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => modelMeasureMap 2 (x + t • w) i)
      (∑ j, ⟪w, modelInterfaceNormal i j⟫ * (modelInterfaceArea 2 i j x).toReal) 0 := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, x = s • modelInterfaceNormal 1 0 :=
    ⟨_, (inner_modelInterfaceNormal_one_zero_smul_self x).symm⟩
  set r := ⟪w, modelInterfaceNormal 1 0⟫ with hr
  have hw : w = r • modelInterfaceNormal 1 0 :=
    (inner_modelInterfaceNormal_one_zero_smul_self w).symm
  have hr' : ⟪w, modelInterfaceNormal 0 1⟫ = -r := by
    rw [hr, ← neg_modelInterfaceNormal, inner_neg_right]
  have hline (t : ℝ) : s • modelInterfaceNormal (1 : Fin 2) 0 + t • w =
      (s + t * r) • modelInterfaceNormal 1 0 := by
    rw [hw, smul_smul, add_smul]
  have hinner : HasDerivAt (fun t : ℝ => s + t * r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const r).const_add s
  have harea : (modelInterfaceArea 2 0 1 (s • modelInterfaceNormal 1 0)).toReal =
      gaussianPDFReal 0 1 s := by
    rw [modelInterfaceArea_two_smul, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 s)]
  have h0 : HasDerivAt (fun t : ℝ => modelMeasureMap 2 (s • modelInterfaceNormal 1 0 + t • w) 0)
      (-r * gaussianPDFReal 0 1 s) 0 := by
    simp only [hline]
    refine ((hasDerivAt_modelMeasureMap_two_smul_apply_zero (s + 0 * r)).comp (0 : ℝ)
      hinner).congr_deriv ?_
    rw [zero_mul, add_zero]
    ring
  match i with
  | 0 =>
    simpa only [Fin.sum_univ_two, modelInterfaceNormal_self, inner_zero_right, zero_mul, zero_add,
      hr', harea] using h0
  | 1 =>
    have h1 (t : ℝ) : modelMeasureMap 2 (s • modelInterfaceNormal 1 0 + t • w) 1 =
        1 - modelMeasureMap 2 (s • modelInterfaceNormal 1 0 + t • w) 0 := by
      rw [← sum_modelMeasureMap two_pos (s • modelInterfaceNormal 1 0 + t • w), Fin.sum_univ_two]
      ring
    simp only [h1, Fin.sum_univ_two, modelInterfaceNormal_self, inner_zero_right, zero_mul,
      add_zero, ← hr, modelInterfaceArea_comm 2 1 0, harea]
    simpa using h0.const_sub 1

private theorem modelMeasureMap_add_apply (x y : simplexTangent (Fin q)) (i : Fin q) :
    modelMeasureMap q (x + y) i =
      (stdGaussian (simplexTangent (Fin q))).real (y +ᵥ translatedModelCell x i) := by
  rw [modelMeasureMap_apply, translatedModelCell_eq_vadd, translatedModelCell_eq_vadd,
    vadd_vadd, add_comm x, measureReal_def]

/-- **The directional derivatives of the measure map**:
`∂_w Ψ_i(x) = Σ_j ⟨w, n_ij⟩ A^m_ij(x)`; the term `j = i` vanishes because `n_ii = 0`. -/
theorem hasDerivAt_modelMeasureMap_apply (x w : simplexTangent (Fin q)) (i : Fin q) :
    HasDerivAt (fun t : ℝ => modelMeasureMap q (x + t • w) i)
      (∑ j, ⟪w, modelInterfaceNormal i j⟫ * (modelInterfaceArea q i j x).toReal) 0 := by
  obtain hq | rfl | hq := lt_trichotomy q 2
  · -- The tangent space is trivial, so `w = 0`.
    have := subsingleton_simplexTangent (ι := Fin q) (by rw [Fintype.card_fin]; omega)
    simpa [Subsingleton.elim w 0] using hasDerivAt_const (0 : ℝ) (modelMeasureMap q x i)
  · exact hasDerivAt_modelMeasureMap_two_apply x w i
  have hn : 2 ≤ finrank ℝ (simplexTangent (Fin q)) :=
    two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
  simp only [modelMeasureMap_add_apply]
  rw [← integral_reducedBoundary_translatedModelCell hq]
  exact hasDerivAt_measureReal_stdGaussian_smul_vadd hn
    (isOpen_translatedModelCell x i).measurableSet.nullMeasurableSet
    (gaussianPerimeter_translatedModelCell_lt_top (Nat.le_of_succ_le hq) x i).ne w

/-- The components of the Fréchet derivative are the sums of the interface fluxes. -/
theorem fderiv_modelMeasureMap_apply_apply (x w : simplexTangent (Fin q)) (i : Fin q) :
    fderiv ℝ (modelMeasureMap q) x w i =
      ∑ j, ⟪w, modelInterfaceNormal i j⟫ * (modelInterfaceArea q i j x).toReal := by
  have hd := ((contDiff_modelMeasureMap q).differentiable (by simp) x).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => modelMeasureMap q (x + t • w) i)
      (fderiv ℝ (modelMeasureMap q) x w i) 0 :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hd.hasLineDerivAt w)
  exact h1.unique (hasDerivAt_modelMeasureMap_apply x w i)

/-- The first moment of a model cell in direction `w` is minus the corresponding
directional derivative of its mass. -/
theorem integral_inner_mul_exp_neg_gaussianWeight_translatedModelCell
    (x w : simplexTangent (Fin q)) (i : Fin q) :
    ∫ z in translatedModelCell x i, ⟪z, w⟫ * Real.exp (-gaussianWeight _ z) =
      -(fderiv ℝ (modelMeasureMap q) x w i) := by
  have h := hasDerivAt_modelMeasureMap_apply x w i
  simp only [modelMeasureMap_add_apply] at h
  have ht := hasDerivAt_measureReal_stdGaussian_smul_vadd_integral
    (isOpen_translatedModelCell x i).measurableSet.nullMeasurableSet w
  rw [fderiv_modelMeasureMap_apply_apply, h.unique ht]
  simp only [neg_mul, integral_neg, neg_neg]

/-- **The derivative of the measure map.** The derivative of `Ψ` at `x` is `−L_{A^m(x)}/√2`, with
`L_A` the interface operator and `A^m_ij(x)` the model interface areas. -/
theorem hasFDerivAt_modelMeasureMap (x : simplexTangent (Fin q)) :
    HasFDerivAt (modelMeasureMap q)
      (-(√2)⁻¹ • (interfaceOperator q fun i j => (modelInterfaceArea q i j x).toReal).comp
        (simplexTangent (Fin q)).subtypeL) x := by
  have hd := ((contDiff_modelMeasureMap q).differentiable (by simp) x).hasFDerivAt
  convert hd using 1
  ext w i
  rw [fderiv_modelMeasureMap_apply_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, PiLp.smul_apply, smul_eq_mul]
  rw [interfaceOperator_apply_apply fun i j => by rw [modelInterfaceArea_comm], Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_modelInterfaceNormal]
  ring

end TauCeti
