/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Interface
import TauCeti.Analysis.BoundedVariation.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.FaceMeasure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace

/-!
# Interface areas of canonical Gaussian model clusters

On the tangent space `simplexTangent (Fin q)` of the probability simplex, of dimension `q - 1`,
with Gaussian weight `W`, the **model interface area** of the labels `i`, `j` at the apex `x` is
`A^m_ij(x) = ∫_{x + Σ^m_ij} e^{−W} dH^{q−2}` (`TauCeti.modelInterfaceArea`), the
`e^{−W} H^{q−2}`-measure of the translated closed face `x + Σ^m_ij`
(`TauCeti.modelInterface`). It is used for distinct labels only.

For `3 ≤ q`, so that the tangent space has dimension at least `2`, the reduced-boundary interface
`Σ_ij = ∂*Ω_i ∩ ∂*Ω_j` of the model cluster `x + Ω^m` (`TauCeti.modelCluster`) and the closed
face `x + Σ^m_ij` agree up to an `H^{q−2}`-null set
(`TauCeti.modelCluster_interface_ae_eq_vadd_modelInterface`): the interface lies in the face,
and at a simple tie of the face the two cells are locally complementary half-spaces, so the tie
lies on the essential boundaries of both cells, which agree with their reduced boundaries up to
`H^{q−2}`-null sets. The closed face also contains the strata where three or more cells meet,
which are null. Hence the interface areas of the model cluster are the model interface areas
(`TauCeti.modelCluster_interfaceArea`), and the total Gaussian perimeter of the model cluster
is `P_γ(x + Ω^m) = Σ_{i<j} A^m_ij(x)` (`TauCeti.modelCluster_perimeter`).

For distinct labels the model interface areas are positive (`TauCeti.modelInterfaceArea_pos`): the
weight `e^{−W}` is positive everywhere and the closed face has positive `H^{q−2}`-measure
(`TauCeti.euclideanHausdorffMeasure_vadd_modelInterface_pos`).

## Main statements

* `TauCeti.modelInterfaceArea`: the model interface area `A^m_ij(x)`;
* `TauCeti.mem_essentialBoundary_translatedModelCell_of_simpleTie`: a simple tie of the face `ij`
  lies on the essential boundary of the cell `x + Ω^m_i`;
* `TauCeti.modelCluster_interface_ae_eq_vadd_modelInterface`: interface and closed face agree up
  to an `H^{q−2}`-null set;
* `TauCeti.modelCluster_interfaceArea`, `TauCeti.modelCluster_perimeter`: the interface areas
  and the total perimeter of the model cluster;
* `TauCeti.modelInterfaceArea_ne_top`: the model interface areas are finite;
* `TauCeti.modelInterfaceArea_pos`: the model interface areas of distinct labels are positive.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), §2.1.
-/

public section

noncomputable section

open Set MeasureTheory Module Filter
open scoped ENNReal Pointwise RealInnerProductSpace

namespace TauCeti

/-- The **model interface area** `A^m_ij(x) = ∫_{x + Σ^m_ij} e^{−W} dH^{q−2}` of the labels `i`
and `j` at the apex `x`: the `e^{−W} H^{q−2}`-measure of the translated closed face
`x + Σ^m_ij`, where `W` is the Gaussian weight of `simplexTangent (Fin q)`. It is used for
distinct labels only; for `i = j` the face is the closure of a cell. -/
def modelInterfaceArea (q : ℕ) (i j : Fin q) (x : simplexTangent (Fin q)) : ℝ≥0∞ :=
  ∫⁻ z in x +ᵥ modelInterface q i j,
    ENNReal.ofReal (Real.exp (-gaussianWeight (simplexTangent (Fin q)) z)) ∂μHE[q - 2]

/-- Unfolding `TauCeti.modelInterfaceArea`. -/
theorem modelInterfaceArea_def (q : ℕ) (i j : Fin q) (x : simplexTangent (Fin q)) :
    modelInterfaceArea q i j x = ∫⁻ z in x +ᵥ modelInterface q i j,
      ENNReal.ofReal (Real.exp (-gaussianWeight (simplexTangent (Fin q)) z)) ∂μHE[q - 2] :=
  (rfl)

/-- Reversing the two labels leaves the model interface area unchanged. -/
theorem modelInterfaceArea_comm (q : ℕ) (i j : Fin q) (x : simplexTangent (Fin q)) :
    modelInterfaceArea q i j x = modelInterfaceArea q j i x := by
  rw [modelInterfaceArea_def, modelInterfaceArea_def, modelInterface_comm]

/-- The Hausdorff dimension `q − 2` of the faces is one less than the dimension of the tangent
space. -/
private theorem finrank_simplexTangent_fin_sub_one (q : ℕ) :
    finrank ℝ (simplexTangent (Fin q)) - 1 = q - 2 := by
  rw [finrank_simplexTangent, Fintype.card_fin]
  omega

/-- **Simple ties lie on the essential boundary.** If `z` lies on the translated closed face
`x + Σ^m_ij` of distinct labels and no third coordinate of `z - x` attains the maximum, then `z`
lies on the essential boundary of the cell `x + Ω^m_i`: near `z` the cell is the open half-space
`{y | ⟪y, e_j - e_i⟫ < ⟪x, e_j - e_i⟫}`, whose boundary hyperplane contains `z`. -/
theorem mem_essentialBoundary_translatedModelCell_of_simpleTie {q : ℕ} {i j : Fin q}
    {x z : simplexTangent (Fin q)} (hij : i ≠ j) (hz : z ∈ x +ᵥ modelInterface q i j)
    (hsimple : ∀ k, k ≠ i → k ≠ j → (z - x).val k < (z - x).val i) :
    z ∈ essentialBoundary volume (translatedModelCell x i) := by
  rw [mem_essentialBoundary_congr_of_eventuallyEq
      (translatedModelCell_eventuallyEq_halfSpace_of_simpleTie hij.symm hsimple),
    essentialBoundary_setOf_inner_lt (modelCellNormal_ne_zero hij.symm)]
  have h := val_sub_eq_of_mem_vadd_modelInterface hz
  simp only [Submodule.coe_sub, PiLp.sub_apply] at h
  simp only [mem_ofPred_eq, inner_modelCellNormal]
  linarith

/-- **The interface of the model cluster is its closed face, up to a null set.** For `3 ≤ q`,
so that the tangent space has dimension at least `2`, and distinct labels, the reduced-boundary
interface `Σ_ij` of the model cluster `x + Ω^m` and the translated closed face `x + Σ^m_ij` agree
up to an `H^{q−2}`-null set. -/
theorem modelCluster_interface_ae_eq_vadd_modelInterface {q : ℕ} (hq : 3 ≤ q)
    (x : simplexTangent (Fin q)) {i j : Fin q} (hij : i ≠ j) :
    (modelCluster (Nat.le_of_succ_le hq) x).interface i j =ᵐ[μHE[q - 2]]
      x +ᵥ modelInterface q i j := by
  set Ω := modelCluster (Nat.le_of_succ_le hq) x
  have hdim := finrank_simplexTangent_fin_sub_one q
  have hn : 2 ≤ finrank ℝ (simplexTangent (Fin q)) :=
    two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
  -- Off an `H^{q−2}`-null set, essential boundary points of a cell lie on its reduced boundary.
  have hred (k : Fin q) : ∀ᵐ z ∂μHE[q - 2],
      z ∈ essentialBoundary volume (translatedModelCell x k) →
        z ∈ reducedBoundary volume ⊤ (translatedModelCell x k) := by
    have h := essentialBoundary_inter_ae_eq_reducedBoundary (μ := volume)
      (Ω := (⊤ : TopologicalSpace.Opens (simplexTangent (Fin q)))) hn
      (s := Ω.cell k) (locallyIntegrableOn_indicator_const
        ((Ω.nullMeasurableSet_cell k).mono Measure.restrict_le_self) 1)
      (Ω.exists_totalVariationOn_indicator_cell_ne_top contDiff_gaussianWeight k)
    rw [hdim, modelCluster_cell] at h
    filter_upwards [h.mem_iff] with z hz hess
    exact hz.1 ⟨hess, trivial⟩
  refine ae_eq_set.2 ⟨by
    rw [sdiff_eq_empty.2 (modelCluster_interface_subset_vadd_modelInterface _ x i j),
      measure_empty], ?_⟩
  -- A simple tie of the face lies on the essential, hence reduced, boundaries of both cells.
  have hae : ∀ᵐ z ∂(μHE[q - 2]).restrict (x +ᵥ modelInterface q i j),
      z ∈ Ω.interface i j := by
    filter_upwards [ae_vadd_modelInterface_simpleTie x hij, ae_restrict_mem
        ((isClosed_modelInterface q i j).vadd x).measurableSet,
      ae_restrict_of_ae (hred i), ae_restrict_of_ae (hred j)] with z hsimple hz hi hj
    have hzji : z ∈ x +ᵥ modelInterface q j i := by rwa [modelInterface_comm]
    have hval := val_sub_eq_of_mem_vadd_modelInterface hz
    have hsimple' : ∀ k, k ≠ j → k ≠ i → (z - x).val k < (z - x).val j := fun k hkj hki =>
      hval ▸ hsimple k hki hkj
    rw [Cluster.mem_interface, modelCluster_cell, modelCluster_cell]
    exact ⟨hi (mem_essentialBoundary_translatedModelCell_of_simpleTie hij hz hsimple),
      hj (mem_essentialBoundary_translatedModelCell_of_simpleTie hij.symm hzji hsimple')⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [(ae_restrict_iff' ((isClosed_modelInterface q i j).vadd x).measurableSet).1
    hae] with z hz hzd
  exact hzd.2 (hz hzd.1)

/-- **The interface areas of the model cluster.** For `3 ≤ q` and distinct labels, the
interface area `A_ij` of the model cluster `x + Ω^m` is the model interface area `A^m_ij(x)`. -/
theorem modelCluster_interfaceArea {q : ℕ} (hq : 3 ≤ q) (x : simplexTangent (Fin q))
    {i j : Fin q} (hij : i ≠ j) :
    (modelCluster (Nat.le_of_succ_le hq) x).interfaceArea i j = modelInterfaceArea q i j x := by
  have hdim := finrank_simplexTangent_fin_sub_one q
  rw [Cluster.interfaceArea_def, modelInterfaceArea_def, hdim]
  exact setLIntegral_congr (modelCluster_interface_ae_eq_vadd_modelInterface hq x hij)

/-- **The total Gaussian perimeter of the model cluster** is the sum of its model interface
areas: `P_γ(x + Ω^m) = Σ_{i<j} A^m_ij(x)`, for `3 ≤ q`. -/
theorem modelCluster_perimeter {q : ℕ} (hq : 3 ≤ q) (x : simplexTangent (Fin q)) :
    (modelCluster (Nat.le_of_succ_le hq) x).perimeter =
      ∑ i, ∑ j ∈ Finset.Ioi i, modelInterfaceArea q i j x := by
  have hn : 2 ≤ finrank ℝ (simplexTangent (Fin q)) :=
    two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
  rw [Cluster.perimeter_eq_sum_interfaceArea contDiff_gaussianWeight hn]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact modelCluster_interfaceArea hq x (Finset.mem_Ioi.1 hj).ne

/-- For `3 ≤ q` and distinct labels, the model interface area is finite: it is an interface area
of the model cluster, which has finite perimeter. -/
theorem modelInterfaceArea_ne_top {q : ℕ} (hq : 3 ≤ q) (x : simplexTangent (Fin q))
    {i j : Fin q} (hij : i ≠ j) : modelInterfaceArea q i j x ≠ ∞ := by
  have hn : 2 ≤ finrank ℝ (simplexTangent (Fin q)) :=
    two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
  rw [← modelCluster_interfaceArea hq x hij]
  exact (modelCluster (Nat.le_of_succ_le hq) x).interfaceArea_ne_top contDiff_gaussianWeight hn hij

/-- **The model interface areas are positive.** For distinct labels, `A^m_ij(x) > 0` at every
apex `x`: the weight `e^{−W}` is positive and the closed face `x + Σ^m_ij` has positive
`H^{q−2}`-measure. -/
theorem modelInterfaceArea_pos {q : ℕ} (x : simplexTangent (Fin q)) {i j : Fin q} (hij : i ≠ j) :
    0 < modelInterfaceArea q i j x := by
  have hm : Measurable fun z : simplexTangent (Fin q) =>
      ENNReal.ofReal (Real.exp (-gaussianWeight (simplexTangent (Fin q)) z)) :=
    ((contDiff_gaussianWeight (E := simplexTangent (Fin q)) (n := 0)).continuous.neg.rexp
      ).measurable.ennreal_ofReal
  have hsupp : Function.support (fun z : simplexTangent (Fin q) =>
      ENNReal.ofReal (Real.exp (-gaussianWeight (simplexTangent (Fin q)) z))) = univ :=
    Function.support_eq_univ fun z => by simpa using Real.exp_pos _
  rw [modelInterfaceArea_def, setLIntegral_pos_iff hm, hsupp, univ_inter]
  exact euclideanHausdorffMeasure_vadd_modelInterface_pos x hij

end TauCeti
