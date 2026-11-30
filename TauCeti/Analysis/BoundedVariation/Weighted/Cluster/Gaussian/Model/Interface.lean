/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Basic
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Interface.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalLine.HausdorffDimension
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Faces of canonical Gaussian model cells

The closed face `TauCeti.modelInterface q i j` shared by model cells `i` and `j` consists of
points where coordinates `i` and `j` both achieve the maximum; it is the intersection of the two
cell closures, also after translation. At points where only these two coordinates tie, the two
cells agree locally with opposite open half-spaces, and the reduced-boundary interface of the
model cluster lies in the translated closed face.

The outward unit normal from cell `i` to cell `j` is `TauCeti.modelInterfaceNormal i j`, the
vector `(e_j - e_i) / √2`. For a third label `k`, the unit conormal of the face `ij` at its tie
with cell `k` is `TauCeti.modelInterfaceConormal i j k`, the vector `(2 e_k - e_i - e_j) / √6`.
It lies in the equality hyperplane of the face, and the three conormals around a triple tie sum
to zero. A triple tie lies in a codimension-two affine subspace, so it has zero
codimension-one Euclidean Hausdorff measure `μHE[q - 2]`. Consequently almost every point of a
closed face, for this measure, is a simple tie.

## Main statements

* `TauCeti.modelInterface_eq_closure_inter` and `TauCeti.vadd_modelInterface_eq_closure_inter` —
  the closed face is the intersection of the two cell closures;
* `TauCeti.translatedModelCell_eventuallyEq_halfSpace_of_simple_tie` — near a simple tie a
  translated cell is an open affine half-space;
* `TauCeti.modelCluster_interface_subset_modelInterface` — the reduced-boundary interface lies in
  the closed face;
* `TauCeti.norm_modelInterfaceNormal`, `TauCeti.inner_modelInterfaceNormal`,
  `TauCeti.norm_modelInterfaceConormal`, `TauCeti.inner_modelInterfaceConormal_modelInterfaceNormal`
  and `TauCeti.modelInterfaceConormal_add_cyclic` — the normal and conormal conventions;
* `TauCeti.euclideanHausdorffMeasure_model_tripleTie_eq_zero` — triple ties are
  `μHE[q - 2]`-null;
* `TauCeti.ae_modelInterface_simple_tie` — almost every point of a closed face is a simple tie.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), §2.1.
-/

public noncomputable section

open Set MeasureTheory Module
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace TauCeti

/-- The closed face where both indicated coordinates achieve the maximum. -/
def modelInterface (q : ℕ) (i j : Fin q) : Set (simplexTangent (Fin q)) :=
  {z | z.val i = z.val j ∧ ∀ k, z.val k ≤ z.val i}

@[simp]
theorem mem_modelInterface {q : ℕ} {i j : Fin q} {z : simplexTangent (Fin q)} :
    z ∈ modelInterface q i j ↔ z.val i = z.val j ∧ ∀ k, z.val k ≤ z.val i :=
  Iff.rfl

/-- Reversing the two labels leaves the closed face unchanged. -/
theorem modelInterface_comm {q : ℕ} (i j : Fin q) :
    modelInterface q i j = modelInterface q j i := by
  ext z
  simp only [mem_modelInterface]
  constructor <;> rintro ⟨h, hz⟩ <;> exact ⟨h.symm, h ▸ hz⟩

/-- The closed face is precisely the intersection of the two cell closures. -/
theorem modelInterface_eq_closure_inter {q : ℕ} (i j : Fin q) :
    modelInterface q i j = closure (modelCell q i) ∩ closure (modelCell q j) := by
  ext z
  rw [mem_modelInterface, mem_inter_iff, closure_modelCell, closure_modelCell]
  constructor
  · rintro ⟨h, hi⟩
    refine ⟨hi, ?_⟩
    simp only [mem_ofPred_eq]
    rw [← h]
    exact hi
  · rintro ⟨hi, hj⟩
    exact ⟨(hj i).antisymm (hi j), hi⟩

/-- Distinct cells share a point of the closed face where no third coordinate is maximal. -/
theorem exists_simple_tie_modelInterface {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    ∃ z ∈ modelInterface q i j, ∀ k, k ≠ i → k ≠ j → z.val k < z.val i := by
  let z := modelCellRay i + modelCellRay j
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ⟨i⟩)
  have hcoord (k : Fin q) :
      z.val k = ((if k = i then (q : ℝ) else 0) - 1) +
        ((if k = j then (q : ℝ) else 0) - 1) := by
    dsimp only [z]
    simp only [Submodule.coe_add, PiLp.add_apply, modelCellRay_apply]
  have hi : z.val i = (q : ℝ) - 2 := by rw [hcoord]; simp [hij]; ring
  have hj : z.val j = (q : ℝ) - 2 := by rw [hcoord]; simp [hij.symm]; ring
  have hk (k : Fin q) (hki : k ≠ i) (hkj : k ≠ j) : z.val k < z.val i := by
    rw [hcoord, hi]
    simp only [hki, hkj, ite_false]
    linarith
  refine ⟨z, mem_modelInterface.mpr ⟨hi.trans hj.symm, ?_⟩, hk⟩
  intro k
  by_cases hki : k = i
  · rw [hki]
  by_cases hkj : k = j
  · rw [hkj, hj, hi]
  exact (hk k hki hkj).le

/-- The translated closed face is the intersection of the closures of the two translated cells. -/
theorem vadd_modelInterface_eq_closure_inter {q : ℕ} (x : simplexTangent (Fin q)) (i j : Fin q) :
    x +ᵥ modelInterface q i j =
      closure (translatedModelCell x i) ∩ closure (translatedModelCell x j) := by
  rw [translatedModelCell_eq_vadd, translatedModelCell_eq_vadd, closure_vadd, closure_vadd,
    modelInterface_eq_closure_inter, vadd_set_inter]

/-- At a simple tie, one model cell is locally the strict side of the equality hyperplane. -/
theorem modelCell_eventuallyEq_halfSpace_of_simple_tie {q : ℕ} {i j : Fin q}
    {z : simplexTangent (Fin q)} (hij : j ≠ i)
    (hz : ∀ k, k ≠ i → k ≠ j → z.val k < z.val i) :
    modelCell q i =ᶠ[nhds z] {y | ⟪y, modelCellNormal i j⟫ < 0} := by
  let U (k : {k : Fin q // k ≠ i ∧ k ≠ j}) : Set (simplexTangent (Fin q)) :=
    {y | ⟪y, modelCellNormal i k.val⟫ < 0}
  have hU (k : {k : Fin q // k ≠ i ∧ k ≠ j}) : IsOpen (U k) :=
    isOpen_lt (by fun_prop) continuous_const
  have hzU : z ∈ ⋂ k, U k := by
    refine mem_iInter.2 fun k ↦ ?_
    dsimp only [U, mem_ofPred_eq]
    rw [inner_modelCellNormal, sub_neg]
    exact hz k.val k.property.1 k.property.2
  filter_upwards [(isOpen_iInter_of_finite hU).mem_nhds hzU] with y hy
  rw [mem_modelCell, inner_modelCellNormal, sub_neg]
  refine ⟨fun h ↦ h j hij, fun h k hki ↦ ?_⟩
  by_cases hkj : k = j
  · exact hkj ▸ h
  · have hk := mem_iInter.mp hy ⟨k, hki, hkj⟩
    dsimp only [U, mem_ofPred_eq] at hk
    rwa [inner_modelCellNormal, sub_neg] at hk

/-- A translated cell near one of its simple ties is an open affine half-space. -/
theorem translatedModelCell_eventuallyEq_halfSpace_of_simple_tie {q : ℕ} {i j : Fin q}
    {x z : simplexTangent (Fin q)} (hij : j ≠ i)
    (hz : ∀ k, k ≠ i → k ≠ j → (z - x).val k < (z - x).val i) :
    translatedModelCell x i =ᶠ[nhds z]
      {y | ⟪y, modelCellNormal i j⟫ < ⟪x, modelCellNormal i j⟫} := by
  have hT : Filter.Tendsto (fun y : simplexTangent (Fin q) ↦ y - x) (nhds z) (nhds (z - x)) :=
    (continuous_id.sub continuous_const).continuousAt
  filter_upwards [hT.eventually (modelCell_eventuallyEq_halfSpace_of_simple_tie hij hz)] with y hy
  rw [mem_translatedModelCell]
  exact hy.trans (by simp only [inner_sub_left, sub_neg])

/-- Every reduced interface point lies on the corresponding closed model face. -/
theorem modelCluster_interface_subset_modelInterface {q : ℕ} (hq : 2 ≤ q)
    (x : simplexTangent (Fin q)) (i j : Fin q) :
    (modelCluster hq x).interface i j ⊆ x +ᵥ modelInterface q i j := by
  rw [vadd_modelInterface_eq_closure_inter]
  intro z hz
  rw [Cluster.mem_interface, modelCluster_cell, modelCluster_cell] at hz
  exact ⟨frontier_subset_closure (reducedBoundary_subset_frontier hz.1),
    frontier_subset_closure (reducedBoundary_subset_frontier hz.2)⟩

/-- For distinct labels, the outward unit normal points from cell `i` to cell `j`.
The normal is zero when the labels agree. -/
def modelInterfaceNormal {q : ℕ} (i j : Fin q) : simplexTangent (Fin q) :=
  (Real.sqrt 2)⁻¹ • modelCellNormal i j

/-- The interface normal between a label and itself vanishes. -/
@[simp]
theorem modelInterfaceNormal_self {q : ℕ} (i : Fin q) : modelInterfaceNormal i i = 0 := by
  simp [modelInterfaceNormal]

/-- Pairing with the interface normal measures the gap between the two coordinates. -/
theorem inner_modelInterfaceNormal {q : ℕ} (z : simplexTangent (Fin q)) (i j : Fin q) :
    ⟪z, modelInterfaceNormal i j⟫ = (Real.sqrt 2)⁻¹ * (z.val j - z.val i) := by
  rw [modelInterfaceNormal, real_inner_smul_right z (modelCellNormal i j), inner_modelCellNormal]

/-- The normalized model interface normal has length one for distinct labels. -/
theorem norm_modelInterfaceNormal {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    ‖modelInterfaceNormal i j‖ = 1 := by
  rw [modelInterfaceNormal, ← norm_modelCellNormal hij]
  exact norm_smul_inv_norm (modelCellNormal_ne_zero (Ne.symm hij))

/-- The interface normal of distinct labels is nonzero. -/
theorem modelInterfaceNormal_ne_zero {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    modelInterfaceNormal i j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_modelInterfaceNormal hij]; exact one_ne_zero)

/-- For three distinct labels, the outward unit conormal of face `ij` at its tie with cell `k`
is the normalized vector `2 e_k - e_i - e_j` in the equality hyperplane of face `ij`. -/
def modelInterfaceConormal {q : ℕ} (i j k : Fin q) : simplexTangent (Fin q) :=
  (Real.sqrt 6)⁻¹ • (modelCellNormal i k + modelCellNormal j k)

/-- On the equality hyperplane, the conormal points toward increasing third coordinate
relative to the common maximal coordinate. -/
theorem inner_modelInterfaceConormal {q : ℕ} (z : simplexTangent (Fin q)) (i j k : Fin q) :
    ⟪z, modelInterfaceConormal i j k⟫ =
      (Real.sqrt 6)⁻¹ * ((z.val k - z.val i) + (z.val k - z.val j)) := by
  unfold modelInterfaceConormal
  rw [real_inner_smul_right z (modelCellNormal i k + modelCellNormal j k) _,
    inner_add_right, inner_modelCellNormal, inner_modelCellNormal]

/-- The closed face lies on the nonpositive side of each outward conormal. -/
theorem inner_modelInterfaceConormal_nonpos {q : ℕ} {z : simplexTangent (Fin q)}
    {i j : Fin q} (hz : z ∈ modelInterface q i j) (k : Fin q) :
    ⟪z, modelInterfaceConormal i j k⟫ ≤ 0 := by
  obtain ⟨heq, h⟩ := mem_modelInterface.mp hz
  rw [inner_modelInterfaceConormal, ← heq]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (add_nonpos (sub_nonpos.mpr (h k)) (sub_nonpos.mpr (h k)))

/-- The conormal lies in the direction of the interface hyperplane. -/
theorem inner_modelInterfaceConormal_modelInterfaceNormal {q : ℕ} {i j k : Fin q}
    (hik : i ≠ k) (hjk : j ≠ k) :
    ⟪modelInterfaceConormal i j k, modelInterfaceNormal i j⟫ = 0 := by
  by_cases hij : i = j
  · simp [hij]
  rw [inner_modelInterfaceNormal]
  simp [modelInterfaceConormal, hij, Ne.symm hij, hik, hjk]

/-- The conormal has length one for three distinct labels. -/
theorem norm_modelInterfaceConormal {q : ℕ} {i j k : Fin q} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : ‖modelInterfaceConormal i j k‖ = 1 := by
  let v := modelCellNormal i k + modelCellNormal j k
  have hv : ‖v‖ = Real.sqrt 6 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq]
    calc
      ⟪v, v⟫ = ⟪v, modelCellNormal i k⟫ + ⟪v, modelCellNormal j k⟫ :=
        inner_add_right ..
      _ = 6 := by
        rw [inner_modelCellNormal, inner_modelCellNormal]
        norm_num [v, Submodule.coe_add, PiLp.add_apply, modelCellNormal_apply,
          hij, hij.symm, hik, hik.symm, hjk, hjk.symm]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; positivity)
  rw [modelInterfaceConormal, ← hv]
  exact norm_smul_inv_norm hv0

/-- The conormal of three distinct labels is nonzero. -/
theorem modelInterfaceConormal_ne_zero {q : ℕ} {i j k : Fin q} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : modelInterfaceConormal i j k ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_modelInterfaceConormal hij hik hjk]; exact one_ne_zero)

/-- The three conormals along a common triple tie sum to zero. -/
theorem modelInterfaceConormal_add_cyclic {q : ℕ} (i j k : Fin q) :
    modelInterfaceConormal i j k + modelInterfaceConormal j k i +
      modelInterfaceConormal k i j = 0 := by
  apply Subtype.ext
  ext l
  simp only [modelInterfaceConormal, Submodule.coe_add, Submodule.coe_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, modelCellNormal_apply, Submodule.coe_zero,
    PiLp.zero_apply]
  ring

private theorem dimH_model_tripleTie_le {q : ℕ}
    (x : simplexTangent (Fin q)) {i j k : Fin q} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dimH {z : simplexTangent (Fin q) |
      (z - x).val i = (z - x).val j ∧ (z - x).val i = (z - x).val k} ≤ (↑(q - 3 : ℕ) : ℝ≥0∞) := by
  have hli : LinearIndependent ℝ ![modelCellNormal i j, modelCellNormal i k] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ⟨?_, ?_⟩
    · simpa [modelCellNormal_apply, hij.symm, hjk] using
        congrArg (fun z : simplexTangent (Fin q) ↦ z.val j) hst
    · simpa [modelCellNormal_apply, hik.symm, hjk.symm] using
        congrArg (fun z : simplexTangent (Fin q) ↦ z.val k) hst
  have hsub : {z : simplexTangent (Fin q) |
      (z - x).val i = (z - x).val j ∧ (z - x).val i = (z - x).val k} ⊆
      {z | ∀ l, ⟪z - x, ![modelCellNormal i j, modelCellNormal i k] l⟫ = 0} := by
    rintro z ⟨h₁, h₂⟩
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (inner_modelCellNormal _ i j).trans (sub_eq_zero.2 h₁.symm)
    · exact (inner_modelCellNormal _ i k).trans (sub_eq_zero.2 h₂.symm)
  exact (dimH_mono hsub).trans (by
    simpa only [finrank_simplexTangent, Fintype.card_fin, Nat.sub_sub] using
      dimH_setOf_forall_inner_sub_eq_zero_le hli x)

/-- The locus where three specified translated coordinates tie has zero codimension-one
Hausdorff measure. The inequalities defining the triple face are immaterial for nullity. -/
theorem euclideanHausdorffMeasure_model_tripleTie_eq_zero {q : ℕ}
    (x : simplexTangent (Fin q)) {i j k : Fin q} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    μHE[q - 2] {z : simplexTangent (Fin q) |
      (z - x).val i = (z - x).val j ∧ (z - x).val i = (z - x).val k} = 0 := by
  let S : Set (simplexTangent (Fin q)) := {z |
    (z - x).val i = (z - x).val j ∧ (z - x).val i = (z - x).val k}
  have hq : 3 ≤ q := by
    simpa [Finset.card_insert_of_notMem, hij, hik, hjk] using
      (Finset.card_le_univ ({i, j, k} : Finset (Fin q)))
  have hlt : q - 3 < q - 2 := by omega
  have hc : (↑(q - 3 : ℕ) : ℝ≥0∞) < ↑((q - 2 : ℕ) : ℝ≥0) := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_lt_coe]
    exact Nat.cast_lt.mpr hlt
  have hdim : dimH S ≤ (↑(q - 3 : ℕ) : ℝ≥0∞) := dimH_model_tripleTie_le x hij hik hjk
  apply Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr
  simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt (hdim.trans_lt hc)

/-- Almost every point of the closed face has no third maximal coordinate. -/
theorem ae_modelInterface_simple_tie {q : ℕ} (x : simplexTangent (Fin q))
    {i j : Fin q} (hij : i ≠ j) :
    ∀ᵐ z ∂(μHE[q - 2]).restrict (x +ᵥ modelInterface q i j),
      ∀ k, k ≠ i → k ≠ j → (z - x).val k < (z - x).val i := by
  classical
  let D := x +ᵥ modelInterface q i j
  have hD : MeasurableSet D := by
    dsimp only [D]
    rw [vadd_modelInterface_eq_closure_inter]
    exact isClosed_closure.measurableSet.inter isClosed_closure.measurableSet
  let T (k : {k : Fin q // k ≠ i ∧ k ≠ j}) : Set (simplexTangent (Fin q)) :=
    {z | (z - x).val i = (z - x).val j ∧ (z - x).val i = (z - x).val k.val}
  have hnull (k : {k : Fin q // k ≠ i ∧ k ≠ j}) : μHE[q - 2] (T k) = 0 := by
    exact euclideanHausdorffMeasure_model_tripleTie_eq_zero x hij
      (Ne.symm k.property.1) (Ne.symm k.property.2)
  have hT : μHE[q - 2] (⋃ k, T k) = 0 := measure_iUnion_null hnull
  filter_upwards [ae_restrict_mem hD,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hT)] with z hz hzn
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, mem_modelInterface] at hz
  intro k hki hkj
  exact lt_of_le_of_ne (hz.2 k) fun he ↦
    hzn (mem_iUnion.mpr ⟨⟨k, hki, hkj⟩, hz.1, he.symm⟩)

end TauCeti
