/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Basic
public import TauCeti.Geometry.Euclidean.SimplexTangent
import TauCeti.Analysis.BoundedVariation.Weighted.Frontier
import TauCeti.Analysis.Convex.Halfspace
import TauCeti.Analysis.BoundedVariation.Weighted.HalfSpace
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Topology.Order.OrderClosed
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Canonical Gaussian model clusters

On the tangent space `simplexTangent (Fin q)` of the probability simplex, the canonical model cell
`TauCeti.modelCell q i` is the set of points whose strictly largest coordinate is the `i`-th one.
Its translate `x + Ω^i` with apex `x` (`TauCeti.translatedModelCell`, equal to the pointwise
translate `x +ᵥ modelCell q i` by `TauCeti.translatedModelCell_eq_vadd`) is an open convex
polyhedral cone, cut out by the half-spaces with normals `e_j - e_i`
(`TauCeti.modelCellNormal`). Near a point `z` where coordinates `i` and `j` are the only
maximal coordinates of `z - x`, the translate `x + Ω^i` agrees with the open half-space
`{y | ⟪y, e_j - e_i⟫ < ⟪x, e_j - e_i⟫}`
(`TauCeti.translatedModelCell_eventuallyEq_halfSpace_of_simpleTie`). For a fixed apex the
translates are pairwise disjoint and cover the space up to the null set of ties. For `2 ≤ q` each
translate has finite Gaussian perimeter
(`TauCeti.gaussianPerimeter_translatedModelCell_lt_top`). Together they form the Gaussian
cluster `TauCeti.modelCluster`; the cells themselves are plain cones, and the Gaussian enters
only through the weight of the cluster.

This is the canonical model to which simplicial clusters in a Euclidean space reduce.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*, Ann. of Math.
  (2022). The canonical model cells on the tangent space of the simplex and their translates
  follow this paper.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Module
open scoped Pointwise
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-- The canonical model cell indexed by its strictly largest coordinate. -/
def modelCell (q : ℕ) (i : Fin q) : Set (simplexTangent (Fin q)) :=
  {z | ∀ j, j ≠ i → (z : EuclideanSpace ℝ (Fin q)) j < z.val i}

@[simp]
theorem mem_modelCell {q : ℕ} {i : Fin q} {z : simplexTangent (Fin q)} :
    z ∈ modelCell q i ↔ ∀ j, j ≠ i → z.val j < z.val i :=
  (Iff.rfl)

/-- The tangent vector pointing toward the interior of the indicated model cell. -/
def modelCellRay {q : ℕ} (i : Fin q) : simplexTangent (Fin q) :=
  ⟨EuclideanSpace.single i (q : ℝ) - WithLp.toLp 2 (fun _ : Fin q ↦ (1 : ℝ)), by
    simp [PiLp.sub_apply, Finset.sum_sub_distrib]⟩

/-- The chosen coordinate of the cell ray is `q - 1`, and every other is `-1`. -/
theorem modelCellRay_apply {q : ℕ} (i k : Fin q) :
    (modelCellRay i).val k = (if k = i then (q : ℝ) else 0) - 1 := by
  simp [modelCellRay, PiLp.sub_apply, eq_comm]

/-- The cell ray lies in its own model cell. -/
theorem modelCellRay_mem_modelCell {q : ℕ} (i : Fin q) : modelCellRay i ∈ modelCell q i := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ⟨i⟩)
  refine mem_modelCell.mpr fun j hji ↦ ?_
  simp only [modelCellRay_apply, hji, ite_false, ite_true]
  linarith

/-- The inner product with the cell ray `q e_i - (1, …, 1)` is `q` times the `i`-th coordinate on
the tangent space of the simplex. -/
theorem inner_modelCellRay {q : ℕ} (z : simplexTangent (Fin q)) (i : Fin q) :
    ⟪z, modelCellRay i⟫ = q * z.val i := by
  have hsum := mem_simplexTangent.1 z.property
  rw [Submodule.coe_inner, PiLp.inner_apply]
  simp only [modelCellRay_apply, RCLike.inner_apply, conj_trivial, sub_mul, ite_mul, zero_mul,
    one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linear_combination -hsum

/-- The cell ray `q e_i - (1, …, 1)` has squared norm `q (q - 1)`. -/
theorem norm_modelCellRay_sq {q : ℕ} (i : Fin q) :
    ‖modelCellRay i‖ ^ 2 = q * (q - 1) := by
  rw [← real_inner_self_eq_norm_sq, inner_modelCellRay, modelCellRay_apply]
  simp

/-- The cell ray `q e_i - (1, …, 1)` rescaled by `√(q/(q−1))/q`; for `2 ≤ q` it is a unit vector
(`TauCeti.norm_modelCellUnitRay`). -/
def modelCellUnitRay {q : ℕ} (i : Fin q) : simplexTangent (Fin q) :=
  (Real.sqrt (q / (q - 1)) / q) • modelCellRay i

/-- The inner product with the unit cell ray is `√(q/(q−1))` times the `i`-th coordinate on the
tangent space of the simplex. -/
theorem inner_modelCellUnitRay {q : ℕ} (z : simplexTangent (Fin q)) (i : Fin q) :
    ⟪z, modelCellUnitRay i⟫ = Real.sqrt (q / (q - 1)) * z.val i := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  refine (real_inner_smul_right z _ _).trans ?_
  rw [inner_modelCellRay]
  field_simp

/-- For `2 ≤ q`, the unit cell ray has norm `1`. -/
theorem norm_modelCellUnitRay {q : ℕ} (hq : 2 ≤ q) (i : Fin q) : ‖modelCellUnitRay i‖ = 1 := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (q : ℝ) - 1 ≠ 0 := by linarith
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [modelCellUnitRay, norm_smul, mul_pow, norm_modelCellRay_sq]
  simp [div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q - 1)]
  field_simp

/-- The model cell with apex `x`. -/
def translatedModelCell {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    Set (simplexTangent (Fin q)) :=
  {z | z - x ∈ modelCell q i}

@[simp]
theorem mem_translatedModelCell {q : ℕ} {x z : simplexTangent (Fin q)} {i : Fin q} :
    z ∈ translatedModelCell x i ↔ z - x ∈ modelCell q i :=
  (Iff.rfl)

/-- The model cell with apex `x` is the pointwise translate of the model cell by `x`. -/
theorem translatedModelCell_eq_vadd {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    translatedModelCell x i = x +ᵥ modelCell q i := by
  ext z
  rw [mem_vadd_set_iff_neg_vadd_mem, mem_translatedModelCell, vadd_eq_add, neg_add_eq_sub]

/-- The model cells are cones: `c • Ω^m_i = Ω^m_i` for `c > 0`. -/
theorem smul_modelCell {q : ℕ} {c : ℝ} (hc : 0 < c) (i : Fin q) :
    c • modelCell q i = modelCell q i := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_modelCell, mem_modelCell]
  simp [mul_lt_mul_iff_right₀ (inv_pos.2 hc)]

@[simp]
theorem translatedModelCell_zero {q : ℕ} (i : Fin q) :
    translatedModelCell 0 i = modelCell q i := by
  ext z
  simp only [mem_translatedModelCell, sub_zero]

/-- **Monotonicity of the model cells in the apex.** If the `i`-th coordinate of `y - x` is
maximal, then the model cell `y + Ω^m_i` lies in `x + Ω^m_i`. -/
theorem translatedModelCell_subset_of_forall_le {q : ℕ} {x y : simplexTangent (Fin q)} {i : Fin q}
    (hi : ∀ j, (y - x).val j ≤ (y - x).val i) :
    translatedModelCell y i ⊆ translatedModelCell x i := by
  intro z hz
  rw [mem_translatedModelCell, mem_modelCell] at hz ⊢
  intro j hj
  have h := hz j hj
  have hij := hi j
  simp only [Submodule.coe_sub, PiLp.sub_apply] at h hij ⊢
  linarith

/-- The difference of coordinate unit vectors pointing from cell `i` to cell `j`. -/
def modelCellNormal {q : ℕ} (i j : Fin q) : simplexTangent (Fin q) :=
  ⟨EuclideanSpace.single j 1 - EuclideanSpace.single i 1, by
    simp [PiLp.sub_apply, Finset.sum_sub_distrib]⟩

@[simp]
theorem coe_modelCellNormal {q : ℕ} (i j : Fin q) :
    (modelCellNormal i j : EuclideanSpace ℝ (Fin q)) =
      EuclideanSpace.single j 1 - EuclideanSpace.single i 1 :=
  (rfl)

/-- Coordinate evaluation of the difference between the two unit vectors. -/
theorem modelCellNormal_apply {q : ℕ} (i j k : Fin q) :
    (modelCellNormal i j).val k = (if k = j then (1 : ℝ) else 0) -
      (if k = i then (1 : ℝ) else 0) := by
  simp [PiLp.sub_apply, eq_comm]

theorem modelCellNormal_ne_zero {q : ℕ} {i j : Fin q} (hij : j ≠ i) :
    modelCellNormal i j ≠ 0 := by
  intro h
  have hval := congrArg (fun z : simplexTangent (Fin q) ↦ z.val j) h
  simp [modelCellNormal, PiLp.sub_apply, hij] at hval

theorem inner_modelCellNormal {q : ℕ} (z : simplexTangent (Fin q)) (i j : Fin q) :
    ⟪z, modelCellNormal i j⟫ = z.val j - z.val i := by
  simp [modelCellNormal, Submodule.coe_inner, inner_sub_right]

/-- The hyperplane orthogonal to the normal `e_j - e_i` is where coordinates `i` and `j` agree. -/
theorem mem_orthogonal_modelCellNormal_iff {q : ℕ} {z : simplexTangent (Fin q)} {i j : Fin q} :
    z ∈ (ℝ ∙ modelCellNormal i j)ᗮ ↔ z.val i = z.val j := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, inner_modelCellNormal,
    sub_eq_zero, eq_comm]

/-- The difference of two cell rays is `q` times a normal: `r_j − r_i = q (e_j − e_i)`. -/
theorem modelCellRay_sub {q : ℕ} (i j : Fin q) :
    modelCellRay j - modelCellRay i = (q : ℝ) • modelCellNormal i j := by
  refine Subtype.ext (PiLp.ext fun k ↦ ?_)
  simp only [Submodule.coe_sub, Submodule.coe_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    modelCellRay_apply, modelCellNormal_apply]
  split_ifs <;> ring

/-- The normal between a label and itself vanishes. -/
@[simp]
theorem modelCellNormal_self {q : ℕ} (i : Fin q) : modelCellNormal i i = 0 :=
  Submodule.coe_eq_zero.mp (by rw [coe_modelCellNormal, sub_self])

/-- Swapping the two labels negates the normal. -/
@[simp]
theorem neg_modelCellNormal {q : ℕ} (i j : Fin q) : -modelCellNormal i j = modelCellNormal j i :=
  Subtype.ext (by simp only [Submodule.coe_neg, coe_modelCellNormal, neg_sub])

/-- The difference of two distinct coordinate unit vectors has length `√2`. -/
theorem norm_modelCellNormal {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    ‖modelCellNormal i j‖ = Real.sqrt 2 :=
  EuclideanSpace.norm_single_one_sub_single_one hij

/-- For three distinct labels, the normals from cell `i` toward cells `j` and `k` are linearly
independent. -/
theorem linearIndependent_modelCellNormal_pair {q : ℕ} {i j k : Fin q} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndependent ℝ ![modelCellNormal i j, modelCellNormal i k] := by
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  have hcoord (l : Fin q) :
      s * (modelCellNormal i j).val l + t * (modelCellNormal i k).val l = 0 := by
    simpa only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] using
      congrArg (fun z : simplexTangent (Fin q) ↦ z.val l) hst
  have hj := hcoord j
  have hk := hcoord k
  simp only [modelCellNormal_apply, hij.symm, hjk, hik.symm, hjk.symm, ↓reduceIte, sub_zero,
    sub_self, mul_one, mul_zero, add_zero, zero_add] at hj hk
  exact ⟨hj, hk⟩

/-- The closure of a model cell is the region where its own coordinate attains the maximum. -/
theorem closure_modelCell {q : ℕ} (i : Fin q) :
    closure (modelCell q i) = {z | ∀ j, z.val j ≤ z.val i} := by
  let g (j : {j : Fin q // j ≠ i}) : simplexTangent (Fin q) →ᴬ[ℝ] ℝ :=
    (innerSL ℝ (modelCellNormal i j.val)).toContinuousAffineMap
  have hg (j : {j : Fin q // j ≠ i}) (z : simplexTangent (Fin q)) :
      g j z = z.val j - z.val i := by
    simp only [g, ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply,
      real_inner_comm, inner_modelCellNormal]
  have hcell : modelCell q i = univ ∩ {z | ∀ j, g j z < 0} := by
    ext z
    simp only [mem_modelCell, univ_inter, mem_ofPred_eq, hg, sub_neg, Subtype.forall]
  have hne : (univ ∩ {z | ∀ j, g j z < 0}).Nonempty :=
    hcell ▸ ⟨modelCellRay i, modelCellRay_mem_modelCell i⟩
  rw [hcell, convex_univ.closure_inter_setOf_forall_neg isClosed_univ g hne]
  ext z
  simp only [univ_inter, mem_ofPred_eq, hg, sub_nonpos, Subtype.forall]
  exact ⟨fun h j ↦ if hji : j = i then hji ▸ le_rfl else h j hji, fun h j _ ↦ h j⟩

/-- The closure of the model cell with apex `x` is the region where its own translated coordinate
attains the maximum. -/
theorem closure_translatedModelCell {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    closure (translatedModelCell x i) = {z | ∀ j, (z - x).val j ≤ (z - x).val i} := by
  ext z
  simp only [translatedModelCell_eq_vadd, closure_vadd, closure_modelCell,
    mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, mem_ofPred_eq]

/-- A translated model cell is the finite intersection of the open affine half-spaces
`{z | ⟪z, e_j - e_i⟫ < ⟪x, e_j - e_i⟫}`, one for each index `j ≠ i`. -/
theorem translatedModelCell_eq_iInter {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    translatedModelCell x i = ⋂ j : {j : Fin q // j ≠ i},
      {z | ⟪z, modelCellNormal i j.val⟫ < ⟪x, modelCellNormal i j.val⟫} := by
  have h0 : modelCell q i =
      ⋂ j : {j : Fin q // j ≠ i}, {z | ⟪z, modelCellNormal i j.val⟫ < 0} := by
    ext z
    simp only [mem_modelCell, mem_iInter, mem_ofPred_eq, Subtype.forall, inner_modelCellNormal,
      sub_neg]
  rw [translatedModelCell_eq_vadd, h0, vadd_set_iInter]
  simp_rw [vadd_setOf_inner_lt, zero_add]

/-- For `2 ≤ q`, every point of the model cell `x + Ω^m_i` has `i`-th coordinate larger than
that of the apex. -/
theorem translatedModelCell_subset_setOf_val_lt {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent (Fin q))
    (i : Fin q) : translatedModelCell x i ⊆ {z | x.val i < z.val i} := by
  intro z hz
  have h := mem_modelCell.1 (mem_translatedModelCell.1 hz)
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq
  obtain ⟨j, hj⟩ := exists_ne i
  -- The coordinates of `z - x` sum to zero and the `i`-th is the strictly largest.
  have hsum := mem_simplexTangent.1 (z - x).property
  have hlt : ∑ k, (z - x).val k < ∑ _k : Fin q, (z - x).val i :=
    Finset.sum_lt_sum (fun k _ => by
      rcases eq_or_ne k i with rfl | hk
      · exact le_rfl
      · exact (h k hk).le) ⟨j, Finset.mem_univ j, h j hj⟩
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hpos : 0 < (z - x).val i := pos_of_mul_pos_right hlt (Nat.cast_nonneg q)
  simp only [mem_ofPred_eq]
  simp only [Submodule.coe_sub, PiLp.sub_apply] at hpos
  linarith

/-- Near a point where coordinates `i` and `j` are the only maximal coordinates, model cell `i`
agrees with the open half-space on its side of the equality hyperplane of `i` and `j`. -/
theorem modelCell_eventuallyEq_halfSpace_of_simpleTie {q : ℕ} {i j : Fin q}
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

/-- Near a point where coordinates `i` and `j` of `z - x` are the only maximal coordinates, the
translated cell `i` agrees with an open affine half-space. -/
theorem translatedModelCell_eventuallyEq_halfSpace_of_simpleTie {q : ℕ} {i j : Fin q}
    {x z : simplexTangent (Fin q)} (hij : j ≠ i)
    (hz : ∀ k, k ≠ i → k ≠ j → (z - x).val k < (z - x).val i) :
    translatedModelCell x i =ᶠ[nhds z]
      {y | ⟪y, modelCellNormal i j⟫ < ⟪x, modelCellNormal i j⟫} := by
  have hT : Filter.Tendsto (fun y : simplexTangent (Fin q) ↦ y - x) (nhds z) (nhds (z - x)) :=
    (continuous_id.sub continuous_const).continuousAt
  filter_upwards [hT.eventually (modelCell_eventuallyEq_halfSpace_of_simpleTie hij hz)] with y hy
  rw [mem_translatedModelCell]
  exact hy.trans (by simp only [inner_sub_left, sub_neg])

/-- Translated model cells are open. -/
theorem isOpen_translatedModelCell {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    IsOpen (translatedModelCell x i) := by
  rw [translatedModelCell_eq_iInter]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) continuous_const

/-- Translated model cells are convex. -/
theorem convex_translatedModelCell {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    Convex ℝ (translatedModelCell x i) := by
  rw [translatedModelCell_eq_iInter]
  refine convex_iInter fun j ↦ ?_
  exact convex_halfSpace_lt (f := fun z ↦ ⟪z, modelCellNormal i j.val⟫)
    ⟨fun _ _ ↦ inner_add_left .., fun _ _ ↦ real_inner_smul_left ..⟩ _

/-- The model cell with apex `x` contains `x` plus the cell ray: it is nonempty. -/
theorem nonempty_translatedModelCell {q : ℕ} (x : simplexTangent (Fin q)) (i : Fin q) :
    (translatedModelCell x i).Nonempty :=
  ⟨x + modelCellRay i, by simpa only [mem_translatedModelCell, add_sub_cancel_left] using
    modelCellRay_mem_modelCell i⟩

private theorem pairwise_disjoint_translatedModelCell {q : ℕ} (x : simplexTangent (Fin q)) :
    Pairwise fun i j : Fin q ↦ Disjoint (translatedModelCell x i) (translatedModelCell x j) := by
  intro i j hij
  refine disjoint_left.2 fun z hi hj ↦ ?_
  rw [mem_translatedModelCell, mem_modelCell] at hi hj
  exact (not_lt_of_ge (hi j hij.symm).le) (hj i hij)

private theorem volume_compl_iUnion_translatedModelCell {q : ℕ} (hq : 0 < q)
    (x : simplexTangent (Fin q)) : volume (⋃ i, translatedModelCell x i)ᶜ = 0 := by
  let H (i : Fin q) (j : {j : Fin q // j ≠ i}) : Set (simplexTangent (Fin q)) :=
    {z | ⟪z, modelCellNormal i j.val⟫ = ⟪x, modelCellNormal i j.val⟫}
  refine measure_mono_null (t := ⋃ i, ⋃ j, H i j) ?_ <|
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      Measure.addHaar_setOf_inner_eq volume (modelCellNormal_ne_zero j.property) _
  intro z hz
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (z - x).val Finset.univ_nonempty
  have hfail : ¬ ∀ j : Fin q, j ≠ i → (z - x).val j < (z - x).val i := by
    intro hi'
    exact hz (mem_iUnion.2 ⟨i, mem_translatedModelCell.2 (mem_modelCell.2 hi')⟩)
  push Not at hfail
  obtain ⟨j, hji, hj⟩ := hfail
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨j, hji⟩, ?_⟩⟩
  have heq := (hi j (Finset.mem_univ _)).antisymm hj
  simp only [Submodule.coe_sub, PiLp.sub_apply] at heq
  simp only [H, mem_ofPred_eq, inner_modelCellNormal]
  exact sub_eq_sub_iff_sub_eq_sub.mp heq

/-- Every translated model cell has finite Gaussian perimeter. -/
theorem gaussianPerimeter_translatedModelCell_lt_top {q : ℕ} (hq : 2 ≤ q)
    (x : simplexTangent (Fin q)) (i : Fin q) : gaussianPerimeter (translatedModelCell x i) < ∞ := by
  classical
  -- The frontier bound `weightedPerimeter_le_setLIntegral_frontier_inter` needs ambient dimension
  -- at least `2`; for `q = 2` the tangent space is a line and the cell is a single half-space.
  by_cases h2 : q = 2
  · subst q
    let j : Fin 2 := i.succAbove 0
    have hs : translatedModelCell x i =
        {z | ⟪z, modelCellNormal i j⟫ < ⟪x, modelCellNormal i j⟫} := by
      rw [translatedModelCell_eq_iInter, ← (finSuccAboveEquiv i).surjective.iInter_comp]
      ext z
      simp [finSuccAboveEquiv_apply, Fin.forall_fin_one, j]
    rw [hs, gaussianPerimeter_setOf_inner_lt_of_ne_zero
      (modelCellNormal_ne_zero (i.succAbove_ne 0))]
    exact ENNReal.ofReal_lt_top
  have hn : 2 ≤ finrank ℝ (simplexTangent (Fin q)) :=
    two_le_finrank_simplexTangent (by rw [Fintype.card_fin]; omega)
  rw [gaussianPerimeter_def, translatedModelCell_eq_iInter]
  refine (weightedPerimeter_le_setLIntegral_frontier_inter
    contDiff_gaussianWeight hn ⊤ _).trans_lt ?_
  simp only [Opens.coe_top, inter_univ]
  refine (lintegral_mono_set (frontier_iInter_lt_subset_iUnion_eq (fun _ ↦ by fun_prop)
    fun _ ↦ continuous_const)).trans_lt ?_
  refine (lintegral_iUnion_le _ _).trans_lt ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun j _ ↦
    setLIntegral_exp_neg_gaussianWeight_setOf_inner_eq_lt_top (modelCellNormal_ne_zero j.property) _

/-- The translated canonical Gaussian cluster on the tangent space of a simplex. -/
def modelCluster {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent (Fin q)) :
    Cluster (gaussianWeight (simplexTangent (Fin q))) q where
  cell := translatedModelCell x
  nullMeasurableSet_cell i := (isOpen_translatedModelCell x i).measurableSet.nullMeasurableSet
  pairwise_disjoint := pairwise_disjoint_translatedModelCell x
  volume_compl_iUnion := volume_compl_iUnion_translatedModelCell (by omega) x
  weightedPerimeter_lt_top i := by
    rw [← gaussianPerimeter_def]
    exact gaussianPerimeter_translatedModelCell_lt_top hq x i

@[simp]
theorem modelCluster_cell {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent (Fin q)) (i : Fin q) :
    (modelCluster hq x).cell i = translatedModelCell x i :=
  (rfl)

end TauCeti
