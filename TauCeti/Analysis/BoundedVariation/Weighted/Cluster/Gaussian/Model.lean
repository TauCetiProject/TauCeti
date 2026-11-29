/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Basic
public import TauCeti.Geometry.Euclidean.SimplexTangent
import TauCeti.Analysis.BoundedVariation.Weighted.Frontier
import TauCeti.Analysis.BoundedVariation.Weighted.HalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Canonical Gaussian model cells

The tangent space of the probability simplex carries the canonical Gaussian model cells.
A point belongs to the cell of its strictly largest coordinate. Translates of these cells
are pairwise disjoint and cover up to the null set of ties.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Module
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-- The canonical model cell indexed by its strictly largest coordinate. -/
def modelCell (q : ℕ) (i : Fin q) : Set (simplexTangent q) :=
  {z | ∀ j, j ≠ i → (z : EuclideanSpace ℝ (Fin q)) j < z.val i}

@[simp]
theorem mem_modelCell {q : ℕ} {i : Fin q} {z : simplexTangent q} :
    z ∈ modelCell q i ↔ ∀ j, j ≠ i → z.val j < z.val i :=
  (Iff.rfl)

/-- The model cell with apex `x`. -/
def translatedModelCell {q : ℕ} (x : simplexTangent q) (i : Fin q) : Set (simplexTangent q) :=
  {z | z - x ∈ modelCell q i}

@[simp]
theorem mem_translatedModelCell {q : ℕ} {x z : simplexTangent q} {i : Fin q} :
    z ∈ translatedModelCell x i ↔ z - x ∈ modelCell q i :=
  (Iff.rfl)

@[simp]
theorem translatedModelCell_zero {q : ℕ} (i : Fin q) :
    translatedModelCell 0 i = modelCell q i := by
  ext z
  simp only [mem_translatedModelCell, sub_zero]

/-- The difference of coordinate unit vectors pointing from cell `i` to cell `j`. -/
def modelCellNormal {q : ℕ} (i j : Fin q) : simplexTangent q :=
  ⟨EuclideanSpace.single j 1 - EuclideanSpace.single i 1, by
    simp [PiLp.sub_apply, Finset.sum_sub_distrib]⟩

theorem modelCellNormal_ne_zero {q : ℕ} {i j : Fin q} (hij : j ≠ i) :
    modelCellNormal i j ≠ 0 := by
  intro h
  have hval := congrArg (fun z : simplexTangent q ↦ z.val j) h
  simp [modelCellNormal, PiLp.sub_apply, hij] at hval

theorem inner_modelCellNormal {q : ℕ} (z : simplexTangent q) (i j : Fin q) :
    ⟪z, modelCellNormal i j⟫ = z.val j - z.val i := by
  simp [modelCellNormal, Submodule.coe_inner, inner_sub_right, EuclideanSpace.inner_single_right]

theorem translatedModelCell_eq_iInter {q : ℕ} (x : simplexTangent q) (i : Fin q) :
    translatedModelCell x i = ⋂ j : {j : Fin q // j ≠ i},
      {z | ⟪z, modelCellNormal i j.val⟫ < ⟪x, modelCellNormal i j.val⟫} := by
  ext z
  simp only [translatedModelCell, modelCell, mem_ofPred_eq, mem_iInter, Subtype.forall,
    inner_modelCellNormal, Submodule.coe_sub, PiLp.sub_apply]
  exact forall_congr' fun j ↦ forall_congr' fun _ ↦ by constructor <;> intro h <;> linarith

theorem isOpen_translatedModelCell {q : ℕ} (x : simplexTangent q) (i : Fin q) :
    IsOpen (translatedModelCell x i) := by
  rw [translatedModelCell_eq_iInter]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) continuous_const

theorem convex_translatedModelCell {q : ℕ} (x : simplexTangent q) (i : Fin q) :
    Convex ℝ (translatedModelCell x i) := by
  rw [translatedModelCell_eq_iInter]
  refine convex_iInter fun j ↦ ?_
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    real_inner_comm (modelCellNormal i j.val)]
    using convex_halfSpace_lt (innerSL ℝ (modelCellNormal i j.val)).toLinearMap.isLinear
      ⟪x, modelCellNormal i j.val⟫

private theorem pairwise_disjoint_translatedModelCell {q : ℕ} (x : simplexTangent q) :
    Pairwise fun i j : Fin q ↦ Disjoint (translatedModelCell x i) (translatedModelCell x j) := by
  intro i j hij
  exact disjoint_left.2 fun z hi hj ↦
    (not_lt_of_ge ((hi j hij.symm).le)) (hj i hij)

private theorem volume_compl_iUnion_translatedModelCell {q : ℕ} (hq : 0 < q)
    (x : simplexTangent q) : volume (⋃ i, translatedModelCell x i)ᶜ = 0 := by
  let H (i : Fin q) (j : {j : Fin q // j ≠ i}) : Set (simplexTangent q) :=
    {z | ⟪z, modelCellNormal i j.val⟫ = ⟪x, modelCellNormal i j.val⟫}
  refine measure_mono_null (t := ⋃ i, ⋃ j, H i j) ?_ <|
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      Measure.addHaar_setOf_inner_eq volume (modelCellNormal_ne_zero j.property) _
  intro z hz
  let : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let y := (z - x).val
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hfail : ¬ ∀ j : Fin q, j ≠ i → y j < y i := by
    intro hi'
    exact hz (mem_iUnion.2 ⟨i, hi'⟩)
  push Not at hfail
  obtain ⟨j, hji, hj⟩ := hfail
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨j, hji⟩, ?_⟩⟩
  have heq := (hi j (Finset.mem_univ _)).antisymm hj
  simp only [H, mem_ofPred_eq, inner_modelCellNormal]
  exact sub_eq_sub_iff_sub_eq_sub.mp heq

private theorem lintegral_gaussian_hyperplane_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : E} (hν : ν ≠ 0) (c : ℝ) :
    (∫⁻ z in {z : E | ⟪z, ν⟫ = c}, ENNReal.ofReal (Real.exp (-gaussianWeight E z))
      ∂μHE[finrank ℝ E - 1]) < ∞ := by
  let v := ‖ν‖⁻¹ • ν
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hν
  have hH : {z : E | ⟪z, ν⟫ = c} = {z : E | ⟪z, v⟫ = c / ‖ν‖} := by
    ext z
    simp only [mem_ofPred_eq, v, real_inner_smul_right, inv_mul_eq_div]
    exact (div_left_inj₀ (norm_ne_zero_iff.2 hν)).symm
  rw [hH, ← univ_inter {z : E | ⟪z, v⟫ = c / ‖ν‖}, ← Opens.coe_top]
  rw [← weightedPerimeter_setOf_inner_lt contDiff_gaussianWeight hv,
    ← gaussianPerimeter_def, gaussianPerimeter_setOf_inner_lt hv]
  exact ENNReal.ofReal_lt_top

private theorem frontier_iInter_inner_lt_subset {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite ι] (ν : ι → E) (c : ι → ℝ) :
    frontier (⋂ j, {z | ⟪z, ν j⟫ < c j}) ⊆ ⋃ j, {z | ⟪z, ν j⟫ = c j} := by
  let U := ⋂ j, {z | ⟪z, ν j⟫ < c j}
  have ho : IsOpen U := isOpen_iInter_of_finite fun j ↦ isOpen_lt (by fun_prop) continuous_const
  intro z hz
  rw [frontier, ho.interior_eq] at hz
  have hle (j : ι) : ⟪z, ν j⟫ ≤ c j := by
    have hC : IsClosed {z | ⟪z, ν j⟫ ≤ c j} := isClosed_le (by fun_prop) continuous_const
    have hU : U ⊆ {y | ⟪y, ν j⟫ ≤ c j} := fun y hy ↦
      Set.mem_ofPred_eq.mpr (mem_iInter.1 hy j : ⟪y, ν j⟫ < c j).le
    exact closure_minimal hU hC hz.1
  have hn : ¬ ∀ j, ⟪z, ν j⟫ < c j := fun h ↦ hz.2 (mem_iInter.2 h)
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  exact mem_iUnion.2 ⟨j, (hle j).antisymm hj⟩

/-- Every translated model cell has finite Gaussian perimeter. -/
theorem gaussianPerimeter_translatedModelCell_lt_top {q : ℕ} (hq : 2 ≤ q)
    (x : simplexTangent q) (i : Fin q) : gaussianPerimeter (translatedModelCell x i) < ∞ := by
  classical
  by_cases h2 : q = 2
  · subst q
    let j : Fin 2 := if i = 0 then 1 else 0
    have hji : j ≠ i := by fin_cases i <;> simp [j]
    have hj (k : Fin 2) (hk : k ≠ i) : k = j := by
      fin_cases i <;> fin_cases k <;> simp_all [j]
    have hs : translatedModelCell x i =
        {z | ⟪z, modelCellNormal i j⟫ < ⟪x, modelCellNormal i j⟫} := by
      rw [translatedModelCell_eq_iInter]
      ext z
      exact ⟨fun hz ↦ mem_iInter.1 hz ⟨j, hji⟩,
        fun hz ↦ mem_iInter.2 fun k ↦ by simpa [hj k.val k.property] using hz⟩
    rw [hs, gaussianPerimeter_setOf_inner_lt_of_ne_zero (modelCellNormal_ne_zero hji)]
    exact ENNReal.ofReal_lt_top
  have hn : 2 ≤ finrank ℝ (simplexTangent q) := by
    rw [finrank_simplexTangent (by omega)]
    omega
  rw [gaussianPerimeter_def, translatedModelCell_eq_iInter]
  refine (weightedPerimeter_le_setLIntegral_frontier_inter
    contDiff_gaussianWeight hn ⊤ _).trans_lt ?_
  simp only [Opens.coe_top, inter_univ]
  refine (lintegral_mono_set (frontier_iInter_inner_lt_subset _ _)).trans_lt ?_
  refine (lintegral_iUnion_le _ _).trans_lt ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun j _ ↦
    lintegral_gaussian_hyperplane_lt_top (modelCellNormal_ne_zero j.property) _

/-- The translated canonical Gaussian cluster on the tangent space of a simplex. -/
def modelCluster {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent q) :
    Cluster (gaussianWeight (simplexTangent q)) q where
  cell := translatedModelCell x
  nullMeasurableSet_cell i := (isOpen_translatedModelCell x i).measurableSet.nullMeasurableSet
  pairwise_disjoint := pairwise_disjoint_translatedModelCell x
  volume_compl_iUnion := volume_compl_iUnion_translatedModelCell (by omega) x
  weightedPerimeter_lt_top i := by
    rw [← gaussianPerimeter_def]
    exact gaussianPerimeter_translatedModelCell_lt_top hq x i

@[simp]
theorem modelCluster_cell {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent q) (i : Fin q) :
    (modelCluster hq x).cell i = translatedModelCell x i :=
  (rfl)

end TauCeti
