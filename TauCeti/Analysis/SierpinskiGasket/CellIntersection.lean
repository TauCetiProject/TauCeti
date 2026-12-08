/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import TauCeti.Analysis.SierpinskiGasket.Graph

/-!
# Intersections of Sierpiński cells

The first-level solid cells meet at the three side midpoints. At any fixed level, two
different solid cells can meet only at a shared corner. In particular the three copies
of the previous level's edges in the successor graph are disjoint.
-/

public section

open Set
open scoped BigOperators

noncomputable section

namespace TauCeti.SierpinskiGasket

/-- The barycentric coordinates of a point with respect to the three gasket corners. -/
def barycentric (x : Plane) : Fin 3 → ℝ :=
  ![1 - x 0 - x 1 / Real.sqrt 3, x 0 - x 1 / Real.sqrt 3, 2 * x 1 / Real.sqrt 3]

/-- The three barycentric coordinates sum to one. -/
theorem sum_barycentric (x : Plane) : ∑ i, barycentric x i = 1 := by
  simp [Fin.sum_univ_three, barycentric]
  ring

/-- Weighting the three corners by the barycentric coordinates reconstructs the point. -/
theorem sum_barycentric_smul_corner (x : Plane) : ∑ i, barycentric x i • corner i = x := by
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  rw [Fin.sum_univ_three]
  apply PiLp.ext
  intro i
  fin_cases i
  · norm_num [barycentric, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply]
    ring
  · norm_num [barycentric, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply]
    field_simp

/-- The barycentric coordinates determine the point. -/
theorem barycentric_injective : Function.Injective barycentric := by
  intro x y h
  simpa only [sum_barycentric_smul_corner] using congrArg (fun b ↦ ∑ i, b i • corner i) h

/-- A corner has coordinate one at its own index and zero at the others. -/
@[simp]
theorem barycentric_corner (i j : Fin 3) : barycentric (corner i) j = if j = i then 1 else 0 := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;> norm_num [barycentric, PiLp.toLp_apply, h] <;> field_simp <;> ring

/-- Barycentric coordinates preserve affine combinations of two points. -/
private theorem barycentric_smul_add (x y : Plane) (a b : ℝ) (hab : a + b = 1) (j : Fin 3) :
    barycentric (a • x + b • y) j = a * barycentric x j + b * barycentric y j := by
  fin_cases j
  · simp only [barycentric, Fin.zero_eta, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination -hab
  · simp only [barycentric, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [barycentric, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- A corner contraction averages each barycentric coordinate with that of the corner. -/
theorem barycentric_cellMap (i j : Fin 3) (x : Plane) :
    barycentric (cellMap i x) j = (barycentric x j + if j = i then 1 else 0) / 2 := by
  have h : (⅟(2 : ℝ)) = 1 / 2 := by norm_num [invOf_eq_inv]
  rw [cellMap_apply, midpoint_eq_smul_add, h, smul_add,
    barycentric_smul_add _ _ _ _ (by norm_num), barycentric_corner]
  ring

/-- The closed solid triangle spanned by the three gasket corners. -/
def solidTriangle : Set Plane := convexHull ℝ (range corner)

/-- The solid triangle is the convex hull of the three corners. -/
theorem solidTriangle_eq_convexHull : solidTriangle = convexHull ℝ (range corner) :=
  (rfl)

/-- Each original corner belongs to the solid triangle. -/
theorem corner_mem_solidTriangle (i : Fin 3) : corner i ∈ solidTriangle := by
  rw [solidTriangle_eq_convexHull]
  exact subset_convexHull ℝ _ (mem_range_self i)

/-- Each corner contraction maps the solid triangle into itself. -/
theorem mapsTo_cellMap_solidTriangle (i : Fin 3) :
    MapsTo (cellMap i) solidTriangle solidTriangle := by
  intro x hx
  rw [cellMap_apply]
  rw [solidTriangle_eq_convexHull] at hx ⊢
  exact (convex_convexHull ℝ _).midpoint_mem
    (subset_convexHull ℝ _ (mem_range_self i)) hx

/-- The solid triangle consists exactly of the points with nonnegative barycentric coordinates. -/
theorem mem_solidTriangle_iff {x : Plane} : x ∈ solidTriangle ↔ ∀ j, 0 ≤ barycentric x j := by
  rw [solidTriangle_eq_convexHull]
  constructor
  · intro hx j
    have hc : Convex ℝ {y : Plane | 0 ≤ barycentric y j} := by
      rw [convex_iff_add_mem]
      intro y hy z hz a b ha hb hab
      simp only [mem_ofPred_eq] at hy hz ⊢
      rw [barycentric_smul_add _ _ _ _ hab]
      positivity
    have hs : range corner ⊆ {y : Plane | 0 ≤ barycentric y j} := by
      rintro _ ⟨i, rfl⟩
      simp only [mem_ofPred_eq, barycentric_corner]
      split <;> norm_num
    exact convexHull_min hs hc hx
  · intro hx
    have h := affineCombination_mem_convexHull (s := Finset.univ) (R := ℝ)
      (v := corner) (w := barycentric x) (fun i _ ↦ hx i) (sum_barycentric x)
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentric x),
      sum_barycentric_smul_corner] at h

private theorem eq_corner_of_one_le_barycentric {x : Plane} (hx : x ∈ solidTriangle)
    (i : Fin 3) (hi : 1 ≤ barycentric x i) : x = corner i := by
  classical
  have hs := Finset.sum_erase_add Finset.univ (barycentric x) (Finset.mem_univ i)
  rw [sum_barycentric] at hs
  have hn : 0 ≤ ∑ j ∈ Finset.univ.erase i, barycentric x j :=
    Finset.sum_nonneg fun j _ ↦ mem_solidTriangle_iff.mp hx j
  have hz : ∑ j ∈ Finset.univ.erase i, barycentric x j = 0 := by linarith
  apply barycentric_injective
  funext j
  rw [barycentric_corner]
  split
  · subst j
    linarith
  · exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mem_solidTriangle_iff.mp hx k)).mp hz j (by simpa)

/-- Two distinct first-level solid cells meet exactly in the midpoint of their common side. -/
theorem cellMap_image_solidTriangle_inter {i j : Fin 3} (hij : i ≠ j) :
    cellMap i '' solidTriangle ∩ cellMap j '' solidTriangle = {cellMap i (corner j)} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have h := congrArg (fun z ↦ barycentric z j) hxy
    rw [barycentric_cellMap, barycentric_cellMap] at h
    simp [hij.symm] at h
    have hle : 1 ≤ barycentric x j := by
      linarith [mem_solidTriangle_iff.mp hy j]
    exact mem_singleton_iff.mpr (congrArg (cellMap i) (eq_corner_of_one_le_barycentric hx j hle))
  · rintro _ rfl
    exact ⟨mem_image_of_mem _ (corner_mem_solidTriangle j),
      ⟨corner i, corner_mem_solidTriangle i, cellMap_corner_comm j i⟩⟩

/-- The word of a cell maps the solid triangle into itself. -/
theorem mapsTo_wordMap_solidTriangle {m : ℕ} (w : Fin m → Fin 3) :
    MapsTo (wordMap w) solidTriangle solidTriangle := by
  induction m with
  | zero => simpa only [wordMap_zero] using mapsTo_id solidTriangle
  | succ m ih =>
    rw [← Fin.cons_self_tail w, wordMap_cons]
    exact (mapsTo_cellMap_solidTriangle _).comp (ih _)

private theorem cellMap_eq_corner {i j : Fin 3} {x : Plane} (hx : x ∈ solidTriangle)
    (h : cellMap i x = corner j) : i = j ∧ x = corner j := by
  have hij : i = j := by
    by_contra hne
    have hcoord := congrArg (fun z ↦ barycentric z i) h
    rw [barycentric_cellMap, barycentric_corner] at hcoord
    simp [hne] at hcoord
    linarith [mem_solidTriangle_iff.mp hx i]
  subst j
  exact ⟨rfl, cellMap_injective i (h.trans (isFixedPt_cellMap i).symm)⟩

/-- The midpoint between distinct original corners is distinct from every original corner. -/
theorem cellMap_corner_ne_corner {i j : Fin 3} (hij : i ≠ j) (k : Fin 3) :
    cellMap i (corner j) ≠ corner k := by
  intro h
  obtain ⟨hi, hj⟩ := cellMap_eq_corner (corner_mem_solidTriangle j) h
  exact hij (hi.trans (corner_injective hj).symm)

/-- A solid cell contains an original corner precisely when every letter selects that corner. -/
theorem corner_mem_wordMap_image_solidTriangle_iff {m : ℕ} (w : Fin m → Fin 3) (i : Fin 3) :
    corner i ∈ wordMap w '' solidTriangle ↔ ∀ k, w k = i := by
  induction m with
  | zero => simp [corner_mem_solidTriangle]
  | succ m ih =>
    rw [← Fin.cons_self_tail w, wordMap_cons, image_comp]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨hi, rfl⟩ := cellMap_eq_corner (mapsTo_wordMap_solidTriangle _ |>.image_subset hx) h
      exact Fin.forall_fin_succ.mpr ⟨by simpa using hi, by simpa using (ih _).mp hx⟩
    · intro h
      have hi : w 0 = i := by simpa using h 0
      have ht : ∀ k, Fin.tail w k = i := fun k ↦ by simpa using h k.succ
      exact ⟨corner i, (ih _).mpr ht, by simp [hi]⟩

private theorem wordMap_corner_of_forall_eq {m : ℕ} (w : Fin m → Fin 3) (i : Fin 3)
    (hw : ∀ k, w k = i) : wordMap w (corner i) = corner i := by
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [← Fin.cons_self_tail w, wordMap_cons]
    simp only [Function.comp_apply, ih (Fin.tail w) (fun k ↦ hw k.succ), hw 0]
    exact isFixedPt_cellMap i

/-- When two distinct solid cells at the same level meet, their intersection consists of
one point, which is a corner of each cell. -/
theorem wordMap_image_solidTriangle_inter_eq_singleton {m : ℕ} {u v : Fin m → Fin 3}
    (huv : u ≠ v) {x : Plane} (hx : x ∈ wordMap u '' solidTriangle)
    (hy : x ∈ wordMap v '' solidTriangle) :
    (∃ i j, wordMap u (corner i) = x ∧ wordMap v (corner j) = x) ∧
      wordMap u '' solidTriangle ∩ wordMap v '' solidTriangle = {x} := by
  induction m generalizing x with
  | zero => exact (huv (Subsingleton.elim u v)).elim
  | succ m ih =>
    have hu : wordMap u = cellMap (u 0) ∘ wordMap (Fin.tail u) := by
      rw [← wordMap_cons, Fin.cons_self_tail]
    have hv : wordMap v = cellMap (v 0) ∘ wordMap (Fin.tail v) := by
      rw [← wordMap_cons, Fin.cons_self_tail]
    rw [hu, image_comp] at hx
    rw [hv, image_comp] at hy
    simp only [hu, hv, image_comp]
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := hy
    by_cases h : u 0 = v 0
    · rw [← h] at hab ⊢
      obtain rfl := cellMap_injective _ hab
      have htail : Fin.tail u ≠ Fin.tail v := fun ht ↦ huv <| by
        rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, h, ht]
      obtain ⟨⟨i, j, hi, hj⟩, hsingle⟩ := ih htail ha hb
      refine ⟨⟨i, j, by simp [hi], by simp [hj]⟩, ?_⟩
      rw [← image_inter (cellMap_injective (u 0)), hsingle, image_singleton]
    · have hsub :
          cellMap (u 0) '' (wordMap (Fin.tail u) '' solidTriangle) ∩
            cellMap (v 0) '' (wordMap (Fin.tail v) '' solidTriangle) ⊆
              {cellMap (u 0) (corner (v 0))} := by
        rw [← cellMap_image_solidTriangle_inter h]
        exact inter_subset_inter (image_mono (mapsTo_wordMap_solidTriangle _).image_subset)
          (image_mono (mapsTo_wordMap_solidTriangle _).image_subset)
      have hmem : cellMap (u 0) a ∈
          cellMap (u 0) '' (wordMap (Fin.tail u) '' solidTriangle) ∩
            cellMap (v 0) '' (wordMap (Fin.tail v) '' solidTriangle) :=
        ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have hcorner := mem_singleton_iff.mp (hsub hmem)
      have ea : a = corner (v 0) := cellMap_injective _ hcorner
      have eb : b = corner (u 0) :=
        cellMap_injective _ (hab.trans (hcorner.trans (cellMap_corner_comm _ _)))
      have hwa := (corner_mem_wordMap_image_solidTriangle_iff _ _).mp (ea ▸ ha)
      have hwb := (corner_mem_wordMap_image_solidTriangle_iff _ _).mp (eb ▸ hb)
      refine ⟨⟨v 0, u 0, ?_, ?_⟩, subset_antisymm ?_ (singleton_subset_iff.mpr hmem)⟩
      · simp [wordMap_corner_of_forall_eq _ _ hwa, ea]
      · simpa [wordMap_corner_of_forall_eq _ _ hwb, eb] using hab
      · exact hcorner ▸ hsub

/-- Every level vertex belongs to the solid triangle. -/
theorem vertices_subset_solidTriangle (m : ℕ) : (vertices m : Set Plane) ⊆ solidTriangle := by
  intro x hx
  obtain ⟨w, i, rfl⟩ := mem_vertices.mp hx
  exact mapsTo_wordMap_solidTriangle w (corner_mem_solidTriangle i)

/-- The two vertex copies at distinct corners share exactly their junction vertex. -/
theorem image_vertices_inter (m : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    cellMap i '' (vertices m : Set Plane) ∩ cellMap j '' (vertices m : Set Plane) =
      {cellMap i (corner j)} := by
  apply Subset.antisymm
  · rw [← cellMap_image_solidTriangle_inter hij]
    exact inter_subset_inter (image_mono (vertices_subset_solidTriangle m))
      (image_mono (vertices_subset_solidTriangle m))
  · rintro _ rfl
    exact ⟨mem_image_of_mem _ (corner_mem_vertices m j),
      ⟨corner i, corner_mem_vertices m i, cellMap_corner_comm j i⟩⟩

open scoped Classical in
/-- The three edge copies in the successor graph are pairwise disjoint. -/
theorem pairwise_disjoint_image_edges (m : ℕ) :
    Pairwise fun i j ↦ Disjoint ((edges m).image (Sym2.map (cellMap i)))
      ((edges m).image (Sym2.map (cellMap j))) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun e hei hej ↦ ?_
  have he : e ∈ edges (m + 1) := by
    rw [edges_succ]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hei⟩
  have hsingle {x : Plane} (hx : x ∈ e) : x = cellMap i (corner j) := by
    obtain ⟨ei, hi, rfl⟩ := Finset.mem_image.mp hei
    obtain ⟨ej, hj, heq⟩ := Finset.mem_image.mp hej
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hx
    have hxj : cellMap i a ∈ Sym2.map (cellMap j) ej := heq ▸ hx
    obtain ⟨b, hb, hbj⟩ := Sym2.mem_map.mp hxj
    have hmem : cellMap i a ∈
        cellMap i '' (vertices m : Set Plane) ∩ cellMap j '' (vertices m : Set Plane) :=
      ⟨mem_image_of_mem _ (mem_vertices_of_mem_edges hi ha),
        ⟨b, mem_vertices_of_mem_edges hj hb, hbj⟩⟩
    rwa [image_vertices_inter m hij, mem_singleton_iff] at hmem
  obtain ⟨⟨x, y⟩⟩ := e
  exact not_isDiag_of_mem_edges he
    (Sym2.mk_isDiag_iff.mpr ((hsingle (by simp)).trans (hsingle (by simp)).symm))

end TauCeti.SierpinskiGasket
