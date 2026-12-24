/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import TauCeti.Analysis.SierpinskiGasket.Basic
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

/-!
# Separation of cells of the Sierpiński gasket

Write `T` for the solid triangle `convexHull ℝ (range corner)`. Two distinct level-`m` copies
of `T` meet in at most one point, a corner of both (`exists_common_corner_of_mem_inter`).
If points of the two copies are closer than the altitude
`(√3 / 2) (1 / 2)^m`, the copies share a corner (`exists_common_corner_of_dist_lt`). This
allows one to compare values of a function at nearby points by its oscillation within cells,
passing through the shared corner.
Consequently a point of a cell other than its corners lies in no other cell of the same level
(`eq_of_wordMap_eq_wordMap`).

The proof strips off the common prefix of the words. At the first different letters `i, j`,
the two copies must approach the junction `cellMap i (corner j)`. Projecting onto the altitude
through `corner j` shows that the remaining letters on the first side must all be `j`, and
similarly on the other side.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace TauCeti.SierpinskiGasket

/-- Each map of the Sierpiński system sends the solid triangle into itself. -/
theorem mapsTo_sierpinskiIFS_convexHull (i : Fin 3) :
    MapsTo (sierpinskiIFS i) (convexHull ℝ (range corner)) (convexHull ℝ (range corner)) := by
  intro x hx
  rw [sierpinskiIFS_apply, cellMap_apply]
  exact (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (mem_range_self i)) hx

/-- The solid triangle is invariant under every word of the Sierpiński system. -/
theorem mapsTo_wordMap_convexHull (w : List (Fin 3)) :
    MapsTo (sierpinskiIFS.wordMap w) (convexHull ℝ (range corner))
      (convexHull ℝ (range corner)) :=
  sierpinskiIFS.mapsTo_wordMap mapsTo_sierpinskiIFS_convexHull w

/-- Every attractor lies in the solid triangle spanned by the three corners. -/
theorem subset_convexHull_of_isAttractor {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) :
    K ⊆ convexHull ℝ (range corner) :=
  hK.subset_of_isClosed ((finite_range corner).isClosed_convexHull ℝ)
    ((range_nonempty corner).mono (subset_convexHull ℝ _)) mapsTo_sierpinskiIFS_convexHull

/-! ### Projection onto the altitudes -/

/-- Unit vector from a corner towards the opposite side. -/
private def normal : Fin 3 → Plane :=
  ![WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2], WithLp.toLp 2 ![-Real.sqrt 3 / 2, 1 / 2],
    WithLp.toLp 2 ![0, -1]]

private theorem norm_normal (i : Fin 3) : ‖normal i‖ = 1 := by
  have h : ⟪normal i, normal i⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> norm_num [normal, PiLp.toLp_apply, div_pow, Real.sq_sqrt]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (normal i)]

/-- Signed distance along the altitude, measured from the corner. -/
private def depth (i : Fin 3) (x : Plane) : ℝ := ⟪normal i, x - corner i⟫_ℝ

private theorem depth_corner (i j : Fin 3) :
    depth i (corner j) = if i = j then 0 else Real.sqrt 3 / 2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [depth, normal, PiLp.inner_apply, Fin.sum_univ_two, PiLp.toLp_apply] <;> ring

private theorem depth_cellMap (i j : Fin 3) (x : Plane) :
    depth i (cellMap j x) = (depth i (corner j) + depth i x) / 2 := by
  simp only [depth, cellMap_apply, midpoint_eq_smul_add, invOf_eq_inv, inner_sub_right,
    real_inner_smul_right, inner_add_right]
  ring

private theorem depth_sub_le_dist (i : Fin 3) (x y : Plane) :
    depth i x - depth i y ≤ dist x y := by
  rw [depth, depth, ← inner_sub_right, sub_sub_sub_cancel_right, dist_eq_norm]
  simpa only [norm_normal, one_mul] using real_inner_le_norm (normal i) (x - y)

private theorem depth_bounds (i : Fin 3) {x : Plane} (hx : x ∈ convexHull ℝ (range corner)) :
    depth i x ∈ Icc 0 (Real.sqrt 3 / 2) ∧ (depth i x = 0 → x = corner i) := by
  let S := {y | depth i y ∈ Icc 0 (Real.sqrt 3 / 2) ∧ (depth i y = 0 → y = corner i)}
  suffices convexHull ℝ (range corner) ⊆ S from this hx
  apply convexHull_min
  · rintro _ ⟨j, rfl⟩
    have hp : 0 < Real.sqrt 3 / 2 := by positivity
    by_cases h : i = j <;> simp [S, depth_corner, h, hp.le, hp.ne']
  · apply convex_iff_forall_pos.2
    rintro y ⟨hy, ey⟩ z ⟨hz, ez⟩ a b ha hb hab
    have h : depth i (a • y + b • z) = a * depth i y + b * depth i z := by
      simp only [depth, inner_sub_right, inner_add_right, real_inner_smul_right]
      linear_combination ⟪normal i, corner i⟫_ℝ * hab
    simp only [S, mem_ofPred_eq, h]
    refine ⟨convex_Icc _ _ hy hz ha.le hb.le hab, fun he ↦ ?_⟩
    obtain ⟨hay, hbz⟩ := (add_eq_zero_iff_of_nonneg_left (mul_nonneg ha.le hy.1)
      (mul_nonneg hb.le hz.1)).mp he
    rw [ey ((mul_eq_zero.mp hay).resolve_left ha.ne'),
      ez ((mul_eq_zero.mp hbz).resolve_left hb.ne'),
      ← add_smul, hab, one_smul]

/-! ### Cells near a corner -/

/-- A cell entering the strip of width one small altitude at `corner i` is the cell
with constant address `i`. -/
private theorem eq_replicate_of_depth_lt {i : Fin 3} {w : List (Fin 3)} {x : Plane}
    (hx : x ∈ convexHull ℝ (range corner))
    (h : depth i (sierpinskiIFS.wordMap w x) < Real.sqrt 3 / 2 * (1 / 2) ^ w.length) :
    w = List.replicate w.length i := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply, depth_cellMap,
      depth_corner, List.length_cons, pow_succ] at h
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte] at h
      rw [List.length_cons, List.replicate_succ, List.cons.injEq]
      exact ⟨rfl, ih (by linarith)⟩
    · simp only [hij, ↓reduceIte] at h
      have hpow := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := w.length)
      have hn := (depth_bounds i (mapsTo_wordMap_convexHull w hx)).1.1
      linarith [mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg 3)]

/-- The only solid cell of a given level containing an original corner has constant address. -/
theorem corner_mem_wordMap_image_convexHull_iff {w : List (Fin 3)} {i : Fin 3} :
    corner i ∈ sierpinskiIFS.wordMap w '' convexHull ℝ (range corner) ↔
      w = List.replicate w.length i := by
  constructor
  · rintro ⟨x, hx, he⟩
    apply eq_replicate_of_depth_lt hx
    simp only [he, depth_corner, ↓reduceIte]
    positivity
  · intro hw
    exact ⟨corner i, subset_convexHull ℝ _ (mem_range_self i), by rw [hw, wordMap_replicate_corner]⟩

/-- Across two different first-level cells, the distance controls the depth of the
first preimage relative to the junction corner. -/
private theorem depth_le_two_mul_dist_cellMap {i j : Fin 3} (hij : i ≠ j) (x : Plane)
    {y : Plane} (hy : y ∈ convexHull ℝ (range corner)) :
    depth j x ≤ 2 * dist (cellMap i x) (cellMap j y) := by
  have h := depth_sub_le_dist j (cellMap i x) (cellMap j y)
  simp only [depth_cellMap, depth_corner, hij.symm, ↓reduceIte] at h
  linarith [(depth_bounds j hy).1.2]

/-- Two distinct first-level copies of the solid triangle meet precisely at their junction. -/
theorem cellMap_eq_cellMap_iff {i j : Fin 3} (hij : i ≠ j) {x y : Plane}
    (hx : x ∈ convexHull ℝ (range corner)) (hy : y ∈ convexHull ℝ (range corner)) :
    cellMap i x = cellMap j y ↔ x = corner j ∧ y = corner i := by
  constructor
  · intro h
    have hd := depth_le_two_mul_dist_cellMap hij x hy
    rw [h, dist_self, mul_zero] at hd
    have hxj := (depth_bounds j hx).2 (hd.antisymm (depth_bounds j hx).1.1)
    rw [hxj, cellMap_corner_comm] at h
    exact ⟨hxj, cellMap_injective j h.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact cellMap_corner_comm i j

/-! ### Intersections and separation at an arbitrary level -/

/-- Distinct words of equal length give solid cells meeting in at most one point. -/
theorem subsingleton_inter_wordMap_image_convexHull {w v : List (Fin 3)}
    (hlen : w.length = v.length) (hne : w ≠ v) :
    (sierpinskiIFS.wordMap w '' convexHull ℝ (range corner) ∩
      sierpinskiIFS.wordMap v '' convexHull ℝ (range corner)).Subsingleton := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons i w ih =>
    cases v with
    | nil => simp at hlen
    | cons j v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [IFS.wordMap_cons, sierpinskiIFS_apply, image_comp]
      by_cases hij : i = j
      · subst j
        rw [← image_inter (cellMap_injective i)]
        exact (ih hlen (fun h ↦ hne (congrArg (List.cons i) h))).image _
      · apply subsingleton_of_subset_singleton (a := cellMap i (corner j))
        rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, ⟨_, ⟨y, hy, rfl⟩, he⟩⟩
        have h := (cellMap_eq_cellMap_iff hij (mapsTo_wordMap_convexHull w hx)
          (mapsTo_wordMap_convexHull v hy)).mp he.symm
        rw [h.1]
        exact mem_singleton _

/-- Near the junction of two first-level copies, only the constant tail can occur. -/
private theorem eq_replicate_of_dist_cellMap_lt {i j : Fin 3} (hij : i ≠ j)
    {w : List (Fin 3)} {x y : Plane} (hx : x ∈ convexHull ℝ (range corner))
    (hy : y ∈ convexHull ℝ (range corner))
    (hd : dist (cellMap i (sierpinskiIFS.wordMap w x)) (cellMap j y) <
      Real.sqrt 3 / 2 * ((1 / 2) ^ w.length * (1 / 2))) :
    w = List.replicate w.length j := by
  apply eq_replicate_of_depth_lt hx
  linarith [depth_le_two_mul_dist_cellMap hij (sierpinskiIFS.wordMap w x) hy]

/-- **Separation at the scale of a cell.** If two solid cells of the same level contain
points at distance less than the altitude of a cell, they have a common corner. -/
theorem exists_common_corner_of_dist_lt {w v : List (Fin 3)} (hlen : w.length = v.length)
    {x y : Plane} (hx : x ∈ sierpinskiIFS.wordMap w '' convexHull ℝ (range corner))
    (hy : y ∈ sierpinskiIFS.wordMap v '' convexHull ℝ (range corner))
    (hd : dist x y < Real.sqrt 3 / 2 * (1 / 2) ^ w.length) :
    ∃ i j, sierpinskiIFS.wordMap w (corner i) = sierpinskiIFS.wordMap v (corner j) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨0, 0, rfl⟩
    | cons => simp at hlen
  | cons i w ih =>
    cases v with
    | nil => simp at hlen
    | cons j v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply, List.length_cons,
        pow_succ] at hd ⊢
      by_cases hij : i = j
      · subst j
        rw [dist_cellMap] at hd
        obtain ⟨a, b, hab⟩ := ih hlen (by linarith)
        exact ⟨a, b, congrArg (cellMap i) hab⟩
      · have hw := eq_replicate_of_dist_cellMap_lt hij hx (mapsTo_wordMap_convexHull v hy) hd
        rw [dist_comm, hlen] at hd
        have hv := eq_replicate_of_dist_cellMap_lt (Ne.symm hij) hy
          (mapsTo_wordMap_convexHull w hx) hd
        exact ⟨j, i, by rw [hw, hv, wordMap_replicate_corner, wordMap_replicate_corner,
          cellMap_corner_comm]⟩

/-- A point in two distinct solid cells of the same level is a corner of both. -/
theorem exists_common_corner_of_mem_inter {w v : List (Fin 3)} (hlen : w.length = v.length)
    (hne : w ≠ v) {z : Plane} (hz : z ∈ sierpinskiIFS.wordMap w '' convexHull ℝ (range corner) ∩
      sierpinskiIFS.wordMap v '' convexHull ℝ (range corner)) :
    ∃ i j, z = sierpinskiIFS.wordMap w (corner i) ∧ z = sierpinskiIFS.wordMap v (corner j) := by
  obtain ⟨i, j, he⟩ := exists_common_corner_of_dist_lt hlen hz.1 hz.2
    (by rw [dist_self]; positivity)
  have hc (k : Fin 3) := subset_convexHull ℝ (range corner) (mem_range_self k)
  have hi := subsingleton_inter_wordMap_image_convexHull hlen hne hz
    ⟨mem_image_of_mem _ (hc i), ⟨corner j, hc j, he.symm⟩⟩
  exact ⟨i, j, hi, hi.trans he⟩

/-- The Sierpiński system is a similarity system: each cell map halves all distances. -/
theorem isSimilarity_sierpinskiIFS : sierpinskiIFS.IsSimilarity :=
  ⟨fun i x y ↦ by rw [sierpinskiIFS_apply, dist_cellMap, sierpinskiIFS_ratio]; push_cast; ring⟩

/-- A point of the solid triangle other than a corner determines its solid cell: if its images
under two words of the same length coincide with images of points of the triangle, the words are
equal. -/
theorem eq_of_wordMap_eq_wordMap {w v : List (Fin 3)} (hlen : w.length = v.length) {x y : Plane}
    (hx : x ∈ convexHull ℝ (range corner)) (hy : y ∈ convexHull ℝ (range corner))
    (hxc : x ∉ range corner) (h : sierpinskiIFS.wordMap w x = sierpinskiIFS.wordMap v y) :
    w = v := by
  by_contra hne
  obtain ⟨i, -, hi, -⟩ := exists_common_corner_of_mem_inter hlen hne
    ⟨mem_image_of_mem _ hx, ⟨y, hy, h.symm⟩⟩
  exact hxc ⟨i, (isSimilarity_sierpinskiIFS.injective_wordMap w hi).symm⟩

/-- Disjoint cells of the same level are at least one cell altitude apart. This applies both
to the solid triangle and to an attractor, by `corner_mem_of_isAttractor` and
`subset_convexHull_of_isAttractor`. -/
theorem le_dist_of_disjoint_wordMap_image {K : Set Plane} (hc : ∀ i, corner i ∈ K)
    (hsub : K ⊆ convexHull ℝ (range corner))
    {w v : List (Fin 3)} (hlen : w.length = v.length)
    (h : Disjoint (sierpinskiIFS.wordMap w '' K) (sierpinskiIFS.wordMap v '' K))
    {x y : Plane} (hx : x ∈ sierpinskiIFS.wordMap w '' K) (hy : y ∈ sierpinskiIFS.wordMap v '' K) :
    Real.sqrt 3 / 2 * (1 / 2) ^ w.length ≤ dist x y := by
  by_contra! hd
  obtain ⟨i, j, he⟩ := exists_common_corner_of_dist_lt hlen (image_mono hsub hx)
    (image_mono hsub hy) hd
  exact disjoint_left.1 h (mem_image_of_mem _ (hc i)) ⟨corner j, hc j, he.symm⟩

end TauCeti.SierpinskiGasket
