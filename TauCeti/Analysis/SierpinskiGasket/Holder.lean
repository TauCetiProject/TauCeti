/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SierpinskiGasket.CellSeparation
public import TauCeti.Analysis.SierpinskiGasket.LevelGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hölder bounds on the Sierpiński gasket from bounds on cells

The Hölder continuity of harmonic functions and the comparison of the resistance metric with
the Euclidean metric both rest on one passage from cells to points. A function `d` of two
points satisfying the triangle inequality, and bounded on every cell of level `m` by
`C ((1/2)^m)^β`, is bounded by a constant times `|x − y|^β` everywhere
(`le_mul_dist_rpow_of_cell_bound`). Two points closer than `(√3/2) 2^(−m)` lie in cells of
level `m` that share a corner (`exists_common_corner_of_dist_lt`), so passing through that
corner bounds `d` between them by `2 C ((1/2)^m)^β` (`le_two_mul_mul_rpow_of_dist_lt`); the
level is then chosen with `(√3/2) 2^(−m−1) ≤ |x − y|`. On the gasket the cell bounds decay
like `(3/5)^m`, which is `((1/2)^m)^β` for `β = log (5/3) / log 2`
(`le_mul_dist_rpow_log_div_log_of_cell_bound`).

The statements are made for a set `S` in the solid triangle `T`, containing the vertices `V_*`
and covered at every level by its images `F_w(S)` under the words of that level; `d` need
satisfy the triangle inequality only on `S`. The gasket `K` is such a set (by
`TauCeti.IFS.IsAttractor.exists_mem_wordMap_image`, `vertexSet_subset_of_isAttractor` and
`subset_convexHull_of_isAttractor`), and so is `V_*`, every vertex being the image of a vertex
under a word of each given length.

For `S = V_*` a bound on a cell follows from bounds between its corners
(`le_two_mul_mul_pow_div_one_sub_of_corner_bound`): if `d` satisfies the triangle inequality on
`V_*` and `d(F_w pᵢ, F_w pⱼ) ≤ C r^|w|` for every word `w` and all corners, with `r < 1`,
then every vertex `x` of the cell of `w` has `d(x, F_w pᵢ) ≤ C r^|w| / (1 − r)`
(`le_mul_pow_div_one_sub_of_corner_bound`). The vertex is joined to the corner by a chain of
corners of ever smaller cells, the corners of a cell of level `l` contributing `C r^l`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1203.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti.SierpinskiGasket

/-! ### Bounds between the vertices of a cell -/

section Chain

variable {d : Plane → Plane → ℝ} {C r : ℝ}

/-- The chain bound in terms of words: the vertex `F_w (F_u pⱼ)` of the cell of `w` is within
`C r^|w| / (1 − r)` of each corner `F_w pᵢ`. -/
private theorem wordMap_wordMap_corner_le (hr₁ : r < 1)
    (htri : ∀ x ∈ vertexSet, ∀ y ∈ vertexSet, ∀ z ∈ vertexSet, d x y ≤ d x z + d z y)
    (hcorner : ∀ (w : List (Fin 3)) (i j : Fin 3),
      d (sierpinskiIFS.wordMap w (corner i)) (sierpinskiIFS.wordMap w (corner j)) ≤
        C * r ^ w.length)
    (u w : List (Fin 3)) (i j : Fin 3) :
    d (sierpinskiIFS.wordMap w (sierpinskiIFS.wordMap u (corner j)))
        (sierpinskiIFS.wordMap w (corner i)) ≤ C * r ^ w.length / (1 - r) := by
  have hr : 0 < 1 - r := sub_pos.2 hr₁
  induction u generalizing w i with
  | nil =>
    -- A corner of the cell: the bound between corners, which is at most `C r^|w| / (1 - r)`
    -- because `0 ≤ d(z, z) ≤ C r^(|w| + 1)` at a corner `z` of a cell of level `|w| + 1`.
    have hpos : 0 ≤ C * r ^ w.length * r := by
      have hz := vertices_subset_vertexSet _ (wordMap_corner_mem_vertices (w ++ [0]) 0)
      have h₁ := htri _ hz _ hz _ hz
      have h₂ := hcorner (w ++ [0]) 0 0
      rw [List.length_append, List.length_singleton, pow_succ, ← mul_assoc] at h₂
      linarith
    rw [IFS.wordMap_nil, id_eq]
    refine (hcorner w j i).trans ?_
    rw [le_div_iff₀ hr]
    linarith
  | cons a u ih =>
    -- Pass through the corner `F_w pₐ = F_(w a) pₐ` of the cell of `w a`.
    have hwa (x : Plane) : sierpinskiIFS.wordMap (w ++ [a]) x =
        sierpinskiIFS.wordMap w (cellMap a x) := by
      simp [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil]
    have h₁ := ih (w ++ [a]) a
    rw [hwa, hwa, (isFixedPt_cellMap a).eq, List.length_append, List.length_singleton] at h₁
    have hx : sierpinskiIFS.wordMap w (sierpinskiIFS.wordMap (a :: u) (corner j)) ∈ vertexSet := by
      rw [← Function.comp_apply (f := sierpinskiIFS.wordMap w), ← IFS.wordMap_append]
      exact vertices_subset_vertexSet _ (wordMap_corner_mem_vertices _ j)
    rw [IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply]
    rw [IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply] at hx
    calc _ ≤ d (sierpinskiIFS.wordMap w (cellMap a (sierpinskiIFS.wordMap u (corner j))))
            (sierpinskiIFS.wordMap w (corner a)) +
          d (sierpinskiIFS.wordMap w (corner a)) (sierpinskiIFS.wordMap w (corner i)) :=
          htri _ hx _ (vertices_subset_vertexSet _ (wordMap_corner_mem_vertices w i)) _
            (vertices_subset_vertexSet _ (wordMap_corner_mem_vertices w a))
      _ ≤ C * r ^ (w.length + 1) / (1 - r) + C * r ^ w.length := add_le_add h₁ (hcorner w a i)
      _ = C * r ^ w.length / (1 - r) := by
        field_simp
        ring

/-- **From the corners of the cells to their vertices.** Let `d` satisfy the triangle inequality
on `V_*`, and let `d(F_w pᵢ, F_w pⱼ) ≤ C r^|w|` for every word `w` and all corners, where
`r < 1`. Then every vertex `x` of the cell of a word `w` has `d(x, F_w pᵢ) ≤ C r^|w| / (1 − r)`.
Applied to `fun x y ↦ d y x`, this bounds `d(F_w pᵢ, x)` as well. -/
theorem le_mul_pow_div_one_sub_of_corner_bound (hr₁ : r < 1)
    (htri : ∀ x ∈ vertexSet, ∀ y ∈ vertexSet, ∀ z ∈ vertexSet, d x y ≤ d x z + d z y)
    (hcorner : ∀ (w : List (Fin 3)) (i j : Fin 3),
      d (sierpinskiIFS.wordMap w (corner i)) (sierpinskiIFS.wordMap w (corner j)) ≤
        C * r ^ w.length)
    {w : List (Fin 3)} {x : Plane} (hx : x ∈ sierpinskiIFS.wordMap w '' vertexSet) (i : Fin 3) :
    d x (sierpinskiIFS.wordMap w (corner i)) ≤ C * r ^ w.length / (1 - r) := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨n, hn⟩ := mem_vertexSet.1 hy
  obtain ⟨u, j, rfl⟩ := mem_vertices.1 hn
  exact wordMap_wordMap_corner_le hr₁ htri hcorner _ w i j

/-- **A bound on the cells of `V_*` from bounds between their corners.** Under the hypotheses of
`le_mul_pow_div_one_sub_of_corner_bound`, two vertices `x`, `y` of the cell of a word `w` have
`d(x, y) ≤ 2 C r^|w| / (1 − r)`. -/
theorem le_two_mul_mul_pow_div_one_sub_of_corner_bound (hr₁ : r < 1)
    (htri : ∀ x ∈ vertexSet, ∀ y ∈ vertexSet, ∀ z ∈ vertexSet, d x y ≤ d x z + d z y)
    (hcorner : ∀ (w : List (Fin 3)) (i j : Fin 3),
      d (sierpinskiIFS.wordMap w (corner i)) (sierpinskiIFS.wordMap w (corner j)) ≤
        C * r ^ w.length)
    {w : List (Fin 3)} {x y : Plane} (hx : x ∈ sierpinskiIFS.wordMap w '' vertexSet)
    (hy : y ∈ sierpinskiIFS.wordMap w '' vertexSet) :
    d x y ≤ 2 * (C * r ^ w.length / (1 - r)) := by
  have hV {z : Plane} (hz : z ∈ sierpinskiIFS.wordMap w '' vertexSet) : z ∈ vertexSet := by
    obtain ⟨z, hz, rfl⟩ := hz
    obtain ⟨n, hn⟩ := mem_vertexSet.1 hz
    obtain ⟨u, j, rfl⟩ := mem_vertices.1 hn
    rw [← Function.comp_apply (f := sierpinskiIFS.wordMap w), ← IFS.wordMap_append]
    exact vertices_subset_vertexSet _ (wordMap_corner_mem_vertices _ j)
  have h₁ := le_mul_pow_div_one_sub_of_corner_bound hr₁ htri hcorner hx 0
  -- The reversed function satisfies the same hypotheses.
  have h₂ := le_mul_pow_div_one_sub_of_corner_bound (d := fun a b ↦ d b a) hr₁
    (fun a ha b hb c hc ↦ by linarith [htri b hb a ha c hc]) (fun w i j ↦ hcorner w j i) hy 0
  linarith [htri x (hV hx) y (hV hy) _
    (vertices_subset_vertexSet _ (wordMap_corner_mem_vertices w 0))]

end Chain

/-! ### From bounds on cells to Hölder bounds -/

section Holder

variable {S : Set Plane} {d : Plane → Plane → ℝ} {C β : ℝ}

/-- Choice of the level: a distance `δ` with `0 < δ < √3/2` lies between the altitudes
`(√3/2) (1/2)^(m+1)` and `(√3/2) (1/2)^m` of the cells of two consecutive levels. -/
private theorem exists_altitude_le_lt {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < √3 / 2) :
    ∃ m : ℕ, √3 / 2 * (1 / 2) ^ (m + 1) ≤ δ ∧ δ < √3 / 2 * (1 / 2) ^ m := by
  have h3 : 0 < √3 / 2 := by positivity
  have hex : ∃ n : ℕ, √3 / 2 * (1 / 2) ^ n ≤ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ₀ h3) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by rw [lt_div_iff₀ h3] at hn; linarith⟩
  classical
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, pow_zero, mul_one] at this
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨m, by rw [← Nat.succ_eq_add_one, ← hm]; exact Nat.find_spec hex, ?_⟩
  exact not_le.1 (Nat.find_min hex (by omega : m < Nat.find hex))

/-- **Nearby points.** Let `S ⊆ T` contain the vertices `V_*` and be covered at every level by
its images `F_w(S)` under the words of that level, and let `d` satisfy the triangle inequality on
`S`. If `d(x, y) ≤ C ((1/2)^|w|)^β` for all points `x`, `y` of `S` in the same cell `F_w(S)`, then
two points of `S` closer than the altitude `(√3/2) (1/2)^m` of a cell of level `m` have
`d(x, y) ≤ 2 C ((1/2)^m)^β`: their cells of level `m` share a corner. -/
theorem le_two_mul_mul_rpow_of_dist_lt (hT : S ⊆ convexHull ℝ (range corner))
    (hV : vertexSet ⊆ S)
    (hcover : ∀ x ∈ S, ∀ m : ℕ, ∃ w : List (Fin 3), w.length = m ∧
      x ∈ sierpinskiIFS.wordMap w '' S)
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x y ≤ d x z + d z y)
    (hcell : ∀ w : List (Fin 3), ∀ x ∈ S, x ∈ sierpinskiIFS.wordMap w '' S →
      ∀ y ∈ S, y ∈ sierpinskiIFS.wordMap w '' S → d x y ≤ C * ((1 / 2) ^ w.length) ^ β)
    {m : ℕ} {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (hxy : dist x y < √3 / 2 * (1 / 2) ^ m) :
    d x y ≤ 2 * (C * ((1 / 2) ^ m) ^ β) := by
  obtain ⟨w, rfl, hxw⟩ := hcover x hx m
  obtain ⟨v, hv, hyv⟩ := hcover y hy w.length
  obtain ⟨i, j, hij⟩ := exists_common_corner_of_dist_lt hv.symm (image_mono hT hxw)
    (image_mono hT hyv) hxy
  -- The common corner `z = F_w pᵢ = F_v pⱼ` lies in both cells.
  have hz : sierpinskiIFS.wordMap w (corner i) ∈ S :=
    hV (vertices_subset_vertexSet _ (wordMap_corner_mem_vertices w i))
  have hc (k : Fin 3) : corner k ∈ S := hV (vertices_subset_vertexSet 0 (corner_mem_vertices 0 k))
  have h₁ := hcell w x hx hxw _ hz (mem_image_of_mem _ (hc i))
  have h₂ := hcell v _ hz (hij ▸ mem_image_of_mem _ (hc j)) y hy hyv
  rw [hv] at h₂
  linarith [htri x hx y hy _ hz]

/-- **Hölder bounds from bounds on cells.** Let `S ⊆ T` contain the vertices `V_*` and be covered
at every level `m` by its images `F_w(S)` under the words of length `m`, and let `d` satisfy the
triangle inequality on `S`. If `d(x, y) ≤ C ((1/2)^|w|)^β` for all points `x`, `y` of `S` in the
same cell `F_w(S)`, where `β ≥ 0`, then `d(x, y) ≤ 2 C (4/√3)^β |x − y|^β` on `S`. -/
theorem le_mul_dist_rpow_of_cell_bound (hT : S ⊆ convexHull ℝ (range corner))
    (hV : vertexSet ⊆ S)
    (hcover : ∀ x ∈ S, ∀ m : ℕ, ∃ w : List (Fin 3), w.length = m ∧
      x ∈ sierpinskiIFS.wordMap w '' S)
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x y ≤ d x z + d z y) (hβ : 0 ≤ β)
    (hcell : ∀ w : List (Fin 3), ∀ x ∈ S, x ∈ sierpinskiIFS.wordMap w '' S →
      ∀ y ∈ S, y ∈ sierpinskiIFS.wordMap w '' S → d x y ≤ C * ((1 / 2) ^ w.length) ^ β)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    d x y ≤ 2 * C * (4 / √3) ^ β * dist x y ^ β := by
  have hc : corner 0 ∈ S := hV (vertices_subset_vertexSet 0 (corner_mem_vertices 0 0))
  have hS {z : Plane} (hz : z ∈ S) : z ∈ sierpinskiIFS.wordMap [] '' S := by
    simpa [IFS.wordMap_nil] using hz
  -- The constant is nonnegative, by the triangle inequality at a corner.
  have hC : 0 ≤ C := by
    have h₁ := htri _ hc _ hc _ hc
    have h₂ := hcell [] _ hc (hS hc) _ hc (hS hc)
    simp only [List.length_nil, pow_zero, Real.one_rpow, mul_one] at h₂
    linarith
  have hnear {m : ℕ} (h : dist x y < √3 / 2 * (1 / 2) ^ m) :
      d x y ≤ 2 * (C * ((1 / 2) ^ m) ^ β) :=
    le_two_mul_mul_rpow_of_dist_lt hT hV hcover htri hcell hx hy h
  rcases eq_or_ne x y with rfl | hxy
  · -- Equal points: `d x x` is at most the bound `2 C ((1/2)^m)^β` of every level `m`.
    have h (m : ℕ) := hnear (m := m) (by rw [dist_self]; positivity)
    rcases hβ.eq_or_lt with rfl | hβ
    · simpa using h 0
    rw [dist_self, Real.zero_rpow hβ.ne', mul_zero]
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) β)
      (Real.rpow_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hβ)).const_mul C).const_mul 2
    rw [mul_zero, mul_zero] at hlim
    refine ge_of_tendsto' hlim fun m ↦ ?_
    rw [Real.rpow_pow_comm (by norm_num)]
    exact h m
  have hδ₀ : 0 < dist x y := dist_pos.2 hxy
  rw [mul_assoc (2 * C), ← Real.mul_rpow (by positivity) dist_nonneg]
  by_cases hδ : √3 / 2 ≤ dist x y
  · -- Far points: the bound on the single cell of level `0`.
    have h := hcell [] x hx (hS hx) y hy (hS hy)
    simp only [List.length_nil, pow_zero, Real.one_rpow, mul_one] at h
    have h1 : 1 ≤ (4 / √3 * dist x y) ^ β := by
      refine Real.one_le_rpow ?_ hβ
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith
  · -- Near points: the level `m` of the distance, where `(1/2)^m ≤ (4/√3) |x − y|`.
    obtain ⟨m, hm₁, hm₂⟩ := exists_altitude_le_lt hδ₀ (not_le.1 hδ)
    have hscale : ((1 / 2 : ℝ) ^ m) ^ β ≤ (4 / √3 * dist x y) ^ β := by
      refine Real.rpow_le_rpow (by positivity) ?_ hβ
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [pow_succ] at hm₁
      nlinarith [Real.sqrt_nonneg 3]
    linarith [hnear hm₂, mul_le_mul_of_nonneg_left hscale hC]

/-- The gasket exponent: `((1/2)^m)^β = (3/5)^m` for `β = log (5/3) / log 2`. -/
private theorem one_half_pow_rpow_log_div_log (m : ℕ) :
    ((1 / 2 : ℝ) ^ m) ^ (Real.log (5 / 3) / Real.log 2) = (3 / 5) ^ m := by
  rw [← Real.rpow_pow_comm (by norm_num), Real.log_div_log, one_div,
    Real.inv_rpow (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- **Hölder bounds with the gasket exponent.** Under the hypotheses of
`le_mul_dist_rpow_of_cell_bound`, a bound `d(x, y) ≤ C (3/5)^|w|` on the cells `F_w(S)` gives
`d(x, y) ≤ 2 C (4/√3)^β |x − y|^β` on `S`, with `β = log (5/3) / log 2`. -/
theorem le_mul_dist_rpow_log_div_log_of_cell_bound (hT : S ⊆ convexHull ℝ (range corner))
    (hV : vertexSet ⊆ S)
    (hcover : ∀ x ∈ S, ∀ m : ℕ, ∃ w : List (Fin 3), w.length = m ∧
      x ∈ sierpinskiIFS.wordMap w '' S)
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x y ≤ d x z + d z y)
    (hcell : ∀ w : List (Fin 3), ∀ x ∈ S, x ∈ sierpinskiIFS.wordMap w '' S →
      ∀ y ∈ S, y ∈ sierpinskiIFS.wordMap w '' S → d x y ≤ C * (3 / 5) ^ w.length)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    d x y ≤ 2 * C * (4 / √3) ^ (Real.log (5 / 3) / Real.log 2) *
      dist x y ^ (Real.log (5 / 3) / Real.log 2) := by
  have hβ : 0 ≤ Real.log (5 / 3) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  refine le_mul_dist_rpow_of_cell_bound hT hV hcover htri hβ (fun w x hx hxw y hy hyw ↦ ?_) hx hy
  rw [one_half_pow_rpow_log_div_log]
  exact hcell w x hx hxw y hy hyw

end Holder

end TauCeti.SierpinskiGasket
