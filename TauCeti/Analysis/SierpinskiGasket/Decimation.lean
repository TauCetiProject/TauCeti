/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Neighbors

/-!
# Eliminating the new vertices of a level graph of the Sierpiński gasket

Let `s` be a real number and let `f` be a function on the vertices of level `m + 1` of the gasket.
Suppose that at every new vertex `y`, one that is not of level `m`, and at a vertex `x` of level
`m`, the value of `f` is `s` times its mean over the neighbours. Then at `x` it is also
`s² / (4 - 3 s)` times the mean of `f` over the neighbours of `x` in the coarser graph of level `m`
(`mul_card_neighbors_mul_eq_sq_mul_sum_neighbors`, in a form free of division).

For `s = 1` the equations say that `f` is harmonic, and since `1² / (4 - 3) = 1`, a function that is
harmonic at level `m + 1` is harmonic at level `m`. For `|s| < 1` they are the first-step equations
for the generating function `x ↦ E_x s ^ τ` of a hitting time `τ` of the simple random walk, and the
function `s² / (4 - 3 s)` is the generating function of the time that the walk of level `1` needs to
cross the triangle.

On one cell with corner values `a₀, a₁, a₂` and values `b₀, b₁, b₂` at the midpoints of the opposite
sides, the equations at the midpoints are `4 b₀ = s (a₁ + a₂ + b₁ + b₂)` and its cyclic images. They
give `(4 + s) (2 - s) (b₁ + b₂) = s (2 + s) (a₁ + a₂) + 4 s a₀`, and `b₁ + b₂` is the part of the
sum over the neighbours of the corner with value `a₀` that lies in the cell. The general case
follows by induction on the level, since the graph of level `m + 1` consists of three copies of the
graph of level `m`.

## Main results

* `TauCeti.SierpinskiGasket.mul_card_neighbors_mul_eq_sq_mul_sum_neighbors`: the elimination.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2, proof of Lemma 2.16.
-/

public section

noncomputable section

open Set

namespace TauCeti.SierpinskiGasket

/-- A cell map takes a new vertex of level `m + 1` to a new vertex of level `m + 2`. -/
private theorem cellMap_notMem_vertices_succ {m : ℕ} (i : Fin 3) {y : Plane}
    (hy : y ∈ vertices (m + 1)) (hy' : y ∉ vertices m) : cellMap i y ∉ vertices (m + 1) := by
  intro h
  obtain ⟨j, a, ha, haj⟩ := mem_vertices_succ.1 h
  rcases eq_or_ne i j with rfl | hij
  · exact hy' (cellMap_injective i haj ▸ ha)
  · obtain ⟨rfl, -⟩ := (cellMap_eq_cellMap_iff hij (mem_convexHull_of_mem_vertices hy)
      (mem_convexHull_of_mem_vertices ha)).1 haj.symm
    exact hy' (corner_mem_vertices m j)

/-- A cell map takes a vertex other than its own fixed corner to a point that is not a corner. -/
private theorem cellMap_notMem_vertices_zero {m : ℕ} {i : Fin 3} {a : Plane}
    (ha : a ∈ vertices m) (hai : a ≠ corner i) : cellMap i a ∉ vertices 0 := by
  intro h
  obtain ⟨c, hc⟩ := mem_vertices_zero.1 h
  rw [← (isFixedPt_cellMap c).eq] at hc
  rcases eq_or_ne c i with rfl | hci
  · exact hai (cellMap_injective c hc).symm
  · exact hci (corner_injective ((cellMap_eq_cellMap_iff hci
      (subset_convexHull ℝ _ (mem_range_self c)) (mem_convexHull_of_mem_vertices ha)).1 hc).1)

private theorem sum_neighbors_zero_corner (f : Plane → ℝ) (i : Fin 3) :
    ∑ y ∈ neighbors 0 (corner i), f y = f (corner (i + 1)) + f (corner (i + 2)) := by
  classical
  rw [neighbors_zero_corner, Finset.sum_pair (corner_injective.ne (by simp))]

private theorem sum_neighbors_succ_corner (f : Plane → ℝ) (m : ℕ) (i : Fin 3) :
    ∑ y ∈ neighbors (m + 1) (corner i), f y =
      ∑ y ∈ neighbors m (corner i), f (cellMap i y) := by
  classical
  rw [neighbors_succ_corner, Finset.sum_image (cellMap_injective i).injOn]

private theorem sum_neighbors_succ_cellMap_corner (f : Plane → ℝ) (m : ℕ) {i k : Fin 3}
    (hik : i ≠ k) :
    ∑ y ∈ neighbors (m + 1) (cellMap i (corner k)), f y =
      ∑ y ∈ neighbors m (corner k), f (cellMap i y) +
        ∑ y ∈ neighbors m (corner i), f (cellMap k y) := by
  classical
  rw [neighbors_succ_cellMap_corner, Finset.sum_union (disjoint_image_neighbors_corner m hik),
    Finset.sum_image (cellMap_injective i).injOn, Finset.sum_image (cellMap_injective k).injOn]

private theorem sum_neighbors_succ_cellMap (f : Plane → ℝ) {m : ℕ} (i : Fin 3) {a : Plane}
    (ha : a ∈ vertices m) (ha₀ : a ∉ vertices 0) :
    ∑ y ∈ neighbors (m + 1) (cellMap i a), f y = ∑ y ∈ neighbors m a, f (cellMap i y) := by
  classical
  rw [neighbors_succ_cellMap i (mem_convexHull_of_mem_vertices ha) fun j _ hj ↦ ha₀ (by simp [hj]),
    Finset.sum_image (cellMap_injective i).injOn]

/-- The elimination at level `0`, for the two neighbours at level `1` of a corner. -/
private theorem sum_neighbors_one_corner {s : ℝ} {f : Plane → ℝ}
    (hf : ∀ y ∈ vertices 1, y ∉ vertices 0 → 4 * f y = s * ∑ z ∈ neighbors 1 y, f z)
    (i : Fin 3) :
    (4 + s) * (2 - s) * ∑ y ∈ neighbors 1 (corner i), f y =
      s * (2 + s) * ∑ y ∈ neighbors 0 (corner i), f y + 4 * s * f (corner i) := by
  -- The first-step equation at the junction point `Fⱼ pₖ`.
  have h {j k : Fin 3} (hjk : j ≠ k) := hf (cellMap j (corner k))
    (cellMap_mem_vertices_succ j (corner_mem_vertices 0 k))
    (cellMap_notMem_vertices_zero (corner_mem_vertices 0 k) (corner_injective.ne hjk.symm))
  have hfix (j : Fin 3) : cellMap j (corner j) = corner j := (isFixedPt_cellMap j).eq
  have h01 := h (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := h (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := h (show (1 : Fin 3) ≠ 2 by decide)
  rw [sum_neighbors_succ_cellMap_corner f 0 (by decide)] at h01 h02 h12
  simp only [sum_neighbors_zero_corner, Fin.reduceAdd, cellMap_corner_comm 1 0,
    cellMap_corner_comm 2 0, cellMap_corner_comm 2 1, hfix, zero_add] at h01 h02 h12
  rw [sum_neighbors_succ_corner, sum_neighbors_zero_corner, sum_neighbors_zero_corner]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, cellMap_corner_comm 1 0,
      cellMap_corner_comm 2 0, cellMap_corner_comm 2 1, zero_add]
  · linear_combination 2 * (h01 + h02) + s * h12
  · linear_combination 2 * (h01 + h12) + s * h02
  · linear_combination 2 * (h02 + h12) + s * h01

/-- If `4 f(y) = s ∑ f(z)`, the sum over the four neighbours `z` of `y`, at every new vertex `y` of
level `m + 1`, then the sum of `f` over the neighbours at level `m + 1` of a vertex `x` of level `m`
is a combination of `f x` and of the sum over the neighbours of `x` at level `m`. -/
private theorem mul_sum_neighbors_succ_eq {s : ℝ} {m : ℕ} {f : Plane → ℝ}
    (hf : ∀ y ∈ vertices (m + 1), y ∉ vertices m → 4 * f y = s * ∑ z ∈ neighbors (m + 1) y, f z)
    {x : Plane} (hx : x ∈ vertices m) :
    (4 + s) * (2 - s) * ∑ y ∈ neighbors (m + 1) x, f y =
      s * (2 + s) * ∑ y ∈ neighbors m x, f y + 2 * s * (neighbors m x).card * f x := by
  induction m generalizing f x with
  | zero =>
    obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx
    rw [sum_neighbors_one_corner hf, card_neighbors_corner]
    push_cast
    ring
  | succ m ih =>
    -- The hypothesis passes to `f ∘ Fᵢ`: a new vertex is not a corner, so lies in one copy only.
    have hf' (i : Fin 3) (y : Plane) (hy : y ∈ vertices (m + 1)) (hy' : y ∉ vertices m) :
        4 * f (cellMap i y) = s * ∑ z ∈ neighbors (m + 1) y, f (cellMap i z) := by
      rw [hf _ (cellMap_mem_vertices_succ i hy) (cellMap_notMem_vertices_succ i hy hy'),
        sum_neighbors_succ_cellMap f i hy fun h ↦ hy' (monotone_vertices (Nat.zero_le m) h)]
    obtain ⟨i, a, ha, rfl⟩ := mem_vertices_succ.1 hx
    by_cases ha₀ : a ∈ vertices 0
    · obtain ⟨k, rfl⟩ := mem_vertices_zero.1 ha₀
      rcases eq_or_ne i k with rfl | hik
      · rw [(isFixedPt_cellMap i).eq, sum_neighbors_succ_corner f (m + 1),
          sum_neighbors_succ_corner f m]
        have h := ih (hf' i) ha
        rw [(isFixedPt_cellMap i).eq] at h
        rw [h, card_neighbors_corner, card_neighbors_corner]
      · rw [sum_neighbors_succ_cellMap_corner f _ hik, sum_neighbors_succ_cellMap_corner f _ hik,
          card_neighbors_of_notMem_vertices_zero hx
            (cellMap_notMem_vertices_zero ha (corner_injective.ne hik.symm))]
        have hi := ih (hf' i) (corner_mem_vertices m k)
        have hk := ih (hf' k) (corner_mem_vertices m i)
        rw [card_neighbors_corner] at hi hk
        rw [cellMap_corner_comm k i] at hk
        push_cast at hi hk ⊢
        linear_combination hi + hk
    · have hc := cellMap_notMem_vertices_zero (i := i) ha fun h ↦ ha₀ (by simp [h])
      rw [sum_neighbors_succ_cellMap f i ha ha₀,
        sum_neighbors_succ_cellMap f i (monotone_vertices m.le_succ ha) ha₀, ih (hf' i) ha,
        card_neighbors_of_notMem_vertices_zero hx hc, card_neighbors_of_notMem_vertices_zero ha ha₀]

/-- **Eliminating the new vertices.** Let `s ≠ -2`, and let `f` satisfy `4 f(y) = s ∑ f(z)`, the
sum over the four neighbours `z` of `y` at level `m + 1`, at every vertex `y` of level `m + 1` that
is not of level `m`. Let `x` be a vertex of level `m`, with `d` neighbours. If `d f(x)` is `s` times
the sum of `f` over the neighbours of `x` at level `m + 1`, then `(4 - 3 s) d f(x)` is `s²` times
the sum of `f` over the neighbours of `x` at level `m`. -/
theorem mul_card_neighbors_mul_eq_sq_mul_sum_neighbors {s : ℝ} (hs : s ≠ -2) {m : ℕ}
    {f : Plane → ℝ}
    (hf : ∀ y ∈ vertices (m + 1), y ∉ vertices m → 4 * f y = s * ∑ z ∈ neighbors (m + 1) y, f z)
    {x : Plane} (hx : x ∈ vertices m)
    (hfx : (neighbors m x).card * f x = s * ∑ y ∈ neighbors (m + 1) x, f y) :
    (4 - 3 * s) * ((neighbors m x).card * f x) = s ^ 2 * ∑ y ∈ neighbors m x, f y := by
  have h := mul_sum_neighbors_succ_eq hf hx
  refine mul_left_cancel₀ (a := 2 + s) (fun h0 ↦ hs (by linarith)) ?_
  linear_combination (4 + s) * (2 - s) * hfx + s * h

end TauCeti.SierpinskiGasket
