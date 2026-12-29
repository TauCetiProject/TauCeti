/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Neighbors
import TauCeti.Analysis.SierpinskiGasket.Renormalisation

/-!
# Eliminating the new vertices of a level graph of the Sierpiński gasket

Let `s` be a real number, `s ≠ -2`, and let `f` be a function on the vertices of level `m + 1` of
the gasket. Suppose that at every new vertex `y`, one that is not of level `m`, and at a vertex `x`
of level `m`, the value of `f` is `s` times its mean over the neighbours. Then `(4 - 3 s) f(x)` is
`s²` times the mean of `f` over the neighbours of `x` in the coarser graph of level `m`
(`mul_card_neighbors_mul_eq_sq_mul_sum_neighbors`). So for `s ≠ 4/3` the value `f(x)` is
`s² / (4 - 3 s)` times that mean.

For `s = 1` the equations say that `f` is harmonic, and since `1² / (4 - 3) = 1`, a function that is
harmonic at level `m + 1` is harmonic at level `m`. For `|s| < 1` they are the first-step equations
for the generating function `x ↦ E_x s ^ τ` of a hitting time `τ` of the simple random walk, and the
function `s² / (4 - 3 s)` is the generating function of the time that the walk of level `1` needs to
cross the triangle.

On one cell with corner values `a₀, a₁, a₂` and values `b₀, b₁, b₂` at the midpoints of the opposite
sides, the equations at the midpoints are `4 b₀ = s (a₁ + a₂ + b₁ + b₂)` and its cyclic images. They
give `(4 + s) (2 - s) (b₁ + b₂) = s (2 + s) (a₁ + a₂) + 4 s a₀`, and `b₁ + b₂` is the part of the
sum over the neighbours of the corner with value `a₀` that lies in the cell. The sum of these
identities over the cells of level `m` with a corner at `x` is the elimination at `x`.

## Main results

* `TauCeti.SierpinskiGasket.mul_card_neighbors_mul_eq_sq_mul_sum_neighbors`: the elimination.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2, proof of Lemma 2.16.
-/

public section

noncomputable section

namespace TauCeti.SierpinskiGasket

/-- If `4 f(y) = s ∑ f(z)`, the sum over the four neighbours `z` of `y`, at every new vertex `y` of
level `m + 1`, then the sum of `f` over the neighbours at level `m + 1` of a vertex `x` of level `m`
is a combination of `f x` and of the sum over the neighbours of `x` at level `m`. -/
private theorem mul_sum_neighbors_succ_eq {s : ℝ} {m : ℕ} {f : Plane → ℝ}
    (hf : ∀ y ∈ vertices (m + 1), y ∉ vertices m → 4 * f y = s * ∑ z ∈ neighbors (m + 1) y, f z)
    {x : Plane} (hx : x ∈ vertices m) :
    (4 + s) * (2 - s) * ∑ y ∈ neighbors (m + 1) x, f y =
      s * (2 + s) * ∑ y ∈ neighbors m x, f y + 2 * s * (neighbors m x).card * f x := by
  classical
  have hmid (w : Fin m → Fin 3) (i : Fin 3) := hf _
    (wordMap_midpoint_mem_vertices_succ w i) (wordMap_midpoint_notMem_vertices w i)
  simp only [sum_neighbors_succ_wordMap_midpoint] at hmid
  have e : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
    decide
  -- All three terms are sums over the cells of level `m` with a corner at `x`.
  rw [card_neighbors_eq_two_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
    mul_right_comm _ _ (f x), mul_comm _ (Finset.card _ : ℝ), ← nsmul_eq_mul, ← Finset.sum_const,
    sum_neighbors_succ_eq_sum_wordMap_midpoint hx, sum_neighbors_eq_sum_wordMap m x,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpx := (Finset.mem_filter.1 hp).2
  have h₀ := hmid p.1 p.2
  have h₁ := hmid p.1 (p.2 + 1)
  have h₂ := hmid p.1 (p.2 + 2)
  simp only [(e p.2).1, (e p.2).2.1, (e p.2).2.2.1, (e p.2).2.2.2,
    midpoint_comm (corner (p.2 + 2)) (corner p.2), hpx] at h₀ h₁ h₂
  linear_combination 2 * (h₁ + h₂) + s * h₀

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
