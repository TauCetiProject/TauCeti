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

The equations at the midpoints are summed over these cells for two functions, where `4 g(y)` is the
sum of `f` over the neighbours of `y` at every new vertex `y`. The elimination is the case where `f`
is `s` times `g`. For one step of the walk, `g` is the mean of `f` after the step.

## Main results

* `TauCeti.SierpinskiGasket.four_mul_sum_wordMap_midpoint_eq` and
  `TauCeti.SierpinskiGasket.four_mul_sum_neighbors_succ_eq`: the sums of `g` over the midpoints
  opposite `x` and over the neighbours of `x`, in terms of sums of `f`.
* `TauCeti.SierpinskiGasket.mul_card_neighbors_mul_eq_sq_mul_sum_neighbors`: the elimination.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2, proof of Lemma 2.16.
-/

public section

noncomputable section

namespace TauCeti.SierpinskiGasket

section MidpointStep

variable {R : Type*} [CommSemiring R] {m : ℕ} {f g : Plane → R}

/-- The value of `g` at the midpoint of the side opposite the corner `F_w pᵢ` of a cell, where
`4 g(y) = ∑ f(z)`, the sum over the four neighbours `z` of `y`, at the new vertices `y`. -/
private theorem four_mul_apply_wordMap_midpoint
    (hg : ∀ y ∈ vertices (m + 1), y ∉ vertices m → 4 * g y = ∑ z ∈ neighbors (m + 1) y, f z)
    (w : Fin m → Fin 3) (i : Fin 3) :
    4 * g (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
        (f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2))) +
        (f (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner i) (corner (i + 2)))) +
        f (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner i) (corner (i + 1)))))) := by
  rw [hg _ (wordMap_midpoint_mem_vertices_succ w i) (wordMap_midpoint_notMem_vertices w i),
    sum_neighbors_succ_wordMap_midpoint, midpoint_comm (corner (i + 2)) (corner i)]

open Classical in
/-- **One step from the midpoints opposite a vertex.** Let `4 g(y) = ∑ f(z)`, the sum over the four
neighbours `z` of `y`, at every new vertex `y` of level `m + 1`, and let `x` be a vertex of level
`m`. Then four times the sum of `g` over the midpoints of the sides opposite `x`, in the cells of
level `m` with a corner at `x`, is the sum of `f` over the neighbours of `x` at the levels `m + 1`
and `m`. -/
theorem four_mul_sum_wordMap_midpoint_eq
    (hg : ∀ y ∈ vertices (m + 1), y ∉ vertices m → 4 * g y = ∑ z ∈ neighbors (m + 1) y, f z)
    {x : Plane} (hx : x ∈ vertices m) :
    4 * ∑ p : (Fin m → Fin 3) × Fin 3 with sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x,
        g (sierpinskiIFS.wordMap (List.ofFn p.1)
          (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2)))) =
      ∑ y ∈ neighbors (m + 1) x, f y + ∑ y ∈ neighbors m x, f y := by
  rw [sum_neighbors_succ_eq_sum_wordMap_midpoint hx, sum_neighbors_eq_sum_wordMap m x,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [four_mul_apply_wordMap_midpoint hg]
  ring

open Classical in
/-- **One step from the neighbours of a vertex.** Let `4 g(y) = ∑ f(z)`, the sum over the four
neighbours `z` of `y`, at every new vertex `y` of level `m + 1`, and let `x` be a vertex of level
`m`. Then four times the sum of `g` over the neighbours of `x` at level `m + 1` is given by `f x`
and by the sums of `f` over the neighbours of `x` at the levels `m + 1` and `m` and over the
midpoints of the sides opposite `x`, in the cells of level `m` with a corner at `x`. -/
theorem four_mul_sum_neighbors_succ_eq
    (hg : ∀ y ∈ vertices (m + 1), y ∉ vertices m → 4 * g y = ∑ z ∈ neighbors (m + 1) y, f z)
    {x : Plane} (hx : x ∈ vertices m) :
    4 * ∑ y ∈ neighbors (m + 1) x, g y =
      (neighbors m x).card * f x + ∑ y ∈ neighbors (m + 1) x, f y +
        2 * ∑ p : (Fin m → Fin 3) × Fin 3 with
            sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x,
          f (sierpinskiIFS.wordMap (List.ofFn p.1)
            (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2)))) +
        ∑ y ∈ neighbors m x, f y := by
  have e : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
    decide
  -- All terms are sums over the cells of level `m` with a corner at `x`.
  rw [card_neighbors_eq_two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← nsmul_eq_mul,
    ← Finset.sum_const]
  simp only [sum_neighbors_succ_eq_sum_wordMap_midpoint hx, sum_neighbors_eq_sum_wordMap m x,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h₁ := four_mul_apply_wordMap_midpoint hg p.1 (p.2 + 2)
  have h₂ := four_mul_apply_wordMap_midpoint hg p.1 (p.2 + 1)
  simp only [(e p.2).1, (e p.2).2.1, (e p.2).2.2.1, (e p.2).2.2.2, (Finset.mem_filter.1 hp).2,
    midpoint_comm _ (corner p.2), midpoint_comm (corner (p.2 + 2)) (corner (p.2 + 1))] at h₁ h₂
  rw [mul_add, h₁, h₂]
  ring

end MidpointStep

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
  have hg : ∀ y ∈ vertices (m + 1), y ∉ vertices m →
      4 * f y = ∑ z ∈ neighbors (m + 1) y, s * f z := by simpa only [Finset.mul_sum] using hf
  have h₀ := four_mul_sum_wordMap_midpoint_eq hg hx
  have h₁ := four_mul_sum_neighbors_succ_eq hg hx
  simp only [← Finset.mul_sum] at h₀ h₁
  refine mul_left_cancel₀ (a := 2 + s) (fun h0 ↦ hs (by linarith)) ?_
  linear_combination (4 + s) * (2 - s) * hfx + s * (2 * h₁ + s * h₀)

end TauCeti.SierpinskiGasket
