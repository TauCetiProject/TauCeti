/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Bounded overlap of star-shaped sets containing balls

Let `E` be a real seminormed space of finite dimension `n`, and let `K i`, for `i` in a finite set
`s`, be sets with pairwise disjoint interiors, all star-convex with respect to a common point `x`.
Suppose that `K i` contains a ball `ball (c i) (r i)` with `r i > 0` whose centre is not too far
from `x` compared with its radius: `dist x (c i) ≤ R * r i`. Then there are at most `(1 + R) ^ n`
such sets (`TauCeti.card_le_of_starConvex_of_pairwiseDisjoint_interior`).

This is the bounded overlap property of shape-regular meshes. A closed simplex `K` of diameter
`h_K` containing `x` is convex and contains its inscribed ball, of radius `ρ_K / 2`, and the
incentre lies in `K`, so `dist x (c i) ≤ h_K`. If `h_K ≤ σ ρ_K`, the bound applies with `R = 2σ`:
a point lies in at most `(1 + 2σ) ^ n` cells of a mesh whose cells have pairwise disjoint open
simplices. The constant depends only on the dimension and the shape-regularity parameter. Such
counts turn local estimates on the patches of cells meeting a cell into global ones.

The proof is a packing argument. Let `m` be the smallest of the radii. The homothety with centre
`x` and ratio `m / r i` maps `ball (c i) (r i)` to a ball of radius `m` lying in the interior of
`K i` (`StarConvex.ball_add_smul_sub_subset`), and its centre lies within `R * m` of `x`. These
balls of a common radius `m` are pairwise disjoint, so their centres are `2 * m`-separated points
of `closedBall x (R * m)`. The volumetric packing bound
`TauCeti.card_le_of_le_dist_of_subset_closedBall` then gives at most `(1 + R) ^ n` of them.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Remark 11.5 (bounded number of cells of a shape-regular mesh containing a point, by a
  solid-angle argument).
-/

public section

open Metric Module Set

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bounded overlap.** In a real seminormed space of finite dimension `n`, let the sets `K i`,
`i ∈ s`, have pairwise disjoint interiors and be star-convex with respect to a common point `x`.
If each `K i` contains a ball `ball (c i) (r i)` with `r i > 0` and `dist x (c i) ≤ R * r i`, for
some `R ≥ 0`, then `s` has at most `(1 + R) ^ n` elements. -/
theorem card_le_of_starConvex_of_pairwiseDisjoint_interior {ι : Type*} {s : Finset ι}
    {K : ι → Set E} {x : E} {c : ι → E} {r : ι → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hK : ∀ i ∈ s, StarConvex ℝ x (K i)) (hr : ∀ i ∈ s, 0 < r i)
    (hball : ∀ i ∈ s, ball (c i) (r i) ⊆ K i) (hdist : ∀ i ∈ s, dist x (c i) ≤ R * r i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ interior (K i)) :
    (s.card : ℝ) ≤ (1 + R) ^ finrank ℝ E := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using pow_nonneg (by linarith) _
  -- Shrink every ball towards `x` to the smallest radius `m`.
  set m := s.inf' hs r
  have hm : 0 < m := (Finset.lt_inf'_iff hs).2 hr
  let y : ι → E := fun i ↦ x + (m / r i) • (c i - x)
  have hyK (i : ι) (hi : i ∈ s) : ball (y i) m ⊆ interior (K i) := by
    have h := (hK i hi).ball_add_smul_sub_subset (hball i hi) (div_nonneg hm.le (hr i hi).le)
      ((div_le_one (hr i hi)).2 (Finset.inf'_le r hi))
    rw [div_mul_cancel₀ m (hr i hi).ne'] at h
    exact isOpen_ball.subset_interior_iff.2 h
  -- The shrunken balls are disjoint, so their centres are `2 * m`-separated.
  have hsep (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
      2 * m ≤ dist (y i) (y j) := by
    have h := ((hdisj hi hj hij).mono (hyK i hi) (hyK j hj))
    rw [disjoint_ball_ball_iff hm hm] at h
    linarith
  have hinj : InjOn y s := fun i hi j hj hij ↦ by
    by_contra hne
    have h := hsep i hi j hj hne
    rw [hij, dist_self] at h
    linarith
  -- The centres lie within `R * m` of `x`.
  have hyx (i : ι) (hi : i ∈ s) : y i ∈ closedBall x (R * m) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hm.le (hr i hi).le), ← dist_eq_norm, dist_comm]
    calc m / r i * dist x (c i) ≤ m / r i * (R * r i) :=
          mul_le_mul_of_nonneg_left (hdist i hi) (div_nonneg hm.le (hr i hi).le)
      _ = R * m := by field_simp [(hr i hi).ne']
  have h := card_le_of_le_dist_of_subset_closedBall (x := x) (s := s.image y) (δ := 2 * m)
    (mul_nonneg hR hm.le) (by positivity) (fun a ha b hb hab ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      exact hsep i hi j hj fun h ↦ hab (h ▸ rfl))
    (by
      rw [Finset.coe_image]
      rintro _ ⟨i, hi, rfl⟩
      exact hyx i hi)
  rw [Finset.card_image_of_injOn hinj] at h
  convert h using 3
  field_simp

end TauCeti
