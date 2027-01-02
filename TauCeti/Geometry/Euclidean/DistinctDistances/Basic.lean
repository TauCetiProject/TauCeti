/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Topology.MetricSpace.DistinctDistances
import Mathlib.Geometry.Euclidean.Basic

/-!
# A lower bound of square-root order for distinct distances in the plane

A finite set of `N` points of a Euclidean plane determines at least about `√(N / 2)` distinct
distances: `N - 2 ≤ 2 * D ^ 2`, where `D` is the number of distances between distinct points.

Fix two distinct points `p` and `q` of the set. Every other point lies on a circle around `p`
and a circle around `q` whose radii are distances of the set, and two circles with distinct
centres meet in at most two points.

The order of growth is that of Erdős's lower bound, with a smaller constant. Erdős takes for the
centre one vertex of the convex hull of the set and proves `√(N - 3 / 4) - 1 / 2 ≤ D` for `N ≥ 1`,
that is, `N - 1 ≤ D * (D + 1)`. This sharper bound is not proved here.

The plane is any Euclidean affine space whose space of translations has dimension `2`, such as
`EuclideanSpace ℝ (Fin 2)` (by `finrank_euclideanSpace_fin`).

## Main results

* `Finset.card_sub_two_le_two_mul_card_distinctDistances_sq`: the bound `N - 2 ≤ 2 * D ^ 2`.

## References

* P. Erdős, *On sets of distances of `n` points*, Amer. Math. Monthly 53 (1946), 248–250, Theorem 1,
  for the sharper bound.
* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  arXiv:1011.4105, introduction.
-/

public section

open Module

namespace Finset

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace E]
  [NormedAddTorsor V E]

/-- **A lower bound of square-root order for distinct distances.** A set of `N` points of a
Euclidean plane with `D` distinct distances satisfies `N - 2 ≤ 2 * D ^ 2`. The bound of Erdős has
the same order of growth and a better constant. -/
theorem card_sub_two_le_two_mul_card_distinctDistances_sq (hd : finrank ℝ V = 2)
    (P : Finset E) : P.card - 2 ≤ 2 * P.distinctDistances.card ^ 2 := by
  classical
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  rcases le_or_gt P.card 1 with hP | hP
  · omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hP
  -- Every point other than `p` and `q` is sent to its distances from `p` and from `q`.
  let f : E → ℝ × ℝ := fun x ↦ (dist x p, dist x q)
  have hmaps : ∀ x ∈ (P.erase p).erase q,
      f x ∈ P.distinctDistances ×ˢ P.distinctDistances := by
    intro x hx
    simp only [mem_erase] at hx
    exact mem_product.2 ⟨dist_mem_distinctDistances hx.2.2 hp hx.2.1,
      dist_mem_distinctDistances hx.2.2 hq hx.1⟩
  -- Two circles with distinct centres `p` and `q` meet in at most two points.
  have hfiber : ∀ r ∈ P.distinctDistances ×ˢ P.distinctDistances,
      #{x ∈ (P.erase p).erase q | f x = r} ≤ 2 := by
    intro r _
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 h
    simp only [mem_filter, f, Prod.ext_iff] at ha hb hc
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hpq hab ha.2.1 hb.2.1
      hc.2.1 ha.2.2 hb.2.2 hc.2.2 with rfl | rfl
    · exact hac rfl
    · exact hbc rfl
  have hcard : ((P.erase p).erase q).card = P.card - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hpq.symm, hq⟩), card_erase_of_mem hp]
    omega
  rw [← hcard, sq, ← card_product]
  exact card_le_mul_card_image_of_maps_to hmaps 2 hfiber

end Finset
