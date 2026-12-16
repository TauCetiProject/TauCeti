/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Bottleneck
import Mathlib.Data.FunLike.Fintype

/-!
# Optimal matchings of finite diagrams and persistence beyond the error scale

Two persistence diagrams with finitely many points have finitely many matchings, so the infimum
defining their bottleneck distance is attained. For infinite diagrams it need not be: the costs of
the matchings may decrease to the distance without reaching it.

A matching of cost at most `η` matches every point whose distance to the diagonal exceeds `η`,
since an unmatched point is within the cost of the diagonal. For a bar with endpoints `b < d` this
distance is `(d - b) / 2`, so these are the bars of length greater than `2 η`, together with the
bars with an infinite endpoint if `η` is finite. When a diagram is known only up to a bottleneck
error `η`, its bars longer than `2 η` therefore correspond to bars of the true diagram, with both
endpoints within `η`.

## Main results

* `TauCeti.exists_cost_eq_bottleneckDist`: the bottleneck distance between finite diagrams is the
  cost of some matching.
* `TauCeti.Matching.exists_eq_some_of_cost_lt_diagDist_left`,
  `TauCeti.Matching.exists_eq_some_of_cost_lt_diagDist_right`: a matching matches every point
  whose distance to the diagonal exceeds its cost. No finiteness is needed.
* `TauCeti.exists_matching_of_bottleneckDist_le`: finite diagrams at bottleneck distance at most
  `η` have a matching of cost at most `η`, which matches every point farther than `η` from the
  diagonal to a point at distance at most `η`.

## References

* H. Edelsbrunner and J. Harer, *Computational Topology: An Introduction*, AMS 2010, §VIII.2,
  p. 216 (matchings and the bottleneck distance).
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

variable {D E : Diagram}

namespace Matching

/-- A matching matches every point of the first diagram whose distance to the diagonal exceeds the
cost of the matching. -/
theorem exists_eq_some_of_cost_lt_diagDist_left {M : Matching D E} {x : D.Pt}
    (h : M.cost < diagDist x.point) : ∃ y, M x = some y :=
  Option.ne_none_iff_exists'.1 fun hx ↦ (diagDist_le_cost_left hx).not_gt h

/-- A matching matches every point of the second diagram whose distance to the diagonal exceeds
the cost of the matching. -/
theorem exists_eq_some_of_cost_lt_diagDist_right {M : Matching D E} {y : E.Pt}
    (h : M.cost < diagDist y.point) : ∃ x, M x = some y := by
  obtain ⟨x, hx⟩ := exists_eq_some_of_cost_lt_diagDist_left (M := M.symm) (by rwa [cost_symm])
  exact ⟨x, (PEquiv.eq_some_iff M).1 hx⟩

end Matching

/-- The bottleneck distance between two diagrams with finitely many points is attained: it is the
cost of some matching. -/
theorem exists_cost_eq_bottleneckDist (D E : Diagram) [Finite D.Pt] [Finite E.Pt] :
    ∃ M : Matching D E, M.cost = bottleneckDist D E := by
  have : Finite (Matching D E) := FunLike.finite _
  have : Nonempty (Matching D E) := ⟨⊥⟩
  obtain ⟨M, hM⟩ := Finite.exists_min fun M : Matching D E ↦ M.cost
  exact ⟨M, le_antisymm (le_bottleneckDist_iff.2 hM) (bottleneckDist_le_cost M)⟩

/-- **Persistence beyond the error scale.** If two diagrams with finitely many points are at
bottleneck distance at most `η`, then some matching has cost at most `η`. It matches every point
whose distance to the diagonal exceeds `η`, that is every bar of length greater than `2 η`, to a
point of the other diagram at distance at most `η`. -/
theorem exists_matching_of_bottleneckDist_le [Finite D.Pt] [Finite E.Pt] {η : ℝ≥0∞}
    (h : bottleneckDist D E ≤ η) :
    ∃ M : Matching D E, M.cost ≤ η ∧
      (∀ y : E.Pt, η < diagDist y.point → ∃ x, M x = some y ∧ pointDist x.point y.point ≤ η) ∧
      ∀ x : D.Pt, η < diagDist x.point → ∃ y, M x = some y ∧ pointDist x.point y.point ≤ η := by
  obtain ⟨M, hM⟩ := exists_cost_eq_bottleneckDist D E
  have hη : M.cost ≤ η := hM.trans_le h
  refine ⟨M, hη, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Matching.exists_eq_some_of_cost_lt_diagDist_right (hη.trans_lt hy)
    exact ⟨x, hx, (Matching.pointDist_le_cost hx).trans hη⟩
  · obtain ⟨y, hy⟩ := Matching.exists_eq_some_of_cost_lt_diagDist_left (hη.trans_lt hx)
    exact ⟨y, hy, (Matching.pointDist_le_cost hy).trans hη⟩

end TauCeti
