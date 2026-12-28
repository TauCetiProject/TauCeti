/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.EdgeIntersection.Criterion
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.ClosingVertexSeparation
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Closing-side separation from vertex heights

For a Schwarz--Christoffel polygon with possibly reentrant corners, strict height of every
intermediate vertex above the horizontal closing line keeps the bounded sides away from
both closing sides except at their prescribed endpoints. Together with a bounded-side
intersection check, this proves simplicity of the compactified boundary. The height
condition is finite and geometric, so it can be checked independently of the analytic
construction of the vertices.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 6, Section 2.
* T. Driscoll and L. Trefethen, *Schwarz--Christoffel Mapping*, Ch. 2.
-/

public section

noncomputable section

open Complex Set UpperHalfPlane
open scoped ComplexOrder

namespace TauCeti

variable {n : ℕ}

/-- A bounded-side intersection check and strict interior vertex heights make the
compactified Schwarz--Christoffel boundary simple, including for reentrant corners. -/
theorem schwarzChristoffelCompactifiedBoundary_injective_of_bounded_intersections_of_vertex_heights
    (a e : Fin (n + 3) → ℝ) (z₀ : UpperHalfPlane) (ha : StrictMono a)
    (he : ∀ k, -1 < e k) (hsum : ∑ k, e k = -2)
    (hheight : ∀ k : Fin (n + 3), k ≠ 0 → k ≠ Fin.last (n + 2) →
      (schwarzChristoffelVertex a e z₀ 0).im < (schwarzChristoffelVertex a e z₀ k).im)
    (hbounded : ∀ (i j : Fin (n + 2)), i < j →
      ∀ z ∈ (schwarzChristoffelPolygon a e z₀).edgeSet ℝ i.castSucc.castSucc,
        z ∈ (schwarzChristoffelPolygon a e z₀).edgeSet ℝ j.castSucc.castSucc →
          j.val = i.val + 1 ∧ z = schwarzChristoffelVertex a e z₀ i.succ) :
    Function.Injective (schwarzChristoffelCompactifiedBoundary a e z₀) := by
  have hfinite := lt_sum_filter_eq_apply_of_injective ha.injective he
  exact schwarzChristoffelCompactifiedBoundary_injective_of_edge_intersections
    a e z₀ ha hfinite hsum hbounded
    (schwarzChristoffelPolygon_bounded_edgeSet_last_eq_first_vertex_of_heights a e z₀ ha.monotone
      (hfinite _) (hfinite _) hsum hheight)
    (schwarzChristoffelPolygon_bounded_edgeSet_last_prevertex_eq_last_vertex_of_heights a e z₀
      ha.monotone (hfinite _) (hfinite _) hsum hheight)

end TauCeti
