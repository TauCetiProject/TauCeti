/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.ClosingSide
public import TauCeti.Analysis.Complex.PlaneSeparation.Segment

/-!
# Separating nonconvex Schwarz--Christoffel sides from the closing sides

The total turning exponent `-2` puts the first finite vertex, the last finite vertex, and the
vertex at infinity on one horizontal line. If every intermediate vertex lies strictly above this
line, a bounded polygon side can meet either closing side only at their common finite endpoint.
This condition allows reentrant corners: the bounded sides need not have monotone directions.

Together with a check that nonadjacent bounded sides do not meet, this gives a finite geometric
criterion for simplicity of the compactified boundary and hence for the primitive to map the
upper half-plane bijectively onto the complementary component containing its base-point image.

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

private theorem positive_dimension_of_turning_sum (a e : Fin (n + 2) → ℝ)
    (h0 : -1 < ∑ i with a i = a 0, e i)
    (hlast : -1 < ∑ i with a i = a (Fin.last (n + 1)), e i) (hsum : ∑ k, e k = -2) : 0 < n := by
  by_contra h
  obtain rfl : n = 0 := by omega
  have hs : e 0 + e 1 = -2 := by simpa [Fin.sum_univ_two] using hsum
  rw [Finset.sum_filter, Fin.sum_univ_two] at h0 hlast
  -- If the two prevertices coincide, then either fibre carries the whole exponent sum.
  rcases eq_or_ne (a 0) (a 1) with h01 | h01
  · simp [← h01] at h0
    linarith
  · simp [h01, h01.symm] at h0 hlast
    linarith

/-- If all intermediate vertices are strictly above the horizontal closing line, a bounded
side meets the left closing side only at the first finite vertex. The prevertices may coincide,
and only the total exponents at the first and last prevertex have to be greater than `-1`. -/
theorem schwarzChristoffelPolygon_bounded_edgeSet_last_eq_first_vertex_of_heights
    (a e : Fin (n + 2) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a)
    (h0 : -1 < ∑ i with a i = a 0, e i)
    (hlast : -1 < ∑ i with a i = a (Fin.last (n + 1)), e i) (hsum : ∑ k, e k = -2)
    (hheight : ∀ k : Fin (n + 2), k ≠ 0 → k ≠ Fin.last (n + 1) →
      (schwarzChristoffelVertex a e z₀ 0).im < (schwarzChristoffelVertex a e z₀ k).im)
    (i : Fin (n + 1)) (z : ℂ)
    (hzi : z ∈ (schwarzChristoffelPolygon a e z₀).edgeSet ℝ i.castSucc.castSucc)
    (hzleft : z ∈ (schwarzChristoffelPolygon a e z₀).edgeSet ℝ (Fin.last (n + 2))) :
    z = schwarzChristoffelVertex a e z₀ 0 := by
  let V := schwarzChristoffelVertex a e z₀
  let Vinf := schwarzChristoffelVertexAtInfinity a e z₀
  have hn : 0 < n := positive_dimension_of_turning_sum a e h0 hlast hsum
  obtain ⟨hr, hl⟩ :=
    schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero a e z₀ ha h0 hlast hsum
  have hline : ((1 : ℂ) * (V 0 - Vinf)).im = 0 := by
    simp [V, Vinf, Complex.sub_im, (Complex.lt_def.mp hl).2]
  have hlast_line : ((1 : ℂ) * (V (Fin.last (n + 1)) - Vinf)).im = 0 := by
    simp [V, Vinf, Complex.sub_im, (Complex.lt_def.mp hr).2]
  have hheight' : ∀ k : Fin (n + 2), k ≠ 0 → k ≠ Fin.last (n + 1) →
      0 < ((1 : ℂ) * (V k - Vinf)).im := by
    intro k hk0 hklast
    simpa [V, Vinf, Complex.sub_im, (Complex.lt_def.mp hl).2] using
      hheight k hk0 hklast
  rw [schwarzChristoffelPolygon_edgeSet_castSucc_castSucc] at hzi
  rw [schwarzChristoffelPolygon_edgeSet_last] at hzleft
  obtain hleft | hright :=
    eq_endpoint_of_mem_segment_of_polyline_edge_of_im_mul_sub_pos
      1 Vinf (V 0) V hn hline hline hlast_line
      hheight' i z hzleft hzi
  · simpa [V] using hleft
  · have hzge := (segment_subset_Icc hl.le hzleft).1
    exact ((not_le_of_gt hr) (by simpa [V, Vinf, hright] using hzge)).elim

/-- If all intermediate vertices are strictly above the horizontal closing line, a bounded
side meets the right closing side only at the last finite vertex. The prevertices may coincide,
and only the total exponents at the first and last prevertex have to be greater than `-1`. -/
theorem schwarzChristoffelPolygon_bounded_edgeSet_last_prevertex_eq_last_vertex_of_heights
    (a e : Fin (n + 2) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a)
    (h0 : -1 < ∑ i with a i = a 0, e i)
    (hlast : -1 < ∑ i with a i = a (Fin.last (n + 1)), e i) (hsum : ∑ k, e k = -2)
    (hheight : ∀ k : Fin (n + 2), k ≠ 0 → k ≠ Fin.last (n + 1) →
      (schwarzChristoffelVertex a e z₀ 0).im < (schwarzChristoffelVertex a e z₀ k).im)
    (i : Fin (n + 1)) (z : ℂ)
    (hzi : z ∈ (schwarzChristoffelPolygon a e z₀).edgeSet ℝ i.castSucc.castSucc)
    (hzright : z ∈ (schwarzChristoffelPolygon a e z₀).edgeSet ℝ
      (Fin.last (n + 1)).castSucc) :
    z = schwarzChristoffelVertex a e z₀ (Fin.last (n + 1)) := by
  let V := schwarzChristoffelVertex a e z₀
  let Vinf := schwarzChristoffelVertexAtInfinity a e z₀
  have hn : 0 < n := positive_dimension_of_turning_sum a e h0 hlast hsum
  obtain ⟨hr, hl⟩ :=
    schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero a e z₀ ha h0 hlast hsum
  have hbase : (V (Fin.last (n + 1))).im = (V 0).im :=
    (Complex.lt_def.mp hr).2.trans (Complex.lt_def.mp hl).2
  have hline : ((1 : ℂ) * (Vinf - V (Fin.last (n + 1)))).im = 0 := by
    simp [V, Vinf, Complex.sub_im, (Complex.lt_def.mp hr).2]
  have hfirst : ((1 : ℂ) * (V 0 - V (Fin.last (n + 1)))).im = 0 := by
    simp [Complex.sub_im, hbase]
  have hlast_line : ((1 : ℂ) * (V (Fin.last (n + 1)) -
      V (Fin.last (n + 1)))).im = 0 := by simp
  have hheight' : ∀ k : Fin (n + 2), k ≠ 0 → k ≠ Fin.last (n + 1) →
      0 < ((1 : ℂ) * (V k - V (Fin.last (n + 1)))).im := by
    intro k hk0 hklast
    simpa [V, Complex.sub_im, hbase] using hheight k hk0 hklast
  rw [schwarzChristoffelPolygon_edgeSet_castSucc_castSucc] at hzi
  rw [schwarzChristoffelPolygon_edgeSet_last_prevertex] at hzright
  obtain hleft | hright :=
    eq_endpoint_of_mem_segment_of_polyline_edge_of_im_mul_sub_pos
      1 (V (Fin.last (n + 1))) Vinf V hn
      hline hfirst hlast_line hheight' i z hzright hzi
  · have hzle := (segment_subset_Icc hr.le hzright).2
    exact ((not_le_of_gt hl) (by simpa [V, Vinf, hleft] using hzle)).elim
  · simpa [V] using hright

end TauCeti
