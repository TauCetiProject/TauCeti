/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import TauCeti.Combinatorics.ElectricalNetwork.Basic
public import TauCeti.Combinatorics.Tiling.Rectangle.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# The Smith network of a rectangle tiling

In a finite tiling of a rectangle by rectangles, regard each tile as a wire between the
horizontal segments carrying its top and bottom sides. A segment consists of sides linked
by a chain of meetings at the same height. Contact at a single endpoint counts as a meeting.
The level drops by the tile's height from its top segment to its bottom segment.
Thus no tile joins a segment to itself, and `TauCeti.RectTiling.smithCond_self` shows
that the conductance from any segment to itself is zero.

Each wire has conductance equal to the tile's width divided by its height.
`TauCeti.RectTiling.smithNetwork` adds the conductances of parallel wires, so the bound in
`TauCeti.RectTiling.div_le_smithNetwork_cond` can be strict. For example, two unit squares
side by side give conductance two between their common top and bottom segments.
`TauCeti.RectTiling.edgeCond_smithNetwork` writes the conductance between two segments as a sum over
all tiles between them.
`TauCeti.RectTiling.smithNetwork_adj_topOf_bottomOf` shows that every tile gives an edge.
In a perfect squared rectangle no two wires are parallel, so every edge has conductance one
(`TauCeti.RectTiling.smithNetwork_cond_eq_one_of_adj`).

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, §1.1 and the remark on rectangulations
  on p. 315.
-/

public section

noncomputable section

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι) [Fintype ι]

/-- Total conductance of the tiles with top on `p` and bottom on `q`. -/
def downwardCond (p q : D.SmithVertex) : ℝ :=
  ∑ i with D.topOf i = p ∧ D.bottomOf i = q, D.aspectRatio i

/-- Downward conductance is the sum of the corresponding tile aspect ratios. -/
theorem downwardCond_def (p q : D.SmithVertex) :
    D.downwardCond p q = ∑ i with D.topOf i = p ∧ D.bottomOf i = q, D.aspectRatio i := (rfl)

/-- The tiles in a given direction contribute nonnegative conductance. -/
theorem downwardCond_nonneg (p q : D.SmithVertex) : 0 ≤ D.downwardCond p q := by
  rw [downwardCond_def]
  exact Finset.sum_nonneg fun i _ => (D.aspectRatio_pos i).le

/-- The downward conductance vanishes on the diagonal since each tile joins distinct segments. -/
@[simp] theorem downwardCond_self (p : D.SmithVertex) : D.downwardCond p p = 0 := by
  rw [downwardCond_def, Finset.filter_false_of_mem ?_, Finset.sum_empty]
  rintro i _ ⟨ht, hb⟩
  exact D.topOf_ne_bottomOf i (ht.trans hb.symm)

/-- The Smith conductance sums the contributions of tiles in both directions. -/
def smithCond (p q : D.SmithVertex) : ℝ := D.downwardCond p q + D.downwardCond q p

/-- The two orientations contribute additively to the Smith conductance. -/
theorem smithCond_def (p q : D.SmithVertex) :
    D.smithCond p q = D.downwardCond p q + D.downwardCond q p := (rfl)

/-- Exchanging the two segments preserves the Smith conductance. -/
theorem smithCond_comm (p q : D.SmithVertex) : D.smithCond p q = D.smithCond q p := by
  rw [smithCond_def, smithCond_def, add_comm]

/-- The Smith conductance between any two segments is nonnegative. -/
theorem smithCond_nonneg (p q : D.SmithVertex) : 0 ≤ D.smithCond p q := by
  rw [smithCond_def]
  exact add_nonneg (D.downwardCond_nonneg p q) (D.downwardCond_nonneg q p)

/-- The Smith network has no loops. -/
@[simp] theorem smithCond_self (p : D.SmithVertex) : D.smithCond p p = 0 := by
  simp [smithCond_def]

/-- The Smith network, with one wire per tile and parallel conductances added. -/
def smithNetwork : ElectricalNetwork D.SmithVertex where
  cond := D.smithCond
  symm := D.smithCond_comm
  nonneg := D.smithCond_nonneg

/-- The conductance of the Smith network between two segments. -/
@[simp] theorem smithNetwork_cond (p q : D.SmithVertex) :
    D.smithNetwork.cond p q = D.smithCond p q := (rfl)

/-- If the ratios of width to height of all tiles lie in an additive submonoid of `ℝ`, for instance
in the natural or the rational numbers, then so do the conductances of the Smith network. -/
theorem edgeCond_smithNetwork_mem {σ : Type*} [SetLike σ ℝ] [AddSubmonoidClass σ ℝ] {S : σ}
    (h : ∀ i, D.a i / D.b i ∈ S) (e : Sym2 D.SmithVertex) : D.smithNetwork.edgeCond e ∈ S := by
  induction e with | _ p q
  simp_rw [← aspectRatio_apply] at h
  rw [ElectricalNetwork.edgeCond_mk, smithNetwork_cond, smithCond_def, downwardCond_def,
    downwardCond_def]
  exact add_mem (sum_mem fun i _ => h i) (sum_mem fun i _ => h i)

/-- A tile contributes its aspect ratio to the conductance between its two segments. -/
theorem div_le_smithNetwork_cond (i : ι) :
    D.a i / D.b i ≤ D.smithNetwork.cond (D.topOf i) (D.bottomOf i) := by
  rw [← aspectRatio_apply, smithNetwork_cond, smithCond_def]
  refine le_add_of_le_of_nonneg ?_ (D.downwardCond_nonneg _ _)
  rw [downwardCond_def]
  exact Finset.single_le_sum (fun j _ => (D.aspectRatio_pos j).le) (by simp)

/-- The conductance of an unordered pair of segments is the total aspect ratio of the tiles between
them. -/
theorem edgeCond_smithNetwork (e : Sym2 D.SmithVertex) :
    D.smithNetwork.edgeCond e = ∑ i with s(D.topOf i, D.bottomOf i) = e, D.aspectRatio i := by
  classical
  induction e with | _ p q
  simp_rw [ElectricalNetwork.edgeCond_mk, smithNetwork_cond, smithCond_def, downwardCond_def,
    Sym2.eq_iff]
  rw [Finset.filter_or, Finset.sum_union]
  exact Finset.disjoint_filter.2 fun i _ h h' => D.topOf_ne_bottomOf i (h.1.trans h'.2.symm)

/-- Every tile gives an edge of the Smith network. Both orientations take priority
over `ElectricalNetwork.graph_adj` so that `simp` settles adjacency before expanding it. -/
@[simp high] theorem smithNetwork_adj_topOf_bottomOf (i : ι) :
    D.smithNetwork.graph.Adj (D.topOf i) (D.bottomOf i) := by
  refine D.smithNetwork.graph_adj.mpr ⟨D.topOf_ne_bottomOf i, ?_⟩
  refine lt_of_lt_of_le ?_ (D.div_le_smithNetwork_cond i)
  rw [← aspectRatio_apply]
  exact D.aspectRatio_pos i

/-- A tile's bottom segment is adjacent to its top segment. -/
@[simp high] theorem smithNetwork_adj_bottomOf_topOf (i : ι) :
    D.smithNetwork.graph.Adj (D.bottomOf i) (D.topOf i) :=
  (D.smithNetwork_adj_topOf_bottomOf i).symm

/-! ### Perfect squared rectangles -/

/-- At most one square of a perfect squared rectangle goes from one given segment down to
another. -/
private theorem downwardCond_eq_one_of_pos (hD : ∀ i, D.a i = D.b i)
    (hinj : Function.Injective D.a) {p q : D.SmithVertex} (h : 0 < D.downwardCond p q) :
    D.downwardCond p q = 1 ∧ D.level q < D.level p := by
  rw [downwardCond_def] at h ⊢
  obtain ⟨i, hi⟩ := Finset.nonempty_of_sum_ne_zero h.ne'
  obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hi
  refine ⟨?_, by simpa using D.b_pos i⟩
  rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => (hji ?_).elim, aspectRatio_apply, hD,
    div_self (D.b_pos i).ne']
  obtain ⟨-, ht, hb⟩ := Finset.mem_filter.1 hj
  exact D.eq_of_topOf_eq_of_bottomOf_eq hD hinj ht hb

/-- In a perfect squared rectangle, a tiling by squares of pairwise distinct sides, adjacent
segments are joined by exactly one square, so the conductance between them is `1`. -/
theorem smithNetwork_cond_eq_one_of_adj (hD : ∀ i, D.a i = D.b i)
    (hinj : Function.Injective D.a) {p q : D.SmithVertex} (h : D.smithNetwork.graph.Adj p q) :
    D.smithNetwork.cond p q = 1 := by
  have hpos := (D.smithNetwork.graph_adj.1 h).2
  have hp := D.downwardCond_eq_one_of_pos hD hinj (p := p) (q := q)
  have hq := D.downwardCond_eq_one_of_pos hD hinj (p := q) (q := p)
  have := D.downwardCond_nonneg p q
  have := D.downwardCond_nonneg q p
  rw [smithNetwork_cond, smithCond_def] at hpos ⊢
  grind

end RectTiling

end TauCeti
