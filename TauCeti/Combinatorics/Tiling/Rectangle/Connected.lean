/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Rectangle.Poles
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork

/-!
# Connectivity of the Smith network

The Smith network of a finite rectangle tiling is connected. Every segment above the bottom
edge carries the top side of some tile (`TauCeti.RectTiling.exists_topOf_eq_of_level_pos`).
That tile is a wire down to its bottom segment, whose level is lower by the tile's height.
Since there are finitely many segments, repeating this step reaches level `0`. The only segment
there is the bottom edge (`TauCeti.RectTiling.level_eq_zero_iff`). So every segment is joined
to the bottom edge.

Connectivity is what makes the effective resistance and the voltages of the Smith network
between its two poles meaningful.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, (1.13), p. 314.
-/

public section

noncomputable section

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι) [Fintype ι]

/-- Every segment is joined in the Smith network to the bottom segment of any tile touching the
bottom edge of the rectangle. -/
theorem smithNetwork_reachable_bottomOf {j₀ : ι} (hj₀ : D.y j₀ = 0) (p : D.SmithVertex) :
    D.smithNetwork.graph.Reachable p (D.bottomOf j₀) := by
  -- Strong induction on the level, which takes finitely many values.
  induction p using
    (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) D.level)).induction with | _ p ih
  rcases (D.level_nonneg p).lt_or_eq with hp | hp
  · obtain ⟨j, rfl⟩ := D.exists_topOf_eq_of_level_pos hp
    refine (D.smithNetwork_adj_topOf_bottomOf j).reachable.trans (ih _ ?_)
    rw [InvImage, level_topOf, level_bottomOf]
    exact lt_add_of_pos_right _ (D.b_pos j)
  · rw [(D.level_eq_zero_iff hj₀).1 hp.symm]

/-- The Smith network of a finite tiling is connected. -/
theorem smithNetwork_connected : D.smithNetwork.graph.Connected := by
  obtain ⟨j₀, hj₀⟩ := D.exists_y_eq_zero
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨D.bottomOf j₀, fun p => (D.smithNetwork_reachable_bottomOf hj₀ p).symm⟩

end RectTiling

end TauCeti
