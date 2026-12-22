/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Grid.Basic
public import TauCeti.LowDimTopology.Heegaard.HandleSlide
import Mathlib.GroupTheory.Perm.Fin

/-!
# Handle slides between adjacent rows of a grid diagram

In the multi-pointed Heegaard diagram `TauCeti.GridDiagram.heegaardRegionSystem` of an `n × n` grid
diagram with `n ≥ 2`, every square lies between two different horizontal circles, oriented in the
same direction, and is bounded on its right by a vertical arc crossing both of them positively. So
an arc across the square from its lower side to its upper side specifies a handle slide of the
lower horizontal circle over the upper one
(`TauCeti.GridDiagram.isHandleSlideArc_heegaardRegionSystem`), and
`TauCeti.HeegaardRegionSystem.handleSlide` applies to it.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides).
-/

public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} [NeZero n] (G : GridDiagram n)

/-- **Handle slides between adjacent rows.** For `n ≥ 2`, the square with lower-left corner
`(j, i)` gives a handle slide of the horizontal circle `i` over the horizontal circle above it,
along an arc from the arc of circle `i` starting at `(j, i)` to the arc of the circle above
starting at `(j, i + 1)`. -/
theorem isHandleSlideArc_heegaardRegionSystem (hn : 2 ≤ n) (j i : Fin n) :
    G.heegaardRegionSystem.IsHandleSlideArc (j, i) (j, finRotate n i) where
  alpha_ne := by
    have hi : i ∈ (finRotate n).supportFinset := by
      rw [supportFinset_finRotate_of_le hn]
      exact Finset.mem_univ i
    simpa [eq_comm] using Equiv.Perm.mem_supportFinset_iff.1 hi
  alphaRight_eq_alphaLeft := by simp
  isPositiveCrossing_start := by simp [HeegaardRegionSystem.isPositiveCrossing_iff]
  betaNext_alphaNext := by simp
  isPositiveCrossing_end := by simp [HeegaardRegionSystem.isPositiveCrossing_iff]

end GridDiagram

end TauCeti
