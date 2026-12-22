/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CodedTree

/-!
# The distance to the root of a coded tree

The constant function `1` codes a point: the distance from the root to `p_g(s)` is `0`, not
`g s = 1`. The function `s ↦ -s` vanishes at `0`, but the distance from the root to `p_g(1)` is
`1`, not `g 1 = -1`. So the formula `d(ρ, p_g(s)) = g s` needs both `g 0 = 0` and `g ≥ 0`.
-/

public section

open Set unitInterval

namespace TauCeti.Examples.CodedTree

/-- The constant function `1` codes a point. The distance from the root to `p_g(s)` is not `g s`,
because `g 0 ≠ 0`. -/
example : Subsingleton (CodedTree (1 : C(I, ℝ))) ∧
    ∀ s, dist (CodedTree.root (1 : C(I, ℝ))) (CodedTree.proj 1 s) ≠ (1 : C(I, ℝ)) s := by
  have h (s t : I) : CodedTree.proj (1 : C(I, ℝ)) s = CodedTree.proj 1 t := by
    obtain ⟨r, -, hr⟩ := exists_mem_uIcc_eq_codingMin (1 : C(I, ℝ)) s t
    rw [CodedTree.proj_eq_proj_iff, codingDist_def, ← hr]
    norm_num
  refine ⟨⟨fun x y ↦ ?_⟩, fun s ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := CodedTree.surjective_proj _ x
    obtain ⟨t, rfl⟩ := CodedTree.surjective_proj _ y
    exact h s t
  · rw [CodedTree.root_def, h 0 s, dist_self]
    norm_num

/-- The function `s ↦ -s` vanishes at `0`, but the distance from the root to `p_g(1)` is `1`, while
`g 1 = -1`. -/
example {g : C(I, ℝ)} (hg : ∀ s, g s = -s) :
    dist (CodedTree.root g) (CodedTree.proj g 1) = 1 := by
  have hmin : codingMin g 0 1 = -1 := by
    refine le_antisymm ?_ ((le_codingMin_iff g).2 fun r _ ↦ ?_)
    · simpa [hg] using codingMin_le g (right_mem_uIcc : (1 : I) ∈ uIcc 0 1)
    · simpa [hg] using le_one r
  rw [CodedTree.root_def, CodedTree.dist_proj, codingDist_def, hmin, hg, hg]
  norm_num

end TauCeti.Examples.CodedTree
