/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.Examples.LazyCycle.GeodesicPaths

/-!
# Examples: canonical paths on the lazy walk on the cycle

Worked values of the method of canonical paths for the lazy walk `cycleWalk n (1/2)` on the cycle
`ZMod n`, under its uniform law, with the shortest paths `TauCeti.Probability.cycleGeodesicFlow n`.
For even `n` each pair of antipodal states is routed along both arcs with weight `1/2`.

Every edge of the cycle has weight `1 / (4 n)`, and the congestion, the largest quotient of the
load of an edge by its weight, is `4/3, 3, 4, 19/3, 8, 11` for `n = 3, …, 8`. The spectral gap is
therefore at least `3/4` for `n = 3`, which is its exact value, and at least `3/19` for `n = 6`,
where its exact value is `(1 - cos (2π / 6)) / 2 = 1/4`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Corollary 13.21 and Section 12.3.1.
-/

public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel unitInterval TauCeti.Probability

namespace TauCeti.Examples.CanonicalPathsCycle

/-- On a cycle of at least three states, every edge of the lazy walk without drift has weight
`1 / (4 n)` under the uniform law. -/
theorem conductance_cycleWalk_half {n : ℕ} [NeZero n] (hn : 2 < n) {z w : ZMod n}
    (hw : w = z + 1 ∨ w = z - 1) :
    (uniformOn (Set.univ : Set (ZMod n))).real {z} * (cycleWalk n half z).real {w} =
      1 / (4 * n) := by
  rcases hw with rfl | rfl
  · rw [uniformOn_univ_real_singleton, ZMod.card, cycleWalk_real_singleton_add_one hn, coe_half]
    ring
  · rw [uniformOn_univ_real_singleton, ZMod.card, cycleWalk_real_singleton_sub_one hn, coe_half]
    ring

-- The congestion of the shortest paths on the `3`-cycle is `4/3`.
example {z w : ZMod 3} (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod 3) (uniformOn Set.univ)) (uniformOn Set.univ)
        (cycleGeodesicFlow 3) z w =
      4 / 3 * ((uniformOn Set.univ).real {z} * (cycleWalk 3 half z).real {w}) := by
  rw [edgeLoad_cycleGeodesicFlow_of_odd (by decide) hw, conductance_cycleWalk_half (by norm_num) hw]
  norm_num

-- The congestion of the shortest paths on the `4`-cycle is `3`.
example {z w : ZMod 4} (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod 4) (uniformOn Set.univ)) (uniformOn Set.univ)
        (cycleGeodesicFlow 4) z w =
      3 * ((uniformOn Set.univ).real {z} * (cycleWalk 4 half z).real {w}) := by
  rw [edgeLoad_cycleGeodesicFlow_of_even (by norm_num) (by decide) hw,
    conductance_cycleWalk_half (by norm_num) hw]
  norm_num

-- The congestion of the shortest paths on the `5`-cycle is `4`.
example {z w : ZMod 5} (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod 5) (uniformOn Set.univ)) (uniformOn Set.univ)
        (cycleGeodesicFlow 5) z w =
      4 * ((uniformOn Set.univ).real {z} * (cycleWalk 5 half z).real {w}) := by
  rw [edgeLoad_cycleGeodesicFlow_of_odd (by decide) hw, conductance_cycleWalk_half (by norm_num) hw]
  norm_num

-- The congestion of the shortest paths on the `6`-cycle is `19/3`.
example {z w : ZMod 6} (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod 6) (uniformOn Set.univ)) (uniformOn Set.univ)
        (cycleGeodesicFlow 6) z w =
      19 / 3 * ((uniformOn Set.univ).real {z} * (cycleWalk 6 half z).real {w}) := by
  rw [edgeLoad_cycleGeodesicFlow_of_even (by norm_num) (by decide) hw,
    conductance_cycleWalk_half (by norm_num) hw]
  norm_num

-- The congestion of the shortest paths on the `7`-cycle is `8`.
example {z w : ZMod 7} (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod 7) (uniformOn Set.univ)) (uniformOn Set.univ)
        (cycleGeodesicFlow 7) z w =
      8 * ((uniformOn Set.univ).real {z} * (cycleWalk 7 half z).real {w}) := by
  rw [edgeLoad_cycleGeodesicFlow_of_odd (by decide) hw, conductance_cycleWalk_half (by norm_num) hw]
  norm_num

-- The congestion of the shortest paths on the `8`-cycle is `11`.
example {z w : ZMod 8} (hw : w = z + 1 ∨ w = z - 1) :
    edgeLoad (Kernel.const (ZMod 8) (uniformOn Set.univ)) (uniformOn Set.univ)
        (cycleGeodesicFlow 8) z w =
      11 * ((uniformOn Set.univ).real {z} * (cycleWalk 8 half z).real {w}) := by
  rw [edgeLoad_cycleGeodesicFlow_of_even (by norm_num) (by decide) hw,
    conductance_cycleWalk_half (by norm_num) hw]
  norm_num

-- On the `3`-cycle the canonical-path bound gives `γ ≥ 3/4`, the exact value of the gap.
example : 3 / 4 ≤ (cycleWalk 3 half).spectralGap (uniformOn Set.univ) := by
  have h := div_le_spectralGap_cycleWalk_of_odd (n := 3) (by decide) half
  norm_num at h
  exact h

-- On the `6`-cycle the canonical-path bound gives `γ ≥ 3/19`, below the exact value `1/4`.
example : 3 / 19 ≤ (cycleWalk 6 half).spectralGap (uniformOn Set.univ) := by
  have h := div_le_spectralGap_cycleWalk (n := 6) (by norm_num) half
  norm_num at h
  exact h

end TauCeti.Examples.CanonicalPathsCycle
