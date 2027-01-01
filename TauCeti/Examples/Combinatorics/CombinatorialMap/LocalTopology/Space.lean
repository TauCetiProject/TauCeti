/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocalTopology.Space
import TauCeti.Combinatorics.CombinatorialMap.LocalTopology.Star

/-!
# A nonconvergent sequence in the local space

A star with a positive number of pendant edges, rooted at its center, is its own ball of
radius one. Stars with successive numbers of edges cannot converge in the local topology.
-/

open Filter
open scoped Topology

namespace TauCeti.Examples.LocalTopology

example : BorelSpace LocalMap := inferInstance

example (T : LocalMap) :
    ¬ Tendsto (fun n ↦ LocalMap.ofRootedMap (RootedMap.star n)) atTop (𝓝 T) := by
  intro h
  have hball : ∀ᶠ n in atTop, RootedMap.star n = T.ball 1 := by
    simpa using LocalMap.tendsto_nhds_iff.1 h 1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hball
  have heq := RootedMap.star_injective ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm)
  omega

example : NoncompactSpace LocalMap := inferInstance

end TauCeti.Examples.LocalTopology
