/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.ShannonCapacity

import TauCeti.Combinatorics.SimpleGraph.CycleGraph.StrongCube
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.StrongProduct

/-!
# The Shannon capacity and the Lovász theta function

This file bounds the Shannon capacity `Θ(G)` (`SimpleGraph.shannonCapacity`) by the Lovász theta
function `ϑ(G)`, and computes the Shannon capacity of the pentagon.

## Main statements

* `SimpleGraph.indepNum_le_shannonCapacity_le_lovaszTheta`: Lovász's bound
  `α(G) ≤ Θ(G) ≤ ϑ(G)` on a finite vertex type, with the two halves
  `SimpleGraph.indepNum_le_shannonCapacity` and `SimpleGraph.shannonCapacity_le_lovaszTheta`.
* `SimpleGraph.shannonCapacity_cycleGraph_five`: Lovász's theorem `Θ(C₅) = √5`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979).
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The Shannon capacity is at most the Lovász theta function: `Θ(G) ≤ ϑ(G)`. -/
theorem shannonCapacity_le_lovaszTheta [Fintype V] : G.shannonCapacity ≤ G.lovaszTheta := by
  refine G.shannonCapacity_le fun k hk => ?_
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _)
    G.lovaszTheta_nonneg (by positivity), Real.rpow_natCast, ← lovaszTheta_strongPow]
  exact indepNum_le_lovaszTheta _

/-- **Lovász's bound.** On a finite vertex type, `α(G) ≤ Θ(G) ≤ ϑ(G)`. -/
theorem indepNum_le_shannonCapacity_le_lovaszTheta [Fintype V] :
    (G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ G.lovaszTheta :=
  ⟨G.indepNum_le_shannonCapacity, G.shannonCapacity_le_lovaszTheta⟩

/-- **Lovász's theorem.** The Shannon capacity of the pentagon is `√5`. -/
theorem shannonCapacity_cycleGraph_five : (cycleGraph 5).shannonCapacity = √5 := by
  refine le_antisymm
    ((cycleGraph 5).shannonCapacity_le_lovaszTheta.trans_eq lovaszTheta_cycleGraph_five) ?_
  have h := (cycleGraph 5).indepNum_strongPow_rpow_le_shannonCapacity two_ne_zero
  rwa [indepNum_strongPow_cycleGraph_five_two, Nat.cast_ofNat, Nat.cast_two,
    ← Real.sqrt_eq_rpow] at h

end SimpleGraph
