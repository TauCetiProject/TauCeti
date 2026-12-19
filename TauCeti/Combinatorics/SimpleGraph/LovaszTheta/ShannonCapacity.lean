/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.ShannonCapacity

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
* `SimpleGraph.indepNum_strongPow_cycleGraph_five_two`: `α(C₅ ⊠ C₅) = 5`.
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
  rw [shannonCapacity_def]
  refine ciSup_le fun k => ?_
  rw [one_div, ← Nat.cast_add_one, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _)
    G.lovaszTheta_nonneg (by positivity), Real.rpow_natCast, ← lovaszTheta_strongPow]
  exact indepNum_le_lovaszTheta _

/-- **Lovász's bound.** On a finite vertex type, `α(G) ≤ Θ(G) ≤ ϑ(G)`. -/
theorem indepNum_le_shannonCapacity_le_lovaszTheta [Fintype V] :
    (G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ G.lovaszTheta :=
  ⟨G.indepNum_le_shannonCapacity, G.shannonCapacity_le_lovaszTheta⟩

/-- The independence number of the strong square of the pentagon is `5`. -/
theorem indepNum_strongPow_cycleGraph_five_two : ((cycleGraph 5).strongPow 2).indepNum = 5 := by
  -- The five words `(i, 2 i)` are independent, and `α(C₅ ⊠ C₅) ≤ ϑ(C₅)² = 5`.
  have hle : (((cycleGraph 5).strongPow 2).indepNum : ℝ) ≤ 5 := by
    have h := indepNum_le_lovaszTheta ((cycleGraph 5).strongPow 2)
    rwa [lovaszTheta_strongPow, lovaszTheta_cycleGraph_five, Real.sq_sqrt (by norm_num)] at h
  refine le_antisymm (by exact_mod_cast hle) ?_
  have hinj : Function.Injective fun i : Fin 5 => ![i, 2 * i] := fun i j h => by
    simpa using congrFun h 0
  have hind : ((cycleGraph 5).strongPow 2).IsIndepSet
      ↑(Finset.univ.image fun i : Fin 5 => ![i, 2 * i]) := by
    rw [Finset.coe_image, Finset.coe_univ, isIndepSet_iff, hinj.injOn.pairwise_image,
      Set.pairwise_univ]
    unfold Pairwise
    decide
  simpa [Finset.card_image_of_injective _ hinj] using hind.card_le_indepNum

/-- **Lovász's theorem.** The Shannon capacity of the pentagon is `√5`. -/
theorem shannonCapacity_cycleGraph_five : (cycleGraph 5).shannonCapacity = √5 := by
  refine le_antisymm
    ((cycleGraph 5).shannonCapacity_le_lovaszTheta.trans_eq lovaszTheta_cycleGraph_five) ?_
  have h := (cycleGraph 5).indepNum_strongPow_rpow_le_shannonCapacity two_ne_zero
  rwa [indepNum_strongPow_cycleGraph_five_two, Nat.cast_ofNat, Nat.cast_two,
    ← Real.sqrt_eq_rpow] at h

end SimpleGraph
