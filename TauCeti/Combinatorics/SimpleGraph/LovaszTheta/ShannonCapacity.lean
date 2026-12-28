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
# Lovász's bound on the Shannon capacity

The Lovász theta function bounds the Shannon capacity from above: `Θ(G) ≤ ϑ(G)`. Each term
`α(G^⊠k)^(1/k)` of the capacity is at most `ϑ(G^⊠k)^(1/k)` by the sandwich theorem, and
`ϑ(G^⊠k) = ϑ(G)^k` by multiplicativity. Together with `α(G) ≤ Θ(G)` this squeezes the capacity
between the independence number and the theta function.

For the pentagon `C₅` the bound is sharp. The five words `(i, 2i mod 5)` form an independent set
of the strong square `C₅^⊠2`, since two of them differ by `(j, 2j)` with `j ≠ 0`, and `j` and
`2j` are never both in `{0, ±1}` modulo `5`. So the term `k = 2` of the capacity is already
`√5 = ϑ(C₅)`, and `Θ(C₅) = √5`. This is the result with which Lovász settled the capacity of the
pentagon, which Shannon had bounded between `√5` and `5/2`.

## Main results

* `SimpleGraph.shannonCapacity_le_lovaszTheta`: `Θ(G) ≤ ϑ(G)`.
* `SimpleGraph.indepNum_strongPow_cycleGraph_five_two`: `α(C₅^⊠2) = 5`.
* `SimpleGraph.shannonCapacity_cycleGraph_five`: `Θ(C₅) = √5`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1.
* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2
  (1956), 8–19.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **Lovász's bound.** The Shannon capacity is at most the Lovász theta function:
`Θ(G) ≤ ϑ(G)`. -/
theorem shannonCapacity_le_lovaszTheta (G : SimpleGraph V) :
    G.shannonCapacity ≤ G.lovaszTheta := by
  refine shannonCapacity_le fun k hk => ?_
  have h : ((G.strongPow k).indepNum : ℝ) ≤ G.lovaszTheta ^ k :=
    (indepNum_le_lovaszTheta _).trans_eq (lovaszTheta_strongPow G k)
  exact (Real.rpow_le_rpow (by positivity) h (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast G.lovaszTheta_nonneg hk)

/-- The strong square of the pentagon has independence number `5`, attained by the words
`(i, 2i mod 5)`; the upper bound is `ϑ(C₅)² = 5`. -/
theorem indepNum_strongPow_cycleGraph_five_two : ((cycleGraph 5).strongPow 2).indepNum = 5 := by
  refine le_antisymm ?_ ?_
  · have h := (indepNum_le_lovaszTheta ((cycleGraph 5).strongPow 2)).trans_eq
      (lovaszTheta_strongPow _ 2)
    rw [lovaszTheta_cycleGraph_five, Real.sq_sqrt (by norm_num)] at h
    exact_mod_cast h
  · let s : Finset (Fin 2 → Fin 5) := {![0, 0], ![1, 2], ![2, 4], ![3, 1], ![4, 3]}
    have hs : ((cycleGraph 5).strongPow 2).IsIndepSet (s : Set (Fin 2 → Fin 5)) := by
      decide +revert
    exact (by decide : 5 ≤ s.card).trans hs.card_le_indepNum

/-- **Lovász's theorem.** The Shannon capacity of the pentagon is `√5`. -/
theorem shannonCapacity_cycleGraph_five : (cycleGraph 5).shannonCapacity = √5 := by
  refine ((shannonCapacity_le_lovaszTheta _).trans_eq lovaszTheta_cycleGraph_five).antisymm ?_
  have h := indepNum_strongPow_le_shannonCapacity_pow (G := cycleGraph 5) 2
  rw [indepNum_strongPow_cycleGraph_five_two] at h
  rw [← Real.sqrt_sq shannonCapacity_nonneg]
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

end SimpleGraph
