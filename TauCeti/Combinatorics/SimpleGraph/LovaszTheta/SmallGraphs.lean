/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.ShannonCapacity

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ShannonCapacity
import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers
import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

/-!
# The Lovász theta function and the Shannon capacity on at most five vertices

The pentagon is the smallest graph for which the Lovász theta function strictly exceeds
the independence number. It has independence number `2` and theta value `√5`.
On every other graph with at most five vertices, the clique cover supplied by
`SimpleGraph.colorable_compl_indepNum_iff_of_natCard_le_five` makes the two bounds in
the sandwich theorem coincide. The Shannon capacity lies between the independence number and
the theta function, so for all these graphs the three numbers agree.

## Main results

* `SimpleGraph.lovaszTheta_eq_indepNum_iff_of_card_le_five`: on at most five vertices,
  `ϑ(G) = α(G)` exactly when `G` is not a pentagon.
* `SimpleGraph.shannonCapacity_eq_indepNum_iff_of_natCard_le_five`: on at most five vertices,
  `Θ(G) = α(G)` exactly when `G` is not a pentagon.
-/

namespace SimpleGraph

/-- On at most five vertices the Lovász theta function equals the independence number
exactly when the graph is not isomorphic to the pentagon. -/
public theorem lovaszTheta_eq_indepNum_iff_of_card_le_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : Fintype.card V ≤ 5) :
    G.lovaszTheta = G.indepNum ↔ ¬Nonempty (G ≃g cycleGraph 5) := by
  constructor
  · rintro h ⟨e⟩
    rw [e.lovaszTheta_eq, indepNum_congr e, lovaszTheta_cycleGraph_five,
      indepNum_cycleGraph (by decide)] at h
    norm_num [Real.sqrt_eq_iff_eq_sq] at h
  · intro h
    have hc := (colorable_compl_indepNum_iff_of_natCard_le_five
      (by rwa [Nat.card_eq_fintype_card])).mpr h
    exact lovaszTheta_eq_indepNum_of_colorable_compl hc

/-- On at most five vertices the Shannon capacity equals the independence number exactly when the
graph is not isomorphic to the pentagon. -/
public theorem shannonCapacity_eq_indepNum_iff_of_natCard_le_five {V : Type*} [Finite V]
    {G : SimpleGraph V} (hV : Nat.card V ≤ 5) :
    G.shannonCapacity = G.indepNum ↔ ¬Nonempty (G ≃g cycleGraph 5) := by
  constructor
  · rintro h ⟨e⟩
    rw [e.shannonCapacity_eq, indepNum_congr e, shannonCapacity_cycleGraph_five,
      indepNum_cycleGraph (by decide)] at h
    norm_num [Real.sqrt_eq_iff_eq_sq] at h
  · intro h
    have := Fintype.ofFinite V
    have hθ := (lovaszTheta_eq_indepNum_iff_of_card_le_five
      (by rwa [← Nat.card_eq_fintype_card])).mpr h
    exact (G.shannonCapacity_le_lovaszTheta.trans_eq hθ).antisymm G.indepNum_le_shannonCapacity

end SimpleGraph
