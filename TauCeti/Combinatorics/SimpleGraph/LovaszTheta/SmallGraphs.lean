/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers
import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

/-!
# The Lovász theta function on at most five vertices

The pentagon is the smallest graph for which the Lovász theta function strictly exceeds
the independence number. It has independence number `2` and theta value `√5`.
On every other graph with at most five vertices, the clique cover supplied by
`SimpleGraph.colorable_compl_indepNum_iff_of_natCard_le_five` makes the two bounds in
the sandwich theorem coincide. Thus the independence number already attains the theta
upper bound on Shannon capacity for all these graphs.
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
    exact (lovaszTheta_le_of_colorable_compl hc).antisymm G.indepNum_le_lovaszTheta

end SimpleGraph
