/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree.Biased
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Transience

/-!
# Lyons's theorem on biased random walks on trees

The `λ`-biased random walk on a locally finite plane tree `T` is the random walk of the network
`T.biasedNetwork lam`, which has conductance `λ ^ (-|x|)` on the edge between a non-root vertex `x`
and its parent. Its behaviour changes at the branching number `br T`: the walk is transient for
`0 < λ < br T` and recurrent for `br T < λ`. The critical case `λ = br T` is not treated here.

## Main results

* `TauCeti.LocallyFiniteTree.isTransient_walk_biasedNetwork_of_lt_branchingNumber`: for
  `0 < λ < br T`, every vertex is transient for the `λ`-biased walk.
* `TauCeti.LocallyFiniteTree.isRecurrent_walk_biasedNetwork_of_branchingNumber_lt`: for
  `br T < λ`, every vertex is recurrent for the `λ`-biased walk, whether `T` is finite or infinite.

## References

* R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990), 931–958.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 3.5.
-/

public section

open ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree} {lam : ℝ≥0} [MeasurableSpace {u : List ℕ // T.IsVertex u}]
  [DiscreteMeasurableSpace {u : List ℕ // T.IsVertex u}]

/-- **Lyons's theorem, transience**: for `0 < λ < br T`, the `λ`-biased random walk on a locally
finite tree `T` is transient at every vertex. -/
theorem isTransient_walk_biasedNetwork_of_lt_branchingNumber (hlam : 0 < lam)
    (hbr : (lam : ℝ≥0∞) < T.branchingNumber) (x : {u : List ℕ // T.IsVertex u}) :
    (T.biasedNetwork lam).walk.IsTransient x := by
  have hT : ¬T.IsFinite := branchingNumber_eq_zero_iff.not.1 (pos_of_gt hbr).ne'
  have : Infinite {u // T.IsVertex u} := Set.infinite_coe_iff.2 (isFinite_iff.not.1 hT)
  have hlf := T.isLocallyFiniteNetwork_biasedNetwork lam
  have hconn := (connected_graph_biasedNetwork (T := T) hlam).preconnected
  have := hlf.isIrreducible_walk hconn
  exact (Kernel.isTransient_iff_isTransient _ x).1
    ((ElectricalNetwork.isTransient_walk_iff_resistanceToInfty_lt_top hlf.summable hconn _).2
      (resistanceToInfty_biasedNetwork_lt_top hlam hbr))

/-- **Lyons's theorem, recurrence**: for `br T < λ`, the `λ`-biased random walk on a locally finite
tree `T`, finite or infinite, is recurrent at every vertex. -/
theorem isRecurrent_walk_biasedNetwork_of_branchingNumber_lt (hbr : T.branchingNumber < lam)
    (x : {u : List ℕ // T.IsVertex u}) : (T.biasedNetwork lam).walk.IsRecurrent x := by
  have hlf := T.isLocallyFiniteNetwork_biasedNetwork lam
  have hconn := (connected_graph_biasedNetwork (T := T)
    (ENNReal.coe_pos.1 (pos_of_gt hbr))).preconnected
  have := hlf.isIrreducible_walk hconn
  by_cases hT : T.IsFinite
  · have : Finite {u // T.IsVertex u} := (isFinite_iff.1 hT).to_subtype
    exact Kernel.isRecurrent_of_finite x
  have : Infinite {u // T.IsVertex u} := Set.infinite_coe_iff.2 (isFinite_iff.not.1 hT)
  refine (Kernel.isRecurrent_iff_isRecurrent ⟨[], isVertex_nil⟩ x).1 (not_not.1 fun h ↦ ?_)
  exact ((ElectricalNetwork.isTransient_walk_iff_resistanceToInfty_lt_top hlf.summable hconn _).1
    (Kernel.isTransient_iff.2 h)).ne (resistanceToInfty_biasedNetwork_eq_top hT hbr)

end TauCeti.LocallyFiniteTree
