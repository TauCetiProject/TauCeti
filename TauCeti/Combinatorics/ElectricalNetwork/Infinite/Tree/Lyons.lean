/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree.Biased
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Combinatorics.ElectricalNetwork.GreenFunction
import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Transience

/-!
# Lyons's theorem on biased random walks on trees

The `λ`-biased random walk on a locally finite plane tree `T` is the random walk of the network
`T.biasedNetwork lam`, which has conductance `λ ^ (-|x|)` on the edge between a non-root vertex `x`
and its parent. Its behaviour changes at the branching number `br T`: the walk is transient for
`0 < λ < br T` and recurrent for `br T < λ`. At the critical value `λ = br T` both occur. There the
walk is recurrent when the generations are not much larger than `λ ^ n`: it suffices that the sum of
`λ ^ n` divided by the size of the generation `n` is infinite. On spherically symmetric trees, for
`0 < λ`, this condition is also necessary, by
`TauCeti.LocallyFiniteTree.IsSphericallySymmetric.isTransient_walk_biasedNetwork_iff`.

## Main results

* `TauCeti.LocallyFiniteTree.isTransient_walk_biasedNetwork_iff_resistanceToInfty_lt_top`: on an
  infinite tree and for `0 < λ`, the `λ`-biased walk is transient exactly when the resistance of the
  network from the root to infinity is finite.
* `TauCeti.LocallyFiniteTree.isTransient_walk_biasedNetwork_of_lt_branchingNumber`: for
  `0 < λ < br T`, every vertex is transient for the `λ`-biased walk.
* `TauCeti.LocallyFiniteTree.isRecurrent_walk_biasedNetwork_of_branchingNumber_lt`: for
  `br T < λ`, every vertex is recurrent for the `λ`-biased walk, whether `T` is finite or infinite.
* `TauCeti.LocallyFiniteTree.isRecurrent_walk_biasedNetwork_of_tsum_eq_top`: every vertex is
  recurrent if the sum of `λ ^ n` divided by the size of the generation `n`, over `n ≥ 1`, is
  infinite.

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

/-- On an infinite locally finite tree, for `0 < λ`, the `λ`-biased random walk is transient at a
vertex, and then at every vertex, exactly when the resistance of the `λ`-biased network from the
root to infinity is finite. -/
theorem isTransient_walk_biasedNetwork_iff_resistanceToInfty_lt_top (hlam : 0 < lam)
    (hT : ¬T.IsFinite) (x : {u : List ℕ // T.IsVertex u}) :
    (T.biasedNetwork lam).walk.IsTransient x ↔
      (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ < ⊤ := by
  have : Infinite {u // T.IsVertex u} := Set.infinite_coe_iff.2 (isFinite_iff.not.1 hT)
  have hlf := T.isLocallyFiniteNetwork_biasedNetwork lam
  have hconn := (connected_graph_biasedNetwork T hlam).preconnected
  have := hlf.isIrreducible_walk hconn
  rw [Kernel.isTransient_iff_isTransient x ⟨[], isVertex_nil⟩,
    hlf.isTransient_walk_iff_resistanceToInfty_lt_top hconn]

/-- **Lyons's theorem, transience**: for `0 < λ < br T`, the `λ`-biased random walk on a locally
finite tree `T` is transient at every vertex. -/
theorem isTransient_walk_biasedNetwork_of_lt_branchingNumber (hlam : 0 < lam)
    (hbr : (lam : ℝ≥0∞) < T.branchingNumber) (x : {u : List ℕ // T.IsVertex u}) :
    (T.biasedNetwork lam).walk.IsTransient x :=
  (isTransient_walk_biasedNetwork_iff_resistanceToInfty_lt_top hlam
    (branchingNumber_eq_zero_iff.not.1 (pos_of_gt hbr).ne') x).2
    (resistanceToInfty_biasedNetwork_lt_top hlam hbr)

/-- If the resistance of the `λ`-biased network from the root to infinity is infinite whenever the
tree is infinite, then the `λ`-biased walk is recurrent at every vertex. -/
private theorem isRecurrent_walk_biasedNetwork_of_resistanceToInfty_eq_top
    (h : ¬T.IsFinite → (T.biasedNetwork lam).resistanceToInfty ⟨[], isVertex_nil⟩ = ⊤)
    (x : {u : List ℕ // T.IsVertex u}) : (T.biasedNetwork lam).walk.IsRecurrent x := by
  by_cases hT : T.IsFinite
  · have : Finite {u // T.IsVertex u} := (isFinite_iff.1 hT).to_subtype
    exact ((T.biasedNetwork lam).isPositiveRecurrent_walk x).isRecurrent
  · have hlam : 0 < lam := pos_iff_ne_zero.2 fun h0 ↦ by simpa [h0] using h hT
    rw [← not_not (a := Kernel.IsRecurrent _ x), ← Kernel.isTransient_iff,
      isTransient_walk_biasedNetwork_iff_resistanceToInfty_lt_top hlam hT, h hT]
    exact lt_irrefl _

/-- **Lyons's theorem, recurrence**: for `br T < λ`, the `λ`-biased random walk on a locally finite
tree `T`, finite or infinite, is recurrent at every vertex. -/
theorem isRecurrent_walk_biasedNetwork_of_branchingNumber_lt (hbr : T.branchingNumber < lam)
    (x : {u : List ℕ // T.IsVertex u}) : (T.biasedNetwork lam).walk.IsRecurrent x :=
  isRecurrent_walk_biasedNetwork_of_resistanceToInfty_eq_top
    (fun hT ↦ resistanceToInfty_biasedNetwork_eq_top hT hbr) x

/-- **A criterion for recurrence by generation sizes**: if `∑ λ ^ n / |T_n|` over `n ≥ 1` is
infinite, where `T_n` is the generation `n` of the locally finite tree `T`, then the `λ`-biased
random walk on `T` is recurrent at every vertex. It applies for example at `λ = br T > 0` when
`|T_n|` is at most a constant times `λ ^ n`. -/
theorem isRecurrent_walk_biasedNetwork_of_tsum_eq_top
    (h : ∑' n : ℕ, (lam : ℝ≥0∞) ^ (n + 1) / T.generationSize (n + 1) = ⊤)
    (x : {u : List ℕ // T.IsVertex u}) : (T.biasedNetwork lam).walk.IsRecurrent x :=
  isRecurrent_walk_biasedNetwork_of_resistanceToInfty_eq_top (fun hT ↦ top_unique <|
    h.symm.trans_le (tsum_pow_div_generationSize_le_resistanceToInfty_biasedNetwork hT lam)) x

end TauCeti.LocallyFiniteTree
