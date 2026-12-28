/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.CoverTime
public import Mathlib.NumberTheory.Harmonic.Defs
import TauCeti.Combinatorics.ElectricalNetwork.EdgeResistance
import TauCeti.Combinatorics.ElectricalNetwork.Foster
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric
import TauCeti.Combinatorics.ElectricalNetwork.Tree
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.Probability.MarkovChain.MatthewsBound
import TauCeti.Probability.MarkovChain.SpanningTreeBound

/-!
# Cover times of networks through effective resistance

The mean cover time `E_x τ_cov` is the mean time for the random walk started at `x` to visit every
vertex. On a connected finite network with `n` vertices it is bounded here through effective
resistances. Write `c_G` for the total weight of the network, in which each edge counts twice and a
loop once, and `R(a ↔ b)` for the effective resistance.

The **spanning tree bound** says that for every spanning tree `T` of the network

`E_x τ_cov ≤ c_G ∑_{ab ∈ T} R(a ↔ b)`.

Indeed the mean cover time is at most the sum of the mean hitting times along the edges of `T`, in
both directions (`ProbabilityTheory.Kernel.meanCoverTime_dirac_univ_le_sum_dart`), and the two
directions of an edge `ab` add up to the commute time `c_G R(a ↔ b)`. Neither step uses that `T` is
acyclic or that its edges are edges of the network, so the bound is stated for every connected graph
`T` on the vertices.

Two bounds without resistances follow.

* If every edge has conductance at least `1`, its resistance is at most `1`, and a spanning tree has
  `n - 1` edges. So `E_x τ_cov ≤ c_G (n - 1)`, which for a connected graph with `m` edges, unit
  conductances and no loops is the bound `E_x τ_cov ≤ 2 m (n - 1)`.
* On a connected `d`-regular graph with unit conductances and no loops, `E_x τ_cov ≤ 3 n ^ 2`. By
  Foster's theorem the resistances of all `n d / 2` edges sum to `n - 1`. Each edge outside `T` has
  resistance at least `2 / (d + 1)`, so the edges of `T` have total resistance at most
  `(3 n - d - 3) / (d + 1)`. Multiplied by `c_G = n d` this is at most `3 n ^ 2`.

Matthews' bounds compare the mean cover time with the mean hitting times, and the commute time
identity turns them into bounds through resistances. Every mean hitting time is at most a commute
time, `E_a τ_b ≤ E_a τ_b + E_b τ_a = c_G R(a ↔ b)`. If every resistance is at most `r`, for instance
the largest resistance `R_max`, Matthews' upper bound therefore gives

`E_x τ_cov ≤ c_G r (1 + 1/2 + ... + 1/(n - 1))`.

In the other direction the walk has hit every vertex once it has covered the network, so
`c_G R(a ↔ b) = E_a τ_b + E_b τ_a ≤ E_a τ_cov + E_b τ_cov`, and the mean cover time from the worse
of `a` and `b` is at least `c_G R(a ↔ b) / 2`. For two vertices at resistance `R_max` the two bounds
are within a factor `2 H_(n - 1)` of each other. These two bounds through resistance are due to
Chandra, Raghavan, Ruzzo, Smolensky and Tiwari. This is why resistance estimates control cover
times, for instance on expanders.

## Main results

* `TauCeti.ElectricalNetwork.meanCoverTime_le_sum_effResistance`: the spanning tree bound.
* `TauCeti.ElectricalNetwork.meanCoverTime_le_totalWeight_mul`: the bound `c_G (n - 1)` when every
  edge has conductance at least `1`.
* `TauCeti.ElectricalNetwork.meanCoverTime_le_three_mul_sq`: the bound `3 n ^ 2` for regular graphs.
* `TauCeti.ElectricalNetwork.meanCoverTime_dirac_univ_le_totalWeight_mul_mul_harmonic`: Matthews'
  upper bound through a bound `r` on the resistances, `E_x τ_cov ≤ c_G r H_(n - 1)`.
* `TauCeti.ElectricalNetwork.totalWeight_mul_effResistance_div_two_le_max_meanCoverTime`: the lower
  bound `c_G R(a ↔ b) / 2 ≤ max (E_a τ_cov) (E_b τ_cov)`.
* `SimpleGraph.Preconnected.meanCoverTime_unitNetwork_le_two_mul_card_edgeFinset_mul` and
  `SimpleGraph.Preconnected.meanCoverTime_unitNetwork_le_three_mul_sq`: these two bounds for the
  simple random walk on a graph.

## References

* R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász and C. Rackoff, Random walks, universal
  traversal sequences, and the complexity of maze problems, *20th Annual Symposium on Foundations
  of Computer Science* (1979), 218–223.
* A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky and P. Tiwari, The electrical resistance
  of a graph captures its commute and cover times, *Computational Complexity* 6 (1996/97),
  312–340.
* D. Coppersmith, U. Feige and J. Shearer, Random walks on regular and irregular graphs,
  *SIAM Journal on Discrete Mathematics* 9 (1996), 301–308.
* P. Matthews, Covering problems for Markov chains, *Annals of Probability* 16 (1988), 1215–1228.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, §11.2 (Matthews' bounds) and §11.4,
  Theorems 11.5 and 11.6.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V)

/-- **The spanning tree bound** (Aleliunas, Karp, Lipton, Lovász and Rackoff). On a connected
network, for every spanning tree `T` and every starting vertex `x`, the mean cover time is at most
the total weight times the sum of the effective resistances of the edges of `T`,
`E_x τ_cov ≤ c_G ∑_{ab ∈ T} R(a ↔ b)`. The sum over the edges is written as half the sum over the
ordered pairs of adjacent vertices. The bound holds for every connected graph `T` on the vertices,
whether or not it is a tree and whether or not its edges are edges of the network. -/
theorem meanCoverTime_le_sum_effResistance [DecidableEq V] (hN : N.graph.Preconnected)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.Preconnected) (x : V) :
    N.walk.meanCoverTime (Measure.dirac x) univ ≤
      ENNReal.ofReal (N.totalWeight *
        ((∑ a, ∑ b, if T.Adj a b then N.effResistance a b else 0) / 2)) := by
  -- The resistance of an edge of `T`, as a function on unordered pairs.
  let R : Sym2 V → ℝ := Sym2.lift ⟨N.effResistance, N.effResistance_comm⟩
  have hR (a b : V) : R s(a, b) = N.effResistance a b := Sym2.lift_mk _ a b
  have hR0 (e : Sym2 V) : 0 ≤ N.totalWeight * R e := by
    induction e with
    | _ a b => simpa only [hR] using mul_nonneg N.totalWeight_nonneg (N.effResistance_nonneg a b)
  calc N.walk.meanCoverTime (Measure.dirac x) univ
      ≤ ∑ d : T.Dart, N.walk.meanHittingTime (Measure.dirac d.fst) {d.snd} :=
        N.walk.meanCoverTime_dirac_univ_le_sum_dart hT x
    _ = ∑ e ∈ T.edgeFinset, ENNReal.ofReal (N.totalWeight * R e) := by
        -- The two directions of an edge add up to a commute time.
        rw [T.sum_dart_eq_sum_edgeFinset fun a b => N.walk.meanHittingTime (Measure.dirac a) {b}]
        refine sum_congr rfl fun e _ => ?_
        induction e with
        | _ a b => simpa only [Sym2.lift_mk, hR] using N.meanHittingTime_add_meanHittingTime hN a b
    _ = ENNReal.ofReal (N.totalWeight *
          ((∑ a, ∑ b, if T.Adj a b then N.effResistance a b else 0) / 2)) := by
        rw [T.sum_sum_ite_adj_div_two_eq_sum_edgeFinset (f := R)
          (fun a b _ => N.effResistance_comm a b) (fun a b _ => .inl (hR a b)), mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun e _ => hR0 e]

/-- **The spanning tree bound without resistances.** On a connected network with `n` vertices whose
edges have conductance at least `1`, with loops of any conductance, `E_x τ_cov ≤ c_G (n - 1)` from
every starting vertex `x`, where `c_G` is the total weight. -/
theorem meanCoverTime_le_totalWeight_mul (hN : N.graph.Preconnected)
    (hcond : ∀ ⦃a b⦄, N.graph.Adj a b → 1 ≤ N.cond a b) (x : V) :
    N.walk.meanCoverTime (Measure.dirac x) univ ≤
      ENNReal.ofReal (N.totalWeight * (Fintype.card V - 1)) := by
  classical
  have : Nonempty V := ⟨x⟩
  obtain ⟨T, hTN, hT⟩ := (SimpleGraph.Connected.mk hN).exists_isTree_le
  refine (N.meanCoverTime_le_sum_effResistance hN hT.connected.preconnected x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ N.totalWeight_nonneg))
  -- Every edge of `T` has resistance at most `1`, and `T` has `n - 1` edges.
  have hle (a b : V) : (if T.Adj a b then N.effResistance a b else 0) ≤ T.unitNetwork.cond a b := by
    rw [SimpleGraph.unitNetwork_cond]
    split_ifs with h
    · exact (le_mul_of_one_le_left (N.effResistance_nonneg a b) (hcond (hTN h))).trans
        (N.cond_mul_effResistance_le_one a b)
    · rfl
  calc (∑ a, ∑ b, if T.Adj a b then N.effResistance a b else 0) / 2
      ≤ T.unitNetwork.totalWeight / 2 := by
        rw [totalWeight_eq_sum_sum]
        gcongr
        exact hle _ _
    _ = Fintype.card V - 1 := by
        rw [hT.totalWeight_unitNetwork, Nat.cast_pred Fintype.card_pos]
        ring

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- On a connected `d`-regular graph with `n` vertices, the resistances of the edges of a spanning
tree sum to at most `(3 n - d - 3) / (d + 1)`: by Foster's theorem the resistances of all edges sum
to `n - 1`, and each of the `n d / 2 - (n - 1)` edges outside the tree has resistance at least
`2 / (d + 1)`. -/
private theorem sum_effResistance_div_two_le [DecidableEq V]
    (hunit : ∀ ⦃a b⦄, N.graph.Adj a b → N.cond a b = 1) (hloop : ∀ a, N.cond a a = 0) {d : ℝ}
    (hreg : ∀ a, N.weight a = d) {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hTN : T ≤ N.graph) :
    (∑ a, ∑ b, if T.Adj a b then N.effResistance a b else 0) / 2 ≤
      (3 * Fintype.card V - d - 3) / (d + 1) := by
  have := hT.connected.nonempty
  have hN : N.graph.Preconnected := hT.connected.preconnected.mono hTN
  have hd : 0 < d + 1 := by
    obtain ⟨a⟩ := this
    linarith [hreg a, N.weight_nonneg a]
  have hterm (a b : V) : (if T.Adj a b then N.effResistance a b else 0) ≤
      N.cond a b * N.effResistance a b -
        (N.cond a b - T.unitNetwork.cond a b) * (2 / (d + 1)) := by
    by_cases hab : T.Adj a b
    · simp [hab, hunit (hTN hab)]
    by_cases hG : N.graph.Adj a b
    · simpa [hab, hunit hG, hreg, div_eq_mul_inv, two_mul] using
        N.inv_add_inv_le_effResistance hN hG.ne
    · have hc : N.cond a b = 0 := by
        rcases eq_or_ne a b with rfl | hne
        exacts [hloop a, N.cond_eq_zero_of_not_adj hne hG]
      simp [hab, hc]
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => hterm a b
  have hcG : ∑ a, ∑ b, N.cond a b = Fintype.card V * d := by simp [← weight_eq_sum, hreg]
  simp only [sum_sub_distrib, ← sum_mul] at hsum
  rw [N.sum_cond_mul_effResistance ⟨hN⟩, hcG, ← totalWeight_eq_sum_sum, hT.totalWeight_unitNetwork,
    Nat.cast_pred Fintype.card_pos] at hsum
  rw [div_le_iff₀ two_pos]
  refine hsum.trans_eq ?_
  field_simp
  ring

/-- **Cover times of regular graphs** (Coppersmith, Feige and Shearer). On a connected network with
`n` vertices whose edges have conductance `1`, without loops and with the same weight `d` at every
vertex, `E_x τ_cov ≤ 3 n ^ 2` from every starting vertex `x`. The weight `d` of a vertex is its
degree. -/
theorem meanCoverTime_le_three_mul_sq (hN : N.graph.Preconnected)
    (hunit : ∀ ⦃a b⦄, N.graph.Adj a b → N.cond a b = 1) (hloop : ∀ a, N.cond a a = 0) {d : ℝ}
    (hreg : ∀ a, N.weight a = d) (x : V) :
    N.walk.meanCoverTime (Measure.dirac x) univ ≤ 3 * (Fintype.card V : ℝ≥0∞) ^ 2 := by
  classical
  have : Nonempty V := ⟨x⟩
  obtain ⟨T, hTN, hT⟩ := (SimpleGraph.Connected.mk hN).exists_isTree_le
  have hd : 0 ≤ d := hreg x ▸ N.weight_nonneg x
  have hcG : N.totalWeight = Fintype.card V * d := by simp [totalWeight_def, hreg]
  refine (N.meanCoverTime_le_sum_effResistance hN hT.connected.preconnected x).trans
    (ENNReal.ofReal_le_of_le_toReal ?_)
  have h3 : (3 * (Fintype.card V : ℝ≥0∞) ^ 2).toReal = 3 * (Fintype.card V : ℝ) ^ 2 := by simp
  rw [hcG, h3]
  calc Fintype.card V * d * ((∑ a, ∑ b, if T.Adj a b then N.effResistance a b else 0) / 2)
      ≤ Fintype.card V * d * ((3 * Fintype.card V - d - 3) / (d + 1)) :=
        mul_le_mul_of_nonneg_left (N.sum_effResistance_div_two_le hunit hloop hreg hT hTN)
          (by positivity)
    _ ≤ 3 * Fintype.card V ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have hnd : 0 ≤ Fintype.card V * d := by positivity
        linarith [mul_nonneg hnd hd, sq_nonneg (Fintype.card V : ℝ)]

/-! ### Matthews' bounds through effective resistance -/

section Matthews

variable [DecidableEq V]

/-- On a connected network whose effective resistances are all at most `r`, every mean hitting time
is at most `c_G r`. -/
private theorem iSup_meanHittingTime_le (hN : N.graph.Preconnected) {r : ℝ}
    (hr : ∀ a b, N.effResistance a b ≤ r) :
    ⨆ a, ⨆ b, N.walk.meanHittingTime (Measure.dirac a) {b} ≤
      ENNReal.ofReal (N.totalWeight * r) :=
  iSup₂_le fun a b => (N.meanHittingTime_le_totalWeight_mul_effResistance hN a b).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr a b) N.totalWeight_nonneg))

/-- **Matthews' upper bound through resistances.** On a connected network whose effective
resistances are all at most `r`, for every initial probability law and every finite set `B` of
vertices, the mean cover time of `B` is at most `c_G r H_#B`, where `c_G` is the total weight and
`H_k = 1 + 1/2 + ... + 1/k`. -/
theorem meanCoverTime_le_totalWeight_mul_mul_harmonic (hN : N.graph.Preconnected) {r : ℝ}
    (hr : ∀ a b, N.effResistance a b ≤ r) (ν : Measure V) [IsProbabilityMeasure ν]
    (B : Finset V) :
    N.walk.meanCoverTime ν B ≤ ENNReal.ofReal (N.totalWeight * r * harmonic #B) := by
  rw [ENNReal.ofReal_mul' (mod_cast harmonic_nonneg _)]
  exact (N.walk.meanCoverTime_le_mul_harmonic fun y _ => measurableSet_singleton y).trans
    (mul_le_mul_left (N.iSup_meanHittingTime_le hN hr) _)

/-- **Matthews' upper bound through resistances**, from a vertex. On a connected network with `n`
vertices whose effective resistances are all at most `r`, from every starting vertex `x`,
`E_x τ_cov ≤ c_G r (1 + 1/2 + ... + 1/(n - 1))`, where `c_G` is the total weight. With `r` the
largest resistance `R_max` this is `E_x τ_cov ≤ c_G R_max H_(n - 1)`. -/
theorem meanCoverTime_dirac_univ_le_totalWeight_mul_mul_harmonic (hN : N.graph.Preconnected)
    {r : ℝ} (hr : ∀ a b, N.effResistance a b ≤ r) (x : V) :
    N.walk.meanCoverTime (Measure.dirac x) univ ≤
      ENNReal.ofReal (N.totalWeight * r * harmonic (Fintype.card V - 1)) := by
  rw [ENNReal.ofReal_mul' (mod_cast harmonic_nonneg _)]
  exact (N.walk.meanCoverTime_dirac_univ_le_mul_harmonic x).trans
    (mul_le_mul_left (N.iSup_meanHittingTime_le hN hr) _)

/-- **The commute time is at most the sum of two cover times.** For every finite set `B` of
vertices containing `a` and `b`, `c_G R(a ↔ b) ≤ E_a τ_cov^B + E_b τ_cov^B`, where `c_G` is the
total weight: the walk from `a` has hit `b` once it has covered `B`, and conversely. No
connectivity is assumed: on a disconnected network the resistance is the junk value `0`. -/
theorem totalWeight_mul_effResistance_le_meanCoverTime_add_meanCoverTime {B : Finset V} {a b : V}
    (ha : a ∈ B) (hb : b ∈ B) :
    ENNReal.ofReal (N.totalWeight * N.effResistance a b) ≤
      N.walk.meanCoverTime (Measure.dirac a) B + N.walk.meanCoverTime (Measure.dirac b) B := by
  by_cases hN : N.graph.Preconnected
  · rw [← N.meanHittingTime_add_meanHittingTime hN a b]
    exact add_le_add (N.walk.meanHittingTime_le_meanCoverTime hb)
      (N.walk.meanHittingTime_le_meanCoverTime ha)
  · simp [N.effResistance_eq_zero_of_not_connected fun h => hN h.preconnected]

/-- **A lower bound on the mean cover time through resistance.** For every finite set `B` of
vertices containing `a` and `b`, the mean cover time of `B` from one of `a` and `b` is at least
`c_G R(a ↔ b) / 2`, where `c_G` is the total weight. With `B` the set of all vertices and
`R(a ↔ b) = R_max`, the worst mean cover time is at least `c_G R_max / 2`. -/
theorem totalWeight_mul_effResistance_div_two_le_max_meanCoverTime {B : Finset V} {a b : V}
    (ha : a ∈ B) (hb : b ∈ B) :
    ENNReal.ofReal (N.totalWeight * N.effResistance a b / 2) ≤
      max (N.walk.meanCoverTime (Measure.dirac a) B)
        (N.walk.meanCoverTime (Measure.dirac b) B) := by
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_two]
  exact (N.totalWeight_mul_effResistance_le_meanCoverTime_add_meanCoverTime ha hb).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))

end Matthews

end TauCeti.ElectricalNetwork

namespace SimpleGraph

open TauCeti ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Cover times of graphs** (Aleliunas, Karp, Lipton, Lovász and Rackoff). For the simple random
walk on a connected graph with `n` vertices and `m` edges, `E_x τ_cov ≤ 2 m (n - 1)` from every
starting vertex `x`. -/
theorem Preconnected.meanCoverTime_unitNetwork_le_two_mul_card_edgeFinset_mul
    (hG : G.Preconnected) (x : V) :
    G.unitNetwork.walk.meanCoverTime (Measure.dirac x) univ ≤
      2 * #G.edgeFinset * (Fintype.card V - 1 : ℕ) := by
  have : Nonempty V := ⟨x⟩
  refine (G.unitNetwork.meanCoverTime_le_totalWeight_mul (by simpa using hG)
    (fun a b h => ge_of_eq (by simpa using h)) x).trans_eq ?_
  rw [G.totalWeight_unitNetwork, ← Nat.cast_pred Fintype.card_pos]
  norm_cast

/-- **Cover times of regular graphs** (Coppersmith, Feige and Shearer). For the simple random walk
on a connected regular graph with `n` vertices, `E_x τ_cov ≤ 3 n ^ 2` from every starting vertex
`x`. -/
theorem Preconnected.meanCoverTime_unitNetwork_le_three_mul_sq (hG : G.Preconnected) {d : ℕ}
    (hd : G.IsRegularOfDegree d) (x : V) :
    G.unitNetwork.walk.meanCoverTime (Measure.dirac x) univ ≤ 3 * (Fintype.card V : ℝ≥0∞) ^ 2 :=
  G.unitNetwork.meanCoverTime_le_three_mul_sq (d := d) (by simpa using hG)
    (fun a b h => by simpa using h) (by simp) (by simp [hd.degree_eq]) x

end SimpleGraph
