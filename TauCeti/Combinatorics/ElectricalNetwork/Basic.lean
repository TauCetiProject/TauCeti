/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Electrical networks given by conductances

An electrical network on a vertex type `V` is a symmetric nonnegative conductance function
`c : V → V → ℝ`. The pairs of distinct vertices with positive conductance are the edges of the
network; a positive value `c x x` is a loop at `x`, and parallel edges are not modelled separately,
their conductances adding up to one value of `c`. A vertex may have infinitely many neighbours. The
weight `c x = ∑' y, c x y` of a vertex `x` is the total conductance at `x` when the conductances at
`x` are summable, which is automatic when only finitely many of them are nonzero; otherwise the
total conductance is infinite and the weight takes the junk value `0`. A network has finite weights
when `∀ x, Summable (N.cond x)`; every locally finite network does.

The random walk of the network steps from `x` to `y` with probability `c x y / c x` when `c x > 0`
and is absorbing (stays at `x` with probability `1`) when `c x = 0` (see
`TauCeti.Combinatorics.ElectricalNetwork.RandomWalk`). On a network with finite weights it is
reversible with respect to counting measure weighted by the vertex weights. Conversely, on a finite
vertex type, a Markov kernel reversible with respect to a finite measure that charges every vertex
is the walk of the network whose conductances are its flows between vertices. At a vertex whose
conductances are not summable the walk stays put, and then reversibility with respect to the vertex
weights can fail.

The edge-indexed `TauCeti.ResistorNetwork` describes a network by a family of resistors with
positive resistances, which may be parallel. Here a network is determined by its conductance
function alone, which is what the random walk and the voltage problem depend on.

## Main definitions

* `TauCeti.ElectricalNetwork`: a symmetric nonnegative conductance function.
* `TauCeti.ElectricalNetwork.weight`: the weight `c x = ∑' y, c x y` of a vertex, counting a
  loop once (the total conductance when `N.cond x` is summable; `0` otherwise).
* `TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork`: every vertex has finitely many vertices at
  positive conductance.
* `TauCeti.ElectricalNetwork.totalWeight`: the total weight `c_G = ∑ x, c x` on a finite vertex
  type.
* `TauCeti.ElectricalNetwork.graph`: the simple graph whose edges join distinct vertices of
  positive conductance; the network is connected when this graph is.
* `TauCeti.ElectricalNetwork.edgeCond`: the conductance of an unordered pair of vertices.
* `TauCeti.ElectricalNetwork.reweight`: scale conductances by factors on unordered pairs.
* `TauCeti.ElectricalNetwork.induce`: the induced electrical network on a set of vertices.
* `SimpleGraph.unitNetwork`: the electrical network of a simple graph with unit conductances.

## Main results

* `TauCeti.ElectricalNetwork.reweight_reweight`: reweighting twice is reweighting by the product.
* `TauCeti.ElectricalNetwork.graph_reweight_of_pos`: positive factors on edges preserve the graph.
* `TauCeti.ElectricalNetwork.weight_reweight_const` and
  `TauCeti.ElectricalNetwork.totalWeight_reweight_const`: a constant factor scales the weights and
  the total weight.
* `TauCeti.ElectricalNetwork.graph_induce`: the graph of an induced network is the induced
  subgraph.
* `TauCeti.ElectricalNetwork.weight_eq_zero_iff`: a vertex with summable conductances has weight
  zero exactly when it carries no edge and no loop.
* `TauCeti.ElectricalNetwork.weight_pos_of_reachable`: a vertex with summable conductances
  (automatic on a finite vertex type) that is joined to a different vertex by a walk in the graph
  has positive weight.
* `TauCeti.ElectricalNetwork.weight_pos_of_preconnected`: on a preconnected, in particular on a
  connected, network with at least two vertices, every vertex with summable conductances
  (automatic on a finite vertex type) has positive weight.
* `TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork.summable`: a locally finite network has finite
  weights.
* `TauCeti.ElectricalNetwork.tsum_ofReal_cond_eq_ofReal_weight`: at a vertex with summable
  conductances, the sum of the conductances in `ℝ≥0∞` is the weight.
* `TauCeti.ElectricalNetwork.summable_cond_mul_sub`: a potential that is constant outside a finite
  set drives a summable current out of every vertex with summable conductances.
* `SimpleGraph.graph_unitNetwork` and `SimpleGraph.weight_unitNetwork`: the graph of the unit
  network of `G` is `G`, and the weight of a vertex with finitely many neighbours is its degree.
* `SimpleGraph.edgeFinset_graph_unitNetwork` and `SimpleGraph.edgeCond_unitNetwork_of_mem_edgeSet`:
  the edges of the unit network of `G` are those of `G`, and each has conductance `1`.
* `SimpleGraph.totalWeight_unitNetwork`: the total weight is twice the number of edges.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §9.1.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.1, and §2.2, (2.6), for finite weights.
-/

public section

open Finset
open scoped ENNReal NNReal

namespace TauCeti

/-- An electrical network on the vertex type `V`: a conductance `cond x y` for every two
vertices, symmetric and nonnegative. Distinct vertices with positive conductance are joined by an
edge, and `0 < cond x x` is a loop at `x`. -/
@[ext]
structure ElectricalNetwork (V : Type*) where
  /-- The conductance between two vertices. -/
  cond : V → V → ℝ
  /-- Conductances are symmetric. -/
  symm : ∀ x y, cond x y = cond y x
  /-- Conductances are nonnegative. -/
  nonneg : ∀ x y, 0 ≤ cond x y

namespace ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- The graph of a network: two vertices are adjacent when they are distinct and the conductance
between them is positive. Loops are not edges of this graph. -/
def graph : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => 0 < N.cond x y

/-- Two vertices are adjacent in the graph of a network exactly when they are distinct and the
conductance between them is positive. -/
@[simp]
theorem graph_adj {x y : V} : N.graph.Adj x y ↔ x ≠ y ∧ 0 < N.cond x y := by
  rw [graph, SimpleGraph.fromRel_adj, N.symm y x, or_self]

/-- Adjacent vertices have positive conductance. -/
theorem cond_pos_of_adj {x y : V} (h : N.graph.Adj x y) : 0 < N.cond x y :=
  (N.graph_adj.1 h).2

/-- A vertex reaches every vertex to which it has positive conductance: itself, or a neighbour. -/
theorem reachable_of_cond_pos {x y : V} (h : 0 < N.cond x y) : N.graph.Reachable x y := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · exact (N.graph_adj.2 ⟨hne, h⟩).reachable

/-- Distinct nonadjacent vertices have conductance `0`. -/
theorem cond_eq_zero_of_not_adj {x y : V} (hxy : x ≠ y) (h : ¬N.graph.Adj x y) :
    N.cond x y = 0 :=
  (N.nonneg x y).antisymm' (not_lt.1 fun hc => h (N.graph_adj.2 ⟨hxy, hc⟩))

/-- Raising conductances keeps every edge: if each conductance of `N` is at most that of `N'`,
the graph of `N` is a subgraph of the graph of `N'`. -/
theorem graph_le_of_cond_le {N N' : ElectricalNetwork V} (h : ∀ x y, N.cond x y ≤ N'.cond x y) :
    N.graph ≤ N'.graph := fun x y hxy =>
  N'.graph_adj.2 ⟨(N.graph_adj.1 hxy).1, (N.graph_adj.1 hxy).2.trans_le (h x y)⟩

/-- The conductance of an unordered pair of vertices. -/
def edgeCond : Sym2 V → ℝ :=
  Sym2.lift ⟨N.cond, N.symm⟩

/-- The conductance of the unordered pair `s(x, y)` is `cond x y`. -/
@[simp]
theorem edgeCond_mk (x y : V) : N.edgeCond s(x, y) = N.cond x y :=
  Sym2.lift_mk _ x y

/-- The conductance of an unordered pair is nonnegative. -/
theorem edgeCond_nonneg (e : Sym2 V) : 0 ≤ N.edgeCond e := by
  induction e with
  | _ x y => simpa using N.nonneg x y

/-- Every edge of the graph of a network has positive conductance. -/
theorem edgeCond_pos_of_mem_edgeSet {e : Sym2 V} (h : e ∈ N.graph.edgeSet) : 0 < N.edgeCond e := by
  induction e with
  | _ x y => simpa using N.cond_pos_of_adj (N.graph.mem_edgeSet.1 h)

/-- Multiply each conductance of `N` by the nonnegative factor `w` on its unordered pair
of endpoints, including loops. -/
def reweight (N : ElectricalNetwork V) (w : Sym2 V → ℝ≥0) : ElectricalNetwork V where
  cond x y := (w s(x, y) : ℝ) * N.cond x y
  symm x y := congrArg₂ (· * ·) (congrArg (fun p => (w p : ℝ)) Sym2.eq_swap) (N.symm x y)
  nonneg x y := mul_nonneg (w s(x, y)).coe_nonneg (N.nonneg x y)

/-- The conductance of `N.reweight w` is the original conductance scaled by the factor
for its unordered pair. -/
@[simp]
theorem reweight_cond (N : ElectricalNetwork V) (w : Sym2 V → ℝ≥0) (x y : V) :
    (N.reweight w).cond x y = (w s(x, y) : ℝ) * N.cond x y := (rfl)

/-- Reweighting by `s` and then by `t` is reweighting by the product of the factors. -/
@[simp]
theorem reweight_reweight (N : ElectricalNetwork V) (s t : Sym2 V → ℝ≥0) :
    (N.reweight s).reweight t = N.reweight fun e => t e * s e := by
  ext x y
  simp only [reweight_cond, NNReal.coe_mul, mul_assoc]

/-- Reweighting scales the conductance of a pair by its assigned factor. -/
@[simp]
theorem edgeCond_reweight (N : ElectricalNetwork V) (w : Sym2 V → ℝ≥0) (e : Sym2 V) :
    (N.reweight w).edgeCond e = (w e : ℝ) * N.edgeCond e := by
  induction e with
  | _ x y => simp only [edgeCond_mk, reweight_cond]

/-- Reweighting cannot add edges to the underlying simple graph. -/
theorem graph_reweight_le (N : ElectricalNetwork V) (w : Sym2 V → ℝ≥0) :
    (N.reweight w).graph ≤ N.graph := by
  intro x y h
  rw [graph_adj, reweight_cond] at h
  exact N.graph_adj.mpr ⟨h.1, pos_of_mul_pos_right h.2 (w s(x, y)).coe_nonneg⟩

/-- Reweighting preserves the graph if the factor is positive on every edge. -/
theorem graph_reweight_of_pos (N : ElectricalNetwork V) (w : Sym2 V → ℝ≥0)
    (hw : ∀ e ∈ N.graph.edgeSet, 0 < w e) : (N.reweight w).graph = N.graph := by
  refine le_antisymm (N.graph_reweight_le w) ?_
  intro x y h
  rw [graph_adj, reweight_cond]
  exact ⟨h.ne, mul_pos (NNReal.coe_pos.mpr (hw _ (N.graph.mem_edgeSet.mpr h)))
    (N.cond_pos_of_adj h)⟩

/-- The induced electrical network on a set of vertices `S`: conductances between vertices of `S`
are inherited from `N`. -/
def induce (N : ElectricalNetwork V) (S : Set V) : ElectricalNetwork S where
  cond u v := N.cond u.val v.val
  symm u v := N.symm u.val v.val
  nonneg u v := N.nonneg u.val v.val

/-- The conductance of `N.induce S` is the restriction of the conductance of `N`. -/
@[simp]
theorem induce_cond (N : ElectricalNetwork V) (S : Set V) (u v : S) :
    (N.induce S).cond u v = N.cond u.val v.val := (rfl)

/-- The edge conductance of `N.induce S` agrees with that of `N` on the mapped pair. -/
@[simp]
theorem edgeCond_induce (N : ElectricalNetwork V) (S : Set V) (e : Sym2 S) :
    (N.induce S).edgeCond e = N.edgeCond (e.map Subtype.val) := by
  induction e with
  | _ u v => simp only [Sym2.map_mk, edgeCond_mk, induce_cond]

/-- The graph of the induced network `N.induce S` is the induced subgraph `N.graph.induce S`. -/
@[simp]
theorem graph_induce (N : ElectricalNetwork V) (S : Set V) :
    (N.induce S).graph = N.graph.induce S := by
  ext u v
  simp only [graph_adj, induce_cond, SimpleGraph.induce_adj, ne_eq, Subtype.ext_iff]

/-- If the conductances at `x ∈ S` are summable in `N`, they are summable in the induced network
`N.induce S`. -/
theorem summable_induce_cond {S : Set V} {x : S} (hsum : Summable (N.cond x)) :
    Summable ((N.induce S).cond x) :=
  (hsum.subtype (· ∈ S)).congr fun y => (N.induce_cond S x y).symm

/-- No edge of positive conductance leaves a connected component of the graph of a network. -/
theorem mem_supp_of_cond_pos {C : N.graph.ConnectedComponent} {x y : V} (hx : x ∈ C.supp)
    (h : 0 < N.cond x y) : y ∈ C.supp :=
  (SimpleGraph.ConnectedComponent.mem_supp_iff C y).2 <|
    (SimpleGraph.ConnectedComponent.sound (N.reachable_of_cond_pos h)).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff C x).1 hx)

/-- The network induced on a connected component of the graph is preconnected. -/
theorem preconnected_graph_induce_supp (C : N.graph.ConnectedComponent) :
    (N.induce C.supp).graph.Preconnected := by
  rw [graph_induce]
  exact C.maximal_connected_induce_supp.prop.preconnected

/-- Restricting a reweighted network to `S` agrees with reweighting the induced network by the
pulled-back factors. -/
@[simp]
theorem induce_reweight (N : ElectricalNetwork V) (w : Sym2 V → ℝ≥0) (S : Set V) :
    (N.reweight w).induce S = (N.induce S).reweight (fun e => w (e.map Subtype.val)) := by
  ext u v
  simp only [induce_cond, reweight_cond, Sym2.map_mk]

/-- The weight `c x = ∑' y, c x y` of a vertex, in which a loop at `x` is counted once. This is the
total conductance at `x` whenever the conductances `c x y` are summable, in particular when only
finitely many of them are nonzero (always the case on a finite vertex type). Otherwise the total
conductance is infinite and the weight takes the junk value `0` of `tsum`. -/
noncomputable def weight (x : V) : ℝ :=
  ∑' y, N.cond x y

/-- The weight of a vertex is the `tsum` of the conductances at it. -/
theorem weight_def (x : V) : N.weight x = ∑' y, N.cond x y := (rfl)

/-- Weights are nonnegative. -/
theorem weight_nonneg (x : V) : 0 ≤ N.weight x :=
  tsum_nonneg fun y => N.nonneg x y

/-- A vertex whose conductances are not summable has weight `0`, the junk value of `tsum`. -/
theorem weight_eq_zero_of_not_summable {x : V} (h : ¬Summable (N.cond x)) : N.weight x = 0 := by
  rw [weight_def, tsum_eq_zero_of_not_summable h]

/-- The conductances at a vertex of positive weight are summable. -/
theorem summable_cond_of_weight_pos {x : V} (hx : 0 < N.weight x) : Summable (N.cond x) :=
  by_contra fun h => hx.ne' (N.weight_eq_zero_of_not_summable h)

/-- If the conductances at `x` are summable and the potential `f` is constant outside a finite set
`S`, then the products `c x y * (r - f y)` are summable for every real number `r`. For `r = f x`
they are the currents that `f` drives out of `x`. -/
theorem summable_cond_mul_sub {N : ElectricalNetwork V} {x : V} (hsum : Summable (N.cond x))
    {S : Finset V} {f : V → ℝ} {b : ℝ} (hf : ∀ y ∉ S, f y = b) (r : ℝ) :
    Summable fun y => N.cond x y * (r - f y) := by
  have hout (y : ↥((↑S : Set V)ᶜ)) : N.cond x y * (r - b) = N.cond x y * (r - f y) := by
    rw [hf y y.property]
  exact S.summable_compl_iff.1 (((hsum.subtype _).mul_right (r - b)).congr hout)

/-- If the conductances at `x` are summable, their `ℝ≥0∞`-sum is `ENNReal.ofReal (N.weight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_weight {N : ElectricalNetwork V} {x : V}
    (hsum : Summable (N.cond x)) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.weight x) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (N.nonneg x) hsum, weight_def]

/-- A vertex with summable conductances (automatic on a finite vertex type) has weight zero exactly
when every conductance at it vanishes, that is, when it carries no edge and no loop. -/
theorem weight_eq_zero_iff {x : V}
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    N.weight x = 0 ↔ ∀ y, N.cond x y = 0 := by
  rw [weight_def, ← hsum.hasSum_iff, hasSum_zero_iff_of_nonneg (N.nonneg x), funext_iff]
  rfl

/-- A vertex with summable conductances (automatic on a finite vertex type) has positive weight
exactly when some conductance at it is positive. -/
theorem weight_pos_iff {x : V}
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    0 < N.weight x ↔ ∃ y, 0 < N.cond x y := by
  rw [(N.weight_nonneg x).lt_iff_ne', ne_eq, N.weight_eq_zero_iff hsum, not_forall]
  exact exists_congr fun y => ((N.nonneg x y).lt_iff_ne').symm

/-- At a vertex `x` with summable conductances (automatic on a finite vertex type), every
conductance at `x` is at most the weight of `x`. -/
theorem cond_le_weight (x y : V)
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    N.cond x y ≤ N.weight x := by
  rw [weight_def]
  exact hsum.le_tsum y fun z _ => N.nonneg x z

/-- A vertex with summable conductances (automatic on a finite vertex type) and a neighbour in the
graph of the network has positive weight. -/
theorem weight_pos_of_adj {x y : V} (h : N.graph.Adj x y)
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    0 < N.weight x :=
  (N.weight_pos_iff hsum).2 ⟨y, N.cond_pos_of_adj h⟩

/-- A vertex with summable conductances (automatic on a finite vertex type) that is joined to a
different vertex by a walk in the graph of the network has positive weight. -/
theorem weight_pos_of_reachable {x y : V} (h : N.graph.Reachable x y) (hxy : x ≠ y)
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    0 < N.weight x :=
  have ⟨_, hadj⟩ := (SimpleGraph.mem_support _).1 (SimpleGraph.mem_support_of_reachable hxy h)
  N.weight_pos_of_adj hadj hsum

/-- On a preconnected, in particular on a connected, network with at least two vertices, every
vertex with summable conductances (automatic on a finite vertex type) has positive weight. -/
theorem weight_pos_of_preconnected [Nontrivial V] (hN : N.graph.Preconnected) (x : V)
    (hsum : Summable (N.cond x) := by exact .of_finite) :
    0 < N.weight x :=
  have ⟨_, hxy⟩ := hN.exists_adj_of_nontrivial x
  N.weight_pos_of_adj hxy hsum

/-- At a vertex `x ∈ S` with summable conductances in `N` (automatic on a finite vertex type), its
weight in the induced network `N.induce S` is at most its weight in `N`. -/
theorem weight_induce_le (S : Set V) (x : S)
    (hsum : Summable (N.cond x.val) := by exact .of_finite) :
    (N.induce S).weight x ≤ N.weight x.val := by
  rw [weight_def, weight_def]
  simp only [induce_cond]
  exact hsum.tsum_subtype_le (N.cond x.val) S (N.nonneg x.val)

/-- If every vertex having positive conductance with `x` lies in `S`, then the weight of `x` in
the induced network `N.induce S` equals its weight in `N`. -/
theorem weight_induce_of_forall_mem (S : Set V) (x : S)
    (h : ∀ y, 0 < N.cond x.val y → y ∈ S) :
    (N.induce S).weight x = N.weight x.val := by
  rw [weight_def, weight_def]
  simp only [induce_cond]
  exact tsum_subtype_eq_of_support_subset fun y hy => h y ((N.nonneg x.val y).lt_of_ne' hy)

/-- Scaling all conductances by `c` scales every weight by the same factor. -/
@[simp]
theorem weight_reweight_const (c : ℝ≥0) (x : V) :
    (N.reweight fun _ => c).weight x = (c : ℝ) * N.weight x := by
  simp only [weight_def, reweight_cond, tsum_mul_left]

/-- A network is locally finite when every vertex has finitely many vertices at positive
conductance. -/
def IsLocallyFiniteNetwork : Prop :=
  ∀ x, (Function.support (N.cond x)).Finite

/-- Unfolding lemma for `IsLocallyFiniteNetwork`. -/
theorem isLocallyFiniteNetwork_def :
    N.IsLocallyFiniteNetwork ↔ ∀ x, (Function.support (N.cond x)).Finite := Iff.rfl

/-- Every network on a finite vertex type is locally finite. -/
theorem isLocallyFiniteNetwork_of_finite [Finite V] : N.IsLocallyFiniteNetwork :=
  fun _ => Set.toFinite _

/-- A locally finite network has finite weights: the conductances at every vertex are summable. -/
theorem IsLocallyFiniteNetwork.summable {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    (x : V) : Summable (N.cond x) :=
  summable_of_hasFiniteSupport (hlf x)

/-- In a locally finite network, the `ℝ≥0∞`-sum of the conductances at every vertex is finite. -/
theorem IsLocallyFiniteNetwork.tsum_ofReal_cond_ne_top {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (x : V) :
    ∑' y, ENNReal.ofReal (N.cond x y) ≠ ∞ :=
  (hlf.summable x).tsum_ofReal_ne_top

/-- In a locally finite network, every vertex has finitely many graph neighbors. -/
theorem IsLocallyFiniteNetwork.finite_adj {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    (x : V) :
    {y | N.graph.Adj x y}.Finite :=
  (hlf x).subset fun _ hy => (N.cond_pos_of_adj hy).ne'

/-- The induced network of a locally finite network is locally finite. -/
theorem IsLocallyFiniteNetwork.induce {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    (S : Set V) :
    (N.induce S).IsLocallyFiniteNetwork := fun x => by
  have h : (N.induce S).cond x = N.cond x.val ∘ Subtype.val :=
    funext fun y => N.induce_cond S x y
  rw [h]
  exact Function.HasFiniteSupport.comp_of_injective (f := N.cond x.val) Subtype.val_injective
    (hlf x.val)

variable [Fintype V]

/-- The total weight `c_G = ∑ x, c x = ∑ x, ∑ y, c x y` of a network. On a network without loops
it is twice the sum of the conductances of the edges. -/
noncomputable def totalWeight : ℝ :=
  ∑ x, N.weight x

/-- On a finite vertex type the weight of a vertex is the sum of the conductances at it. -/
theorem weight_eq_sum (x : V) : N.weight x = ∑ y, N.cond x y :=
  tsum_fintype _

/-- The total weight is the sum of the weights. -/
theorem totalWeight_def : N.totalWeight = ∑ x, N.weight x := (rfl)

/-- The total weight is the double sum of the conductances over ordered pairs. -/
theorem totalWeight_eq_sum_sum : N.totalWeight = ∑ x, ∑ y, N.cond x y := by
  simp only [totalWeight_def, weight_eq_sum]

/-- The total weight is nonnegative. -/
theorem totalWeight_nonneg : 0 ≤ N.totalWeight :=
  Finset.sum_nonneg fun x _ => N.weight_nonneg x

/-- Every weight is at most the total weight. -/
theorem weight_le_totalWeight (x : V) : N.weight x ≤ N.totalWeight :=
  Finset.single_le_sum (fun z _ => N.weight_nonneg z) (Finset.mem_univ x)

/-- The total weight vanishes exactly when every weight does. -/
theorem totalWeight_eq_zero_iff : N.totalWeight = 0 ↔ ∀ x, N.weight x = 0 := by
  simp [totalWeight_def, Finset.sum_eq_zero_iff_of_nonneg fun x _ => N.weight_nonneg x]

/-- The total weight is positive exactly when some weight is. -/
theorem totalWeight_pos_iff : 0 < N.totalWeight ↔ ∃ x, 0 < N.weight x := by
  simp [totalWeight_def, Finset.sum_pos_iff_of_nonneg fun x _ => N.weight_nonneg x]

/-- Scaling all conductances by `c` scales the total weight by the same factor. -/
@[simp]
theorem totalWeight_reweight_const (c : ℝ≥0) :
    (N.reweight fun _ => c).totalWeight = (c : ℝ) * N.totalWeight := by
  simp only [totalWeight_def, weight_reweight_const, mul_sum]

/-- A network with an edge has positive total weight. -/
theorem totalWeight_pos_of_adj {x y : V} (h : N.graph.Adj x y) : 0 < N.totalWeight :=
  N.totalWeight_pos_iff.2 ⟨x, N.weight_pos_of_adj h⟩

omit [Fintype V] in
/-- The weight of a vertex in an induced network is the sum of conductances to vertices in `S`. -/
theorem weight_induce (S : Set V) [Fintype S] (x : S) :
    (N.induce S).weight x = ∑ y ∈ S.toFinset, N.cond x.val y := by
  rw [weight_eq_sum]
  simp only [induce_cond]
  exact Finset.sum_set_coe (f := N.cond x.val) S

/-- The total weight of an induced network is at most the total weight of the ambient network. -/
theorem totalWeight_induce_le (S : Set V) [Fintype S] :
    (N.induce S).totalWeight ≤ N.totalWeight := by
  rw [totalWeight_def, totalWeight_def]
  refine (Finset.sum_le_sum fun x _ => N.weight_induce_le S x).trans ?_
  rw [Finset.sum_set_coe (f := fun y => N.weight y) S]
  exact Finset.sum_le_univ_sum_of_nonneg N.weight_nonneg

end ElectricalNetwork

end TauCeti

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The electrical network of a simple graph with unit conductances: the conductance between `x`
and `y` is `1` when they are adjacent and `0` otherwise. -/
def unitNetwork : TauCeti.ElectricalNetwork V where
  cond x y := if G.Adj x y then 1 else 0
  symm x y := by simp only [G.adj_comm]
  nonneg x y := by split_ifs <;> norm_num

/-- The conductance of the unit network is `1` on the edges of the graph and `0` elsewhere. -/
@[simp]
theorem unitNetwork_cond (x y : V) : G.unitNetwork.cond x y = if G.Adj x y then 1 else 0 := (rfl)

/-- The graph of the unit network of `G` is `G`. -/
@[simp]
theorem graph_unitNetwork : G.unitNetwork.graph = G := by
  ext x y
  simp only [TauCeti.ElectricalNetwork.graph_adj, unitNetwork_cond]
  split_ifs with h
  · simp [h, h.ne]
  · simp [h]

/-- The edges of the unit network of `G` are those of `G`. -/
@[simp]
theorem edgeFinset_graph_unitNetwork [Fintype G.edgeSet] [Fintype G.unitNetwork.graph.edgeSet] :
    G.unitNetwork.graph.edgeFinset = G.edgeFinset := by
  ext; simp

/-- Every edge of `G` has conductance `1` in the unit network of `G`. -/
@[simp]
theorem edgeCond_unitNetwork_of_mem_edgeSet {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.unitNetwork.edgeCond e = 1 := by
  induction e with | _ x y
  simpa using he

/-- The induced network of a unit network is the unit network of the induced subgraph. -/
@[simp]
theorem induce_unitNetwork (S : Set V) :
    G.unitNetwork.induce S = (G.induce S).unitNetwork := by
  ext u v
  simp only [TauCeti.ElectricalNetwork.induce_cond, unitNetwork_cond, SimpleGraph.induce_adj]

/-- At a vertex with finitely many neighbours, the weight in the unit network of `G` is the degree
in `G`. -/
@[simp]
theorem weight_unitNetwork (x : V) [Fintype (G.neighborSet x)] :
    G.unitNetwork.weight x = G.degree x := by
  rw [TauCeti.ElectricalNetwork.weight_def,
    tsum_eq_sum (s := G.neighborFinset x) fun y hy => by simpa using hy,
    Finset.sum_congr rfl (g := fun _ => 1) fun y hy => by simpa using hy]
  simp

variable [Fintype V]

/-- The total weight of the unit network of a finite simple graph is twice its number of edges. -/
@[simp]
theorem totalWeight_unitNetwork :
    G.unitNetwork.totalWeight = 2 * (G.edgeFinset.card : ℝ) := by
  simp [TauCeti.ElectricalNetwork.totalWeight_def, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges]

end SimpleGraph
