/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.SetBernoulli
public import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
public import TauCeti.Data.Sym.Sym2
public import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Probability.Independence.Basic

/-!
# Finite edge patterns and restriction laws of binomial random graphs

Mathlib defines the binomial random graph `G(V, p)` by pulling the Bernoulli random set
`setBer(Sym2.diagSetᶜ, p)` of non-diagonal pairs back along the edge set. This file develops the
laws of `G(V, p)` on a countable vertex type that are read off finitely many pairs, and the laws of
the graphs obtained from it by restriction, relabelling and complementation.

* The edge set of `G(V, p)` has law `setBer(Sym2.diagSetᶜ, p)`, and the edge indicators are
  independent Bernoulli variables with parameter `p` on the non-diagonal pairs.
* For disjoint finite sets `A, B` of non-diagonal pairs, every pair of `A` is an edge and no pair
  of `B` is one with probability `p ^ #A * (1 - p) ^ #B`.
* Restricting `G(W, p)` along an injection `V ↪ W` gives `G(V, p)`, so a prescribed finite graph
  `H` on `V` is induced with probability `p ^ e(H) * (1 - p) ^ (C(|V|, 2) - e(H))`. Pullbacks
  reading pairwise disjoint sets of pairs, for instance restrictions to disjoint vertex sets, are
  mutually independent.
* The graph induced on a finite set `A` is independent of the pairs joining `A` to a disjoint finite
  set `B`, all of which are absent with probability `(1 - p) ^ (#A * #B)`. A union bound over sets
  of pairs controls the probability of having at least `m` edges.
* Relabelling along an equivalence preserves the law, and the complement of `G(V, p)` is
  `G(V, 1 - p)`.
* The probability of an increasing event, one preserved by adding edges, is nondecreasing in `p`.

These are the exact finite-pattern probabilities consumed by the witness-count laws of extension
requests: a vertex outside a request is a witness when a prescribed set of pairs are edges and a
disjoint prescribed set are not.

## Main results

* `SimpleGraph.map_comap_map_fromEdgeSet_setBernoulli` — pulling back a graph with independently
  sampled edges along an embedding samples the edges of the pulled-back graph;
* `SimpleGraph.ae_le_map_fromEdgeSet_setBernoulli` — sampling the edges of `G` almost surely gives a
  subgraph of `G`;
* `SimpleGraph.binomialRandom_map_edgeSet` — the edge set of `G(V, p)` is
  `setBer(Sym2.diagSetᶜ, p)`;
* `SimpleGraph.stochasticLE_binomialRandom` — `G(V, p)` is stochastically nondecreasing in `p`;
* `SimpleGraph.iIndepFun_mem_edgeSet_binomialRandom` — the edge indicators are independent;
* `SimpleGraph.binomialRandom_setOf_subset_and_disjoint_edgeSet` — the finite pattern law
  `p ^ #A * (1 - p) ^ #B`, and `SimpleGraph.binomialRandom_setOf_edgeSet_inter_eq` — the
  edges within a finite set `S` of pairs are those of `A ⊆ S` with probability
  `p ^ #A * (1 - p) ^ (#S - #A)`;
* `SimpleGraph.binomialRandom_Ici` — `G(V, p)` contains a graph with finitely many edges `e(H)`
  with probability `p ^ e(H)`;
* `SimpleGraph.binomialRandom_map_comap` — restriction along an injection, with
  `SimpleGraph.integral_comp_comap_binomialRandom` for expectations, and
  `SimpleGraph.binomialRandom_map_restrictFin` — the initial windows of `G(ℕ, p)`;
* `SimpleGraph.binomialRandom_setOf_comap_eq` — the probability of a prescribed induced graph;
* `SimpleGraph.iIndepFun_comap_binomialRandom` and `SimpleGraph.indepFun_comap_binomialRandom` —
  pullbacks reading pairwise disjoint sets of pairs are independent;
* `SimpleGraph.binomialRandom_inter_eq_mul_of_disjoint` — events determined by disjoint sets of
  pairs are independent;
* `SimpleGraph.binomialRandom_setOf_induce_mem` — the law of an induced subgraph;
* `SimpleGraph.binomialRandom_setOf_induce_mem_and_forall_not_adj` — the law of an induced subgraph
  on the event that no edge joins it to a disjoint vertex set;
* `SimpleGraph.binomialRandom_real_eq_sum_powerset` — on a finite vertex type, the probability of
  an event as a sum over the possible edge sets;
* `SimpleGraph.binomialRandom_setOf_le_ncard_edgeSet_le` — the union bound for at least `m` edges;
* `SimpleGraph.binomialRandom_map_compl` — the complement of `G(V, p)` is `G(V, 1 - p)`.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval TauCeti.Probability
open scoped ENNReal Finset

namespace SimpleGraph

variable {V W : Type*}

/-- Pulling back a random graph obtained by Bernoulli sampling of the edges of `G` along a
vertex embedding is equivalent in law to sampling the edges of the pulled-back graph. -/
theorem map_comap_map_fromEdgeSet_setBernoulli (G : SimpleGraph W)
    (e : V ↪ W) (p : I) :
    (setBer(G.edgeSet, p).map fromEdgeSet).map (SimpleGraph.comap e) =
      setBer((G.comap e).edgeSet, p).map fromEdgeSet := by
  have hedge : (G.comap e).edgeSet = e.sym2Map ⁻¹' G.edgeSet :=
    edgeSet_comap G e
  have hcomp : SimpleGraph.comap e ∘ fromEdgeSet =
      fromEdgeSet ∘ (fun s : Set (Sym2 W) => e.sym2Map ⁻¹' s) := by
    funext s
    ext u v
    simp only [Function.comp_apply, comap_adj, fromEdgeSet_adj, Set.mem_preimage,
      Function.Embedding.sym2Map_apply, Sym2.map_mk, e.injective.ne_iff]
  have hpre : Measurable (fun s : Set (Sym2 W) => e.sym2Map ⁻¹' s) :=
    measurable_set_iff.2 fun i => measurable_set_mem (e.sym2Map i)
  rw [Measure.map_map (measurable_comap e) measurable_fromEdgeSet, hcomp,
    ← Measure.map_map measurable_fromEdgeSet hpre, map_preimage_setBernoulli, hedge]

/-- On a countable vertex type, almost every graph obtained by Bernoulli sampling of the edges of
`G` is a subgraph of `G`. -/
theorem ae_le_map_fromEdgeSet_setBernoulli [Countable W] (G : SimpleGraph W) (p : I) :
    ∀ᵐ H ∂(setBer(G.edgeSet, p).map fromEdgeSet), H ≤ G := by
  rw [ae_map_iff measurable_fromEdgeSet.aemeasurable (measurableSet_Iic _)]
  filter_upwards [setBernoulli_ae_subset] with s hs
  exact (fromEdgeSet_mono hs).trans_eq (fromEdgeSet_edgeSet _)

section Countable

variable [Countable V]

variable (p : I)

/-- An event read off the edge set of `G(V, p)` has the probability of the same event for the
Bernoulli random set of non-diagonal pairs. The identity holds for every set `T` of edge sets,
measurable or not. -/
theorem binomialRandom_preimage_edgeSet (T : Set (Set (Sym2 V))) :
    G(V, p) (edgeSet ⁻¹' T) = setBer(Sym2.diagSetᶜ, p) T := by
  rw [binomialRandom_apply', setBernoulli_apply_eq_apply_subsets _ _ T]
  congr 1
  ext s
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact ⟨hG, G.edgeSet_subset_compl_diagSet⟩
  · rintro ⟨hs, hsu⟩
    have h : (fromEdgeSet s).edgeSet = s := by
      rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr
        (Set.subset_compl_iff_disjoint_right.mp hsu)]
    exact ⟨fromEdgeSet s, by rwa [Set.mem_preimage, h], h⟩

/-- The edge set of `G(V, p)` is the Bernoulli random set of non-diagonal pairs. -/
@[simp]
theorem binomialRandom_map_edgeSet :
    G(V, p).map edgeSet = setBer(Sym2.diagSetᶜ, p) := by
  ext T hT
  rw [map_apply measurable_edgeSet hT, binomialRandom_preimage_edgeSet]

/-- `G(V, p)` is the graph spanned by a family of independent Bernoulli variables indexed by the
pairs of vertices, which are certain to be false on the diagonal. -/
theorem binomialRandom_eq_map_infinitePi :
    G(V, p) = (infinitePi fun e : Sym2 V => Ber(¬ e.IsDiag, False, p)).map
      fun ω => fromEdgeSet {e | ω e} := by
  rw [binomialRandom_eq_map, setBernoulli_eq_map,
    Measure.map_map measurable_fromEdgeSet measurable_setOfPred]
  simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Function.comp_def]

/-- **Increasing events are monotone in the edge probability.** For `p ≤ q`, the graph `G(V, p)` is
stochastically dominated by `G(V, q)`: every measurable event preserved by adding edges is at most
as likely for `G(V, p)` as for `G(V, q)`. -/
theorem stochasticLE_binomialRandom {p q : I} (hpq : p ≤ q) :
    TauCeti.StochasticLE G(V, p) G(V, q) := by
  rw [binomialRandom_eq_map, binomialRandom_eq_map]
  exact (stochasticLE_setBernoulli hpq).map measurable_fromEdgeSet fun _ _ => fromEdgeSet_mono

/-- The edge indicators of `G(V, p)` have joint law the product of the Bernoulli laws with
parameter `p` on the non-diagonal pairs; on the diagonal they are certainly false. -/
@[simp]
theorem binomialRandom_map_mem_edgeSet :
    G(V, p).map (fun G e => e ∈ G.edgeSet) =
      infinitePi fun e : Sym2 V => Ber(¬ e.IsDiag, False, p) := by
  rw [binomialRandom_eq_map_infinitePi,
    Measure.map_map measurable_mem_edgeSet measurable_fromEdgeSet_setOf]
  have h : ((fun (G : SimpleGraph V) (e : Sym2 V) => e ∈ G.edgeSet) ∘
      fun ω : Sym2 V → Prop => fromEdgeSet {e | ω e}) =
      fun ω e => ω e ∧ ¬ e.IsDiag := by
    funext ω e
    simp [edgeSet_fromEdgeSet]
  rw [h, infinitePi_map_pi (f := fun (e : Sym2 V) (b : Prop) => b ∧ ¬ e.IsDiag) _
    fun _ => .of_discrete]
  congr 1
  funext e
  simp

/-- The edge indicators of `G(V, p)` are independent. -/
theorem iIndepFun_mem_edgeSet_binomialRandom :
    iIndepFun (fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet) G(V, p) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_mem_edgeSet_apply,
    binomialRandom_map_mem_edgeSet]
  congr 1
  funext e
  rw [← infinitePi_map_eval (fun e : Sym2 V => Ber(¬ e.IsDiag, False, p)) e,
    ← binomialRandom_map_mem_edgeSet,
    Measure.map_map (measurable_pi_apply e) measurable_mem_edgeSet, Function.comp_def]

/-- **Finite edge patterns.** For disjoint finite sets `A, B` of non-diagonal pairs, every pair of
`A` is an edge of `G(V, p)` and no pair of `B` is one with probability `p ^ #A * (1 - p) ^ #B`. -/
theorem binomialRandom_setOf_subset_and_disjoint_edgeSet {A B : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ) (hB : (B : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ)
    (hAB : Disjoint A B) :
    G(V, p) {G | (A : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (B : Set (Sym2 V)) G.edgeSet} =
      (toNNReal p : ℝ≥0∞) ^ #A * (toNNReal (σ p) : ℝ≥0∞) ^ #B :=
  (binomialRandom_preimage_edgeSet p
    {s | (A : Set (Sym2 V)) ⊆ s ∧ Disjoint (B : Set (Sym2 V)) s}).trans
    (setBernoulli_setOf_subset_and_disjoint p hA hB hAB)

/-- **Finite edge patterns.** For disjoint finite sets `A, B` of non-diagonal pairs, every pair of
`A` is an edge of `G(V, p)` and no pair of `B` is one with probability `p ^ #A * (1 - p) ^ #B`. -/
theorem binomialRandom_real_setOf_subset_and_disjoint_edgeSet {A B : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ) (hB : (B : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ)
    (hAB : Disjoint A B) :
    G(V, p).real {G | (A : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (B : Set (Sym2 V)) G.edgeSet} =
      (p : ℝ) ^ #A * (1 - p : ℝ) ^ #B := by
  simp [measureReal_def, binomialRandom_setOf_subset_and_disjoint_edgeSet p hA hB hAB]

/-- The binomial random graph contains a graph `H` with finitely many edges with probability
`p ^ e(H)`, where `e(H)` is the number of edges of `H`. -/
@[simp]
theorem binomialRandom_Ici {H : SimpleGraph V} (hH : H.edgeSet.Finite) :
    G(V, p) (Set.Ici H) = (toNNReal p : ℝ≥0∞) ^ H.edgeSet.ncard := by
  have hset : Set.Ici H = {G : SimpleGraph V | ((hH.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      G.edgeSet ∧ Disjoint ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) G.edgeSet} := by
    ext G
    simp
  rw [hset, binomialRandom_setOf_subset_and_disjoint_edgeSet p
    (by simp) (by simp) (Finset.disjoint_empty_right _),
    Set.ncard_eq_toFinset_card H.edgeSet hH]
  simp

/-- The binomial random graph contains a graph `H` with finitely many edges with probability
`p ^ e(H)`, where `e(H)` is the number of edges of `H`. -/
@[simp]
theorem binomialRandom_real_Ici {H : SimpleGraph V} (hH : H.edgeSet.Finite) :
    G(V, p).real (Set.Ici H) = (p : ℝ) ^ H.edgeSet.ncard := by
  simp [measureReal_def, binomialRandom_Ici p hH]

/-- For a positive edge probability, the binomial random graph contains a graph with finitely
many edges with positive probability. -/
theorem binomialRandom_Ici_ne_zero (hp : p ≠ 0) {H : SimpleGraph V} (hH : H.edgeSet.Finite) :
    G(V, p) (Set.Ici H) ≠ 0 := by
  rw [binomialRandom_Ici p hH]
  exact pow_ne_zero _ (by simpa [← NNReal.coe_eq_zero] using hp)

/-- **Finite edge windows.** For a finite set `S` of non-diagonal pairs and a subset `A` of `S`,
the pairs of `S` that are edges of `G(V, p)` are exactly those of `A` with probability
`p ^ #A * (1 - p) ^ (#S - #A)`. -/
theorem binomialRandom_setOf_edgeSet_inter_eq {S A : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ) (hAS : A ⊆ S) :
    G(V, p) {G | G.edgeSet ∩ S = A} =
      (toNNReal p : ℝ≥0∞) ^ #A * (toNNReal (σ p) : ℝ≥0∞) ^ (#S - #A) :=
  (binomialRandom_preimage_edgeSet p {s | s ∩ (S : Set (Sym2 V)) = A}).trans
    (setBernoulli_setOf_inter_eq p hS hAS)

/-- **Finite edge windows.** For a finite set `S` of non-diagonal pairs and a subset `A` of `S`,
the pairs of `S` that are edges of `G(V, p)` are exactly those of `A` with probability
`p ^ #A * (1 - p) ^ (#S - #A)`. -/
theorem binomialRandom_real_setOf_edgeSet_inter_eq {S A : Finset (Sym2 V)}
    (hS : (S : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ) (hAS : A ⊆ S) :
    G(V, p).real {G | G.edgeSet ∩ S = A} = (p : ℝ) ^ #A * (1 - p : ℝ) ^ (#S - #A) := by
  simp [measureReal_def, binomialRandom_setOf_edgeSet_inter_eq p hS hAS]

/-- Two distinct vertices of `G(V, p)` are adjacent with probability `p`. -/
@[simp]
theorem binomialRandom_setOf_adj {u v : V} (huv : u ≠ v) :
    G(V, p) {G | G.Adj u v} = toNNReal p := by
  classical
  have h := binomialRandom_setOf_subset_and_disjoint_edgeSet p (A := {s(u, v)}) (B := ∅)
    (by simpa using huv) (by simp) (Finset.disjoint_empty_right _)
  simpa using h

/-- Two distinct vertices of `G(V, p)` are adjacent with probability `p`. -/
@[simp]
theorem binomialRandom_real_setOf_adj {u v : V} (huv : u ≠ v) :
    G(V, p).real {G | G.Adj u v} = p := by
  simp [measureReal_def, binomialRandom_setOf_adj p huv]

/-- Two distinct vertices of `G(V, p)` are nonadjacent with probability `1 - p`. -/
@[simp]
theorem binomialRandom_setOf_not_adj {u v : V} (huv : u ≠ v) :
    G(V, p) {G | ¬ G.Adj u v} = toNNReal (σ p) := by
  classical
  have h := binomialRandom_setOf_subset_and_disjoint_edgeSet p (A := ∅) (B := {s(u, v)})
    (by simp) (by simpa using huv) (Finset.disjoint_empty_left _)
  simpa using h

/-- Two distinct vertices of `G(V, p)` are nonadjacent with probability `1 - p`. -/
@[simp]
theorem binomialRandom_real_setOf_not_adj {u v : V} (huv : u ≠ v) :
    G(V, p).real {G | ¬ G.Adj u v} = 1 - p := by
  simp [measureReal_def, binomialRandom_setOf_not_adj p huv]

/-- **Complement.** The complement of `G(V, p)` is `G(V, 1 - p)`. -/
@[simp]
theorem binomialRandom_map_compl : G(V, p).map compl = G(V, σ p) := by
  have hF := measurable_fromEdgeSet_setOf (V := V)
  -- Complementing the spanned graph negates the off-diagonal coordinates; the diagonal ones stay
  -- false, so that each coordinate keeps a Bernoulli law of the same shape.
  have h : (compl ∘ fun ω : Sym2 V → Prop => fromEdgeSet {e | ω e}) =
      (fun ω : Sym2 V → Prop => fromEdgeSet {e | ω e}) ∘
        fun ω e => ¬ ω e ∧ ¬ e.IsDiag := by
    funext ω
    ext x y
    simp only [Function.comp_apply, compl_adj, fromEdgeSet_adj, Set.mem_ofPred_eq,
      Sym2.mk_isDiag_iff]
    tauto
  rw [binomialRandom_eq_map_infinitePi, binomialRandom_eq_map_infinitePi,
    Measure.map_map measurable_compl hF, h, ← Measure.map_map hF (by fun_prop),
    infinitePi_map_pi (f := fun (e : Sym2 V) (b : Prop) => ¬ b ∧ ¬ e.IsDiag) _
      fun _ => .of_discrete]
  congr 2
  funext e
  rw [map_bernoulliMeasure' _ _ .of_discrete]
  by_cases he : e.IsDiag
  · simp [he]
  · simp [he, bernoulliMeasure_def, add_comm]

end Countable

variable (p : I)

/-- **Restriction.** Restricting `G(W, p)` along an injection `f : V ↪ W` gives `G(V, p)`. -/
@[simp]
theorem binomialRandom_map_comap [Countable W] (f : V ↪ W) :
    G(W, p).map (SimpleGraph.comap f) = G(V, p) := by
  have := f.injective.countable
  -- Restricting the spanned graph reads the pairs of `V` through `Sym2.map f`; as `f` is
  -- injective, a pair of `V` is diagonal exactly when its image is.
  have h : (SimpleGraph.comap f ∘ fun ω : Sym2 W → Prop => fromEdgeSet {e | ω e}) =
      (fun ω : Sym2 V → Prop => fromEdgeSet {e | ω e}) ∘ fun ω e => ω (e.map f) := by
    funext ω
    ext x y
    simp [f.injective.ne_iff]
  rw [binomialRandom_eq_map_infinitePi, binomialRandom_eq_map_infinitePi,
    Measure.map_map (measurable_comap _) measurable_fromEdgeSet_setOf, h,
    ← Measure.map_map measurable_fromEdgeSet_setOf (by fun_prop),
    map_infinitePi_infinitePi_of_inj (Sym2.map.injective f.injective)]
  simp only [Sym2.isDiag_map f.injective]

/-- **Induced subgraphs.** The subgraph of `G(V, p)` induced on a set `s` of vertices satisfies `T`
with the probability of `T` under `G(s, p)`. -/
theorem binomialRandom_setOf_induce_mem [Countable V] (s : Set V) {T : Set (SimpleGraph s)}
    (hT : MeasurableSet T) : G(V, p) {G | G.induce s ∈ T} = G(s, p) T := by
  rw [← binomialRandom_map_comap p (Function.Embedding.subtype (· ∈ s)),
    map_apply (measurable_comap _) hT]
  simp only [Set.preimage]

/-- **Restriction of expectations.** Restricting `G(W, p)` along an injection `f : V ↪ W` from a
finite type gives `G(V, p)`, so the expectation of a function of the restricted graph is its
expectation under `G(V, p)`. -/
theorem integral_comp_comap_binomialRandom [Finite V] [Countable W] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V ↪ W) (g : SimpleGraph V → E) :
    ∫ G, g (G.comap f) ∂G(W, p) = ∫ G, g G ∂G(V, p) := by
  conv_rhs => rw [← binomialRandom_map_comap p f]
  rw [integral_map (measurable_comap _).aemeasurable .of_discrete]

/-- **Windows.** The window of `G(ℕ, p)` spanned by the first `n` labels is `G(Fin n, p)`. -/
@[simp]
theorem binomialRandom_map_restrictFin (n : ℕ) :
    G(ℕ, p).map (fun G => G.restrictFin n) = G(Fin n, p) := by
  have h : (fun G : SimpleGraph ℕ => G.restrictFin n) = SimpleGraph.comap Fin.valEmbedding := by
    funext G
    ext
    simp
  rw [h, binomialRandom_map_comap]

/-- **Prescribed induced graphs.** Along an injection `f : V ↪ W` from a finite type, `G(W, p)`
induces a prescribed graph `H` on `V` with probability `p ^ e(H) * (1 - p) ^ (C(|V|, 2) - e(H))`,
where `e(H)` is the number of edges of `H`. -/
theorem binomialRandom_setOf_comap_eq [Countable W] [Finite V] (f : V ↪ W) (H : SimpleGraph V) :
    G(W, p) {G | G.comap f = H} =
      toNNReal p ^ H.edgeSet.ncard *
        toNNReal (σ p) ^ ((Nat.card V).choose 2 - H.edgeSet.ncard) := by
  rw [← binomialRandom_singleton, ← binomialRandom_map_comap p f,
    map_apply (measurable_comap _) (measurableSet_singleton H)]
  simp only [Set.preimage, Set.mem_singleton_iff]

/-- **Relabelling.** Relabelling the vertices of `G(V, p)` along an equivalence `e : V ≃ W`
gives `G(W, p)`. -/
theorem binomialRandom_map_map_equiv [Countable V] (e : V ≃ W) :
    G(V, p).map (fun G => G.map e.toEmbedding) = G(W, p) := by
  simp_rw [← comap_symm]
  exact binomialRandom_map_comap p e.symm.toEmbedding

/-- The restriction along `k` only reads the edge indicators of the pairs `s(k x, k y)`. -/
private theorem measurable_comap_blockSigma {X : Type*} (k : X → W) :
    Measurable[blockSigma (fun (e : Sym2 W) (G : SimpleGraph W) => e ∈ G.edgeSet)
      (Set.range (Sym2.map k))] (SimpleGraph.comap k) :=
  measurable_iff_adj.2 fun x y => by
    simp only [comap_adj]
    simp only [← mem_edgeSet]
    exact measurable_blockSigma_of_mem
      (Z := fun (e : Sym2 W) (G : SimpleGraph W) => e ∈ G.edgeSet) ⟨s(x, y), rfl⟩

/-- **Disjoint restrictions.** Pulling `G(W, p)` back along a family of maps reading pairwise
disjoint sets of pairs gives mutually independent random graphs. Maps with pairwise disjoint
ranges qualify by `Sym2.disjoint_range_map`. -/
theorem iIndepFun_comap_binomialRandom [Countable W] {ι : Type*} {X : ι → Type*}
    {k : ∀ i, X i → W}
    (hk : Pairwise (Function.onFun Disjoint fun i => Set.range (Sym2.map (k i)))) :
    iIndepFun (fun i => SimpleGraph.comap (k i)) G(W, p) := by
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le ((iIndepFun_mem_edgeSet_binomialRandom p).iIndep_blockSigma
    (fun _ e _ => measurable_mem_edgeSet_apply e) hk)
    fun i => (measurable_comap_blockSigma (k i)).comap_le

/-- **Disjoint restrictions.** Pulling `G(W, p)` back along two maps reading disjoint sets of pairs
gives independent random graphs. Maps with disjoint ranges qualify by `Sym2.disjoint_range_map`. -/
theorem indepFun_comap_binomialRandom [Countable W] {V' : Type*} {f : V → W} {g : V' → W}
    (hfg : Disjoint (Set.range (Sym2.map f)) (Set.range (Sym2.map g))) :
    IndepFun (SimpleGraph.comap f) (SimpleGraph.comap g) G(W, p) :=
  (IndepFun_iff_Indep _ _ _).2 <| indep_of_indep_of_le
    (indep_blockSigma_of_disjoint (iIndepFun_mem_edgeSet_binomialRandom p)
      measurable_mem_edgeSet_apply hfg)
    (measurable_comap_blockSigma f).comap_le (measurable_comap_blockSigma g).comap_le

/-- **Events read off disjoint sets of pairs.** On a finite vertex type, an event determined by
which pairs of a set `S` are edges is independent in `G(V, p)` of an event determined by which pairs
of a disjoint set `T` are edges. -/
theorem binomialRandom_inter_eq_mul_of_disjoint [Finite V] {S T : Set (Sym2 V)} (hST : Disjoint S T)
    {E F : Set (SimpleGraph V)}
    (hE : ∀ G G' : SimpleGraph V, (∀ e ∈ S, (e ∈ G.edgeSet ↔ e ∈ G'.edgeSet)) → G ∈ E → G' ∈ E)
    (hF : ∀ G G' : SimpleGraph V, (∀ e ∈ T, (e ∈ G.edgeSet ↔ e ∈ G'.edgeSet)) → G ∈ F → G' ∈ F) :
    G(V, p) (E ∩ F) = G(V, p) E * G(V, p) F :=
  (Indep_iff _ _ _).1 (indep_blockSigma_of_disjoint (iIndepFun_mem_edgeSet_binomialRandom p)
      measurable_mem_edgeSet_apply hST) _ _
    (measurableSet_blockSigma_of_determined S.toFinite fun G G' h ↦
      hE G G' fun e he ↦ iff_of_eq (h e he))
    (measurableSet_blockSigma_of_determined T.toFinite fun G G' h ↦
      hF G G' fun e he ↦ iff_of_eq (h e he))

/-- **Restriction and absent pairs.** Let `B` be a finite set of non-diagonal pairs, none of which
has both entries in the range of an injection `f : V ↪ W`. The probability that the restriction of
`G(W, p)` along `f` lies in `T` and no pair of `B` is an edge is the probability of `T` under
`G(V, p)` times `(1 - p) ^ #B`. -/
theorem binomialRandom_setOf_comap_mem_and_disjoint_edgeSet [Countable W] (f : V ↪ W)
    {T : Set (SimpleGraph V)} (hT : MeasurableSet T) {B : Finset (Sym2 W)}
    (hB : (B : Set (Sym2 W)) ⊆ Sym2.diagSetᶜ)
    (hfB : Disjoint (Set.range (Sym2.map f)) (B : Set (Sym2 W))) :
    G(W, p) {G | G.comap f ∈ T ∧ Disjoint (B : Set (Sym2 W)) G.edgeSet} =
      G(V, p) T * (toNNReal (σ p) : ℝ≥0∞) ^ #B := by
  have hBmeas : MeasurableSet[blockSigma (fun (e : Sym2 W) (G : SimpleGraph W) => e ∈ G.edgeSet)
      (B : Set (Sym2 W))] {G : SimpleGraph W | Disjoint (B : Set (Sym2 W)) G.edgeSet} := by
    have h : {G : SimpleGraph W | Disjoint (B : Set (Sym2 W)) G.edgeSet} =
        ⋂ e ∈ B, (fun G : SimpleGraph W => e ∈ G.edgeSet) ⁻¹' {False} := by
      ext G
      simp [Set.disjoint_left]
    rw [h]
    exact Finset.measurableSet_biInter B fun e he => measurable_blockSigma_of_mem
      (Z := fun (e : Sym2 W) (G : SimpleGraph W) => e ∈ G.edgeSet) he (measurableSet_singleton _)
  have hind : G(W, p) {G | G.comap f ∈ T ∧ Disjoint (B : Set (Sym2 W)) G.edgeSet} =
      G(W, p) (SimpleGraph.comap f ⁻¹' T) *
        G(W, p) {G | Disjoint (B : Set (Sym2 W)) G.edgeSet} :=
    (Indep_iff _ _ _).1 (indep_blockSigma_of_disjoint (iIndepFun_mem_edgeSet_binomialRandom p)
      measurable_mem_edgeSet_apply hfB) _ _ (measurable_comap_blockSigma f hT) hBmeas
  have hcut : G(W, p) {G | Disjoint (B : Set (Sym2 W)) G.edgeSet} =
      (toNNReal (σ p) : ℝ≥0∞) ^ #B :=
    (binomialRandom_preimage_edgeSet p {s | Disjoint (B : Set (Sym2 W)) s}).trans
      (setBernoulli_setOf_disjoint p hB)
  rw [hind, hcut, ← map_apply (measurable_comap f) hT, binomialRandom_map_comap]

/-- **Induced subgraphs and absent cross pairs.** For disjoint finite vertex sets `A` and `B`, the
subgraph of `G(V, p)` induced on `A` satisfies `T` and no vertex of `A` is adjacent to one of `B`
with probability `(1 - p) ^ (#A * #B)` times the probability of `T` under `G(A, p)`. -/
theorem binomialRandom_setOf_induce_mem_and_forall_not_adj [Countable V] {A B : Finset V}
    (hAB : Disjoint A B) (T : Set (SimpleGraph (A : Set V))) :
    G(V, p) {G | G.induce (A : Set V) ∈ T ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y} =
      G((A : Set V), p) T * (toNNReal (σ p) : ℝ≥0∞) ^ (#A * #B) := by
  classical
  -- The pairs joining `A` to `B` are the image of `A ×ˢ B`, on which `Sym2.mk` is injective.
  have hAB' : Disjoint (A : Set V) B := Finset.disjoint_coe.2 hAB
  have hcoe : ((A ×ˢ B).image (Sym2.mk (α := V)).uncurry : Set (Sym2 V)) =
      Sym2.mk.uncurry '' ((A : Set V) ×ˢ (B : Set V)) := by
    rw [Finset.coe_image, Finset.coe_product]
  have hcard : #((A ×ˢ B).image (Sym2.mk (α := V)).uncurry) = #A * #B := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    simpa only [Finset.coe_product] using Sym2.injOn_uncurry_mk_prod hAB'
  have hdisj (G : SimpleGraph V) :
      Disjoint ((A ×ˢ B).image (Sym2.mk (α := V)).uncurry : Set (Sym2 V)) G.edgeSet ↔
        ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    simp only [hcoe, Set.disjoint_left, Set.forall_mem_image, Set.forall_prod_set,
      Function.uncurry_apply_pair, mem_edgeSet, Finset.mem_coe]
  simp only [← hdisj, ← hcard]
  refine binomialRandom_setOf_comap_mem_and_disjoint_edgeSet p
    (Function.Embedding.subtype (· ∈ (A : Set V))) T.toFinite.measurableSet ?_ ?_
  · rw [hcoe, Set.image_subset_iff]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simpa using hAB'.ne_of_mem hx hy
  · rw [hcoe, Set.disjoint_right, Set.forall_mem_image]
    rintro ⟨x, y⟩ ⟨-, hy⟩ ⟨e, he⟩
    rw [Function.uncurry_apply_pair] at he
    have hmem := Sym2.mem_mk_right x y
    rw [← he, Sym2.mem_map] at hmem
    obtain ⟨z, -, rfl⟩ := hmem
    exact Set.disjoint_left.1 hAB' z.property hy

/-- **Induced subgraphs and absent cross pairs.** For disjoint finite vertex sets `A` and `B`, the
subgraph of `G(V, p)` induced on `A` satisfies `T` and no vertex of `A` is adjacent to one of `B`
with probability `(1 - p) ^ (#A * #B)` times the probability of `T` under `G(A, p)`. -/
theorem binomialRandom_real_setOf_induce_mem_and_forall_not_adj [Countable V] {A B : Finset V}
    (hAB : Disjoint A B) (T : Set (SimpleGraph (A : Set V))) :
    G(V, p).real {G | G.induce (A : Set V) ∈ T ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y} =
      G((A : Set V), p).real T * (1 - p : ℝ) ^ (#A * #B) := by
  simp [measureReal_def, binomialRandom_setOf_induce_mem_and_forall_not_adj p hAB T]

/-- On a finite vertex type, the probability of an event under `G(V, p)` is the sum of
`p ^ #A * (1 - p) ^ (C(|V|, 2) - #A)` over the sets `A` of pairs of distinct vertices for which the
graph with edge set `A` lies in the event. -/
theorem binomialRandom_real_eq_sum_powerset [Fintype V] [DecidableEq V]
    (S : Set (SimpleGraph V)) [DecidablePred (· ∈ S)] :
    G(V, p).real S = ∑ A ∈ {A ∈ (⊤ : SimpleGraph V).edgeFinset.powerset |
        fromEdgeSet (SetLike.coe A) ∈ S},
        (p : ℝ) ^ #A * (1 - p) ^ ((Fintype.card V).choose 2 - #A) := by
  classical
  have h := sum_filter_le_le_eq_sum_Icc_edgeFinset (⊥ : SimpleGraph V) ⊤ fun A ↦
    if fromEdgeSet (SetLike.coe A) ∈ S then
      (p : ℝ) ^ #A * (1 - p) ^ ((Fintype.card V).choose 2 - #A) else 0
  simp only [bot_le, le_top, and_self, Finset.filter_true, coe_edgeFinset, fromEdgeSet_edgeSet] at h
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (h.trans (Finset.sum_congr (by ext; simp [← Finset.coe_subset]) fun _ _ ↦ rfl))
  have hS : G(V, p).real S = ∑ G ∈ S.toFinset, G(V, p).real {G} := by
    rw [sum_measureReal_singleton, Set.coe_toFinset]
  rw [← Finset.sum_filter, hS]
  refine Finset.sum_congr (by ext; simp) fun G _ ↦ ?_
  simp [measureReal_def, ← Set.ncard_coe_finset, Nat.card_eq_fintype_card]

/-- **Many edges are unlikely.** `G(V, p)` has at least `m` edges with probability at most
`C(C(|V|, 2), m) * p ^ m`, the expected number of sets of `m` edges. -/
theorem binomialRandom_setOf_le_ncard_edgeSet_le [Finite V] (m : ℕ) :
    G(V, p) {G | m ≤ G.edgeSet.ncard} ≤
      (((Nat.card V).choose 2).choose m : ℝ≥0∞) * (toNNReal p : ℝ≥0∞) ^ m := by
  classical
  have := Fintype.ofFinite V
  -- The events that the non-diagonal pairs are edges are independent, each of probability `p`.
  let E (_ : Unit) (e : {e : Sym2 V // ¬ e.IsDiag}) : Set (SimpleGraph V) := {G | e.val ∈ G.edgeSet}
  have hE (i : Unit) : iIndepSet (E i) G(V, p) := by
    have h := (iIndepFun_mem_edgeSet_binomialRandom (V := V) p).precomp
      (Subtype.val_injective (p := fun e : Sym2 V => ¬ e.IsDiag))
    simpa [E, Set.preimage] using
      h.iIndepSet_preimage (s := fun _ => {True}) fun _ => measurableSet_singleton _
  have hp (i : Unit) (e : {e : Sym2 V // ¬ e.IsDiag}) : G(V, p) (E i e) ≤ toNNReal p := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with | _ x y
    have hxy : x ≠ y := by simpa using he
    simp [E, hxy]
  have h := measure_exists_le_card_filter_mem_le E hE hp m
  rw [Fintype.sum_unique, Sym2.card_subtype_not_diag, ← Nat.card_eq_fintype_card] at h
  refine le_trans (measure_mono ?_) h
  intro G hG
  refine ⟨(), le_of_le_of_eq hG ?_⟩
  -- The edges of `G` are the non-diagonal pairs `e` for which `E () e` occurs.
  rw [← Finset.card_map (Function.Embedding.subtype _), ← Set.ncard_coe_finset]
  congr 1
  ext e
  simpa [E] using G.not_isDiag_of_mem_edgeSet

/-- **Many edges are unlikely.** `G(V, p)` has at least `m` edges with probability at most
`C(C(|V|, 2), m) * p ^ m`, the expected number of sets of `m` edges. -/
theorem binomialRandom_real_setOf_le_ncard_edgeSet_le [Finite V] (m : ℕ) :
    G(V, p).real {G | m ≤ G.edgeSet.ncard} ≤
      (((Nat.card V).choose 2).choose m : ℝ) * (p : ℝ) ^ m := by
  simpa [measureReal_def] using
    ENNReal.toReal_mono (by finiteness) (binomialRandom_setOf_le_ncard_edgeSet_le (V := V) p m)

end SimpleGraph
