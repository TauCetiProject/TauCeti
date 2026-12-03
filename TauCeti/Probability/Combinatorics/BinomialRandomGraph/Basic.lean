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
  `H` on `V` is induced with probability `p ^ e(H) * (1 - p) ^ (C(|V|, 2) - e(H))`. Restrictions
  to disjoint vertex sets are independent.
* Relabelling along an equivalence preserves the law, and the complement of `G(V, p)` is
  `G(V, 1 - p)`.

These are the exact finite-pattern probabilities consumed by the witness-count laws of extension
requests: a vertex outside a request is a witness when a prescribed set of pairs are edges and a
disjoint prescribed set are not.

## Main results

* `SimpleGraph.binomialRandom_map_edgeSet` — the edge set of `G(V, p)` is
  `setBer(Sym2.diagSetᶜ, p)`;
* `SimpleGraph.iIndepFun_mem_edgeSet_binomialRandom` — the edge indicators are independent;
* `SimpleGraph.binomialRandom_setOf_subset_and_disjoint_edgeSet` — the finite pattern law
  `p ^ #A * (1 - p) ^ #B`;
* `SimpleGraph.binomialRandom_map_comap` — restriction along an injection;
* `SimpleGraph.binomialRandom_setOf_comap_eq` — the probability of a prescribed induced graph;
* `SimpleGraph.indepFun_comap_binomialRandom` — pullbacks along maps with disjoint ranges are
  independent;
* `SimpleGraph.binomialRandom_map_compl` — the complement of `G(V, p)` is `G(V, 1 - p)`.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset

namespace SimpleGraph

variable {V W : Type*}

/-- The graph spanned by a family of truth values indexed by the pairs of vertices depends
measurably on the family. -/
private theorem measurable_fromEdgeSet_setOf :
    Measurable fun ω : Sym2 V → Prop => fromEdgeSet {e | ω e} :=
  measurable_fromEdgeSet.comp <| measurable_set_iff.2 measurable_pi_apply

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
    Measure.map_map measurable_fromEdgeSet (measurable_set_iff.2 measurable_pi_apply)]
  simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Function.comp_def]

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
  have hX (e : Sym2 V) : Measurable fun G : SimpleGraph V => e ∈ G.edgeSet :=
    (measurable_set_mem e).comp measurable_edgeSet
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX, binomialRandom_map_mem_edgeSet]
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
private theorem measurable_comap_iSup {X : Type*} (k : X → W) :
    Measurable[⨆ e ∈ Set.range (Sym2.map k),
      MeasurableSpace.comap (fun G : SimpleGraph W => e ∈ G.edgeSet) inferInstance]
      (SimpleGraph.comap k) :=
  measurable_iff_adj.2 fun x y => by
    simp only [comap_adj]
    simp only [← mem_edgeSet]
    refine Measurable.mono ?_ (le_iSup₂ (f := fun e _ =>
      MeasurableSpace.comap (fun G : SimpleGraph W => e ∈ G.edgeSet) inferInstance) s(k x, k y)
      ⟨s(x, y), Sym2.map_mk _ _ _⟩) le_rfl
    exact comap_measurable _

/-- **Disjoint restrictions.** Pulling `G(W, p)` back along two maps with disjoint ranges gives
independent random graphs: the two pullbacks read disjoint sets of edge indicators. -/
theorem indepFun_comap_binomialRandom [Countable W] {V' : Type*} {f : V → W} {g : V' → W}
    (hfg : Disjoint (Set.range f) (Set.range g)) :
    IndepFun (SimpleGraph.comap f) (SimpleGraph.comap g) G(W, p) := by
  let m (e : Sym2 W) : MeasurableSpace (SimpleGraph W) :=
    MeasurableSpace.comap (fun G => e ∈ G.edgeSet) inferInstance
  have hindep : iIndep m G(W, p) :=
    (iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_mem_edgeSet_binomialRandom p)
  have hle (e : Sym2 W) : m e ≤ (inferInstance : MeasurableSpace (SimpleGraph W)) :=
    ((measurable_set_mem e).comp measurable_edgeSet).comap_le
  have hdisj : Disjoint (Set.range (Sym2.map f)) (Set.range (Sym2.map g)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    induction a using Sym2.ind with | _ x y => ?_
    induction b using Sym2.ind with | _ u v => ?_
    have hu : g u ∈ ({f x, f y} : Set W) := by
      simp only [Sym2.map_mk] at hb
      rw [Sym2.eq_iff] at hb
      rcases hb with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    rcases hu with h | h
    · exact Set.disjoint_left.mp hfg ⟨x, rfl⟩ ⟨u, h⟩
    · exact Set.disjoint_left.mp hfg ⟨y, rfl⟩ ⟨u, h⟩
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
    (indep_iSup_of_disjoint hle hindep hdisj) (measurable_comap_iSup f).comap_le)
    (measurable_comap_iSup g).comap_le

end SimpleGraph
