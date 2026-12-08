/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic.Linarith

/-!
# Conjugate degrees and threshold graphs

The *conjugate degree sequence* of a finite graph is `d*ᵢ = #{x | i ≤ d(x)}`, the conjugate
partition of the degree sequence. A graph is a *threshold graph* if there are real vertex
weights `w` and a threshold `t` such that distinct vertices `x` and `y` are adjacent exactly
when `t < w x + w y`.

The theorem of Chvátal and Hammer characterises the threshold graphs on a finite vertex set
without weights: a graph is threshold exactly when every nonempty set of vertices contains a
vertex that is adjacent to no other vertex of the set, or to all of them. One direction looks
at a vertex of largest and a vertex of smallest weight in the set; the other removes such
vertices one at a time and assigns the weights in the reverse order.

## Main definitions

* `SimpleGraph.conjDegree G i`: the number of vertices of degree at least `i`.
* `SimpleGraph.IsThreshold G`: adjacency of distinct vertices is `t < w x + w y` for some
  weights `w` and threshold `t`.

## Main results

* `SimpleGraph.sum_conjDegree`: the conjugate degrees `d*₁, …, d*ₙ` of a graph on `n` vertices
  sum to twice the number of edges.
* `SimpleGraph.isThreshold_iff`: on a finite vertex type, a graph is threshold exactly when
  every nonempty finite set of vertices contains a vertex isolated or dominating in it.
* `SimpleGraph.isThreshold_induce_iff`, `SimpleGraph.IsThreshold.induce`,
  `SimpleGraph.IsThreshold.comap`, `SimpleGraph.Iso.isThreshold_iff`,
  `SimpleGraph.isThreshold_compl_iff`: threshold graphs are closed under induced subgraphs,
  isomorphism and, on a finite vertex type, complement.
* `SimpleGraph.IsThreshold.exists_abs_lt_one`: a threshold graph has a description with
  threshold `0` and weights in `(-1, 1)`.
* `SimpleGraph.IsThreshold.of_induce_compl_singleton`: adding an isolated or a dominating vertex
  to a threshold graph gives a threshold graph.

## References

* V. Chvátal, P. L. Hammer, *Aggregation of inequalities in integer programming*, Annals of
  Discrete Mathematics 1 (1977), 145–162.
* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §3.11.1, p. 53.
-/

public section

namespace SimpleGraph

open Finset

variable {V W : Type*} (G : SimpleGraph V)

/-! ### Conjugate degrees -/

section ConjDegree

variable [Fintype V] [DecidableRel G.Adj]

/-- The conjugate degree `d*ᵢ`: the number of vertices of degree at least `i`. -/
def conjDegree (i : ℕ) : ℕ := #{x | i ≤ G.degree x}

theorem conjDegree_def (i : ℕ) : G.conjDegree i = #{x | i ≤ G.degree x} := (rfl)

@[simp]
theorem conjDegree_zero : G.conjDegree 0 = Fintype.card V := by
  simp [conjDegree_def]

/-- The conjugate degree `d*ᵢ` vanishes for `i` at least the number of vertices, since every
degree is less than the number of vertices. -/
theorem conjDegree_eq_zero_of_card_le {i : ℕ} (hi : Fintype.card V ≤ i) : G.conjDegree i = 0 := by
  rw [conjDegree_def, card_eq_zero, filter_eq_empty_iff]
  exact fun x _ ↦ not_le.2 ((G.degree_lt_card_verts x).trans_le hi)

/-- The conjugate degrees are nonincreasing. -/
theorem conjDegree_antitone : Antitone G.conjDegree := fun _ _ hij ↦
  card_le_card (monotone_filter_right _ fun _ _ h ↦ hij.trans h)

/-- A conjugate degree is at most the number of vertices. -/
theorem conjDegree_le_card (i : ℕ) : G.conjDegree i ≤ Fintype.card V :=
  card_le_univ _

/-- **The conjugate degrees sum to twice the number of edges**: `∑_{i = 1}^n d*ᵢ = 2m` for a
graph with `n` vertices and `m` edges. -/
theorem sum_conjDegree :
    ∑ i ∈ range (Fintype.card V), G.conjDegree (i + 1) = 2 * #G.edgeFinset := by
  -- Count the pairs `(x, i)` with `i < d(x)` in two ways.
  have hx (x : V) : #{i ∈ range (Fintype.card V) | i + 1 ≤ G.degree x} = G.degree x := by
    have : {i ∈ range (Fintype.card V) | i + 1 ≤ G.degree x} = range (G.degree x) := by
      ext i
      have := G.degree_lt_card_verts x
      simp only [mem_filter, mem_range]
      omega
    rw [this, card_range]
  simp only [conjDegree_def, card_filter]
  rw [sum_comm, ← G.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun x _ ↦ by rw [← card_filter, hx]

end ConjDegree

/-! ### Threshold graphs -/

/-- A threshold graph: there are real vertex weights `w` and a threshold `t` such that distinct
vertices `x` and `y` are adjacent exactly when `t < w x + w y`. -/
def IsThreshold : Prop :=
  ∃ (w : V → ℝ) (t : ℝ), ∀ x y, x ≠ y → (G.Adj x y ↔ t < w x + w y)

variable {G}

theorem isThreshold_def :
    G.IsThreshold ↔ ∃ (w : V → ℝ) (t : ℝ), ∀ x y, x ≠ y → (G.Adj x y ↔ t < w x + w y) :=
  Iff.rfl

/-- The complete graph is a threshold graph. -/
@[simp]
theorem isThreshold_top : (⊤ : SimpleGraph V).IsThreshold :=
  ⟨fun _ ↦ 1, 0, fun x y hxy ↦ by simp [hxy]⟩

/-- The edgeless graph is a threshold graph. -/
@[simp]
theorem isThreshold_bot : (⊥ : SimpleGraph V).IsThreshold :=
  ⟨fun _ ↦ 0, 0, fun x y _ ↦ by simp⟩

/-- A graph that embeds in a threshold graph, as an induced subgraph, is a threshold graph. -/
theorem IsThreshold.of_embedding {H : SimpleGraph W} (h : G.IsThreshold) (f : H ↪g G) :
    H.IsThreshold := by
  obtain ⟨w, t, hw⟩ := h
  exact ⟨w ∘ f, t, fun x y hxy ↦ f.map_adj_iff.symm.trans (hw (f x) (f y) (f.injective.ne hxy))⟩

/-- The pullback of a threshold graph along an injective map is a threshold graph. -/
theorem IsThreshold.comap (h : G.IsThreshold) {f : W → V} (hf : Function.Injective f) :
    (G.comap f).IsThreshold :=
  h.of_embedding (Embedding.comap ⟨f, hf⟩ G)

/-- An induced subgraph of a threshold graph is a threshold graph. -/
theorem IsThreshold.induce (h : G.IsThreshold) (s : Set V) : (G.induce s).IsThreshold :=
  h.of_embedding (Embedding.induce s)

/-- Being a threshold graph is invariant under graph isomorphism. -/
theorem Iso.isThreshold_iff {H : SimpleGraph W} (e : G ≃g H) : G.IsThreshold ↔ H.IsThreshold :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- The subgraph induced on `s` is a threshold graph exactly when there are weights on all
vertices and a threshold that describe the adjacency of distinct vertices of `s`. -/
theorem isThreshold_induce_iff {s : Set V} :
    (G.induce s).IsThreshold ↔ ∃ (w : V → ℝ) (t : ℝ),
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (G.Adj x y ↔ t < w x + w y) := by
  classical
  constructor
  · rintro ⟨w, t, hw⟩
    refine ⟨fun x ↦ if hx : x ∈ s then w ⟨x, hx⟩ else 0, t, fun x hx y hy hxy ↦ ?_⟩
    simpa only [hx, hy, ↓reduceDIte, comap_adj, Function.Embedding.subtype_apply] using
      hw ⟨x, hx⟩ ⟨y, hy⟩ (fun h ↦ hxy (congrArg Subtype.val h))
  · rintro ⟨w, t, hw⟩
    exact ⟨fun x ↦ w x, t, fun x y hxy ↦
      hw x x.property y y.property fun h ↦ hxy (Subtype.ext h)⟩

/-- If weights and a threshold describe the adjacency of distinct vertices of a nonempty finite
set `S`, then `S` contains a vertex adjacent to no other vertex of `S`, or to all of them. -/
private theorem exists_isolated_or_dominating_of_weights {w : V → ℝ} {t : ℝ} {S : Finset V}
    (hS : S.Nonempty) (hw : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G.Adj x y ↔ t < w x + w y)) :
    ∃ x ∈ S, (∀ y ∈ S, y ≠ x → ¬ G.Adj x y) ∨ (∀ y ∈ S, y ≠ x → G.Adj x y) := by
  -- A vertex `a` of largest weight is dominating, or a vertex `b` of smallest weight is isolated.
  obtain ⟨a, haS, ha⟩ := S.exists_max_image w hS
  obtain ⟨b, hbS, hb⟩ := S.exists_min_image w hS
  rcases lt_or_ge t (w a + w b) with h | h
  · refine ⟨a, haS, .inr fun y hy hya ↦ (hw a haS y hy hya.symm).2 ?_⟩
    linarith [hb y hy]
  · refine ⟨b, hbS, .inl fun y hy hyb ↦ fun hadj ↦ ?_⟩
    linarith [(hw b hbS y hy hyb.symm).1 hadj, ha y hy]

/-- If weights and a threshold describe the adjacency of distinct vertices of `S \ {x}`, and `x`
is adjacent to no other vertex of the finite set `S` or to all of them, then the weight of `x`
can be changed so that the weights describe the adjacency of distinct vertices of `S`. -/
private theorem exists_weights_of_erase [DecidableEq V] {w : V → ℝ} {t : ℝ} {S : Finset V} {x : V}
    (hw : ∀ a ∈ S.erase x, ∀ b ∈ S.erase x, a ≠ b → (G.Adj a b ↔ t < w a + w b))
    (hx : (∀ y ∈ S, y ≠ x → ¬ G.Adj x y) ∨ (∀ y ∈ S, y ≠ x → G.Adj x y)) :
    ∃ w' : V → ℝ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (G.Adj a b ↔ t < w' a + w' b) := by
  -- A bound for the weights on `S`, and the new weight `c` of `x`.
  have hM (y : V) (hy : y ∈ S) : |w y| ≤ ∑ z ∈ S, |w z| :=
    single_le_sum (f := fun z ↦ |w z|) (fun _ _ ↦ abs_nonneg _) hy
  -- The pairs containing `x`.
  have key (c : ℝ) (hc : ∀ y ∈ S, y ≠ x → (G.Adj x y ↔ t < c + w y)) :
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        (G.Adj a b ↔ t < Function.update w x c a + Function.update w x c b) := by
    intro a ha b hb hab
    rcases eq_or_ne a x with rfl | hax
    · rw [Function.update_self, Function.update_of_ne hab.symm]
      exact hc b hb hab.symm
    rcases eq_or_ne b x with rfl | hbx
    · rw [Function.update_self, Function.update_of_ne hab, adj_comm, add_comm]
      exact hc a ha hab
    · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
      exact hw a (mem_erase.2 ⟨hax, ha⟩) b (mem_erase.2 ⟨hbx, hb⟩) hab
  rcases hx with hx | hx
  · refine ⟨_, key (t - ∑ z ∈ S, |w z|) fun y hy hyx ↦ iff_of_false (hx y hy hyx) ?_⟩
    linarith [hM y hy, le_abs_self (w y)]
  · refine ⟨_, key (t + ∑ z ∈ S, |w z| + 1) fun y hy hyx ↦ iff_of_true (hx y hy hyx) ?_⟩
    linarith [hM y hy, neg_abs_le (w y)]

/-- If every nonempty finite set of vertices contains a vertex adjacent to no other vertex of
the set or to all of them, then the adjacency of distinct vertices of every finite set is
described by weights and a threshold. -/
private theorem exists_weights_of_forall_exists_isolated_or_dominating
    (h : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S,
      (∀ y ∈ S, y ≠ x → ¬ G.Adj x y) ∨ (∀ y ∈ S, y ≠ x → G.Adj x y)) (S : Finset V) :
    ∃ w : V → ℝ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (G.Adj a b ↔ 0 < w a + w b) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨0, fun a ha ↦ absurd ha (notMem_empty a)⟩
    obtain ⟨x, hxS, hx⟩ := h S hS
    obtain ⟨w, hw⟩ := ih (S.erase x) (erase_ssubset hxS)
    exact exists_weights_of_erase hw hx

/-- A threshold graph has, in every nonempty finite set of vertices, a vertex adjacent to no
other vertex of the set or to all of them. -/
theorem IsThreshold.exists_isolated_or_dominating (h : G.IsThreshold) {S : Finset V}
    (hS : S.Nonempty) :
    ∃ x ∈ S, (∀ y ∈ S, y ≠ x → ¬ G.Adj x y) ∨ (∀ y ∈ S, y ≠ x → G.Adj x y) := by
  obtain ⟨w, t, hw⟩ := h
  exact exists_isolated_or_dominating_of_weights hS fun x _ y _ hxy ↦ hw x y hxy

/-- **Threshold graphs, recursively** (Chvátal–Hammer): a graph on a finite vertex type is a
threshold graph exactly when every nonempty set of vertices contains a vertex that is adjacent
to no other vertex of the set, or to all of them. -/
theorem isThreshold_iff [Finite V] :
    G.IsThreshold ↔ ∀ S : Finset V, S.Nonempty → ∃ x ∈ S,
      (∀ y ∈ S, y ≠ x → ¬ G.Adj x y) ∨ (∀ y ∈ S, y ≠ x → G.Adj x y) := by
  refine ⟨fun h S hS ↦ h.exists_isolated_or_dominating hS, fun h ↦ ?_⟩
  have := Fintype.ofFinite V
  obtain ⟨w, hw⟩ := exists_weights_of_forall_exists_isolated_or_dominating h univ
  exact ⟨w, 0, fun x y hxy ↦ hw x (mem_univ x) y (mem_univ y) hxy⟩

/-- On a finite vertex type, the complement of a threshold graph is a threshold graph. -/
theorem IsThreshold.compl [Finite V] (h : G.IsThreshold) : Gᶜ.IsThreshold := by
  refine isThreshold_iff.2 fun S hS ↦ ?_
  obtain ⟨x, hxS, hx⟩ := h.exists_isolated_or_dominating hS
  refine ⟨x, hxS, hx.symm.imp (fun hx y hy hyx ↦ ?_) fun hx y hy hyx ↦ ?_⟩
  · exact fun hadj ↦ ((compl_adj _ _ _).1 hadj).2 (hx y hy hyx)
  · exact (compl_adj _ _ _).2 ⟨hyx.symm, hx y hy hyx⟩

/-- On a finite vertex type, a graph is a threshold graph exactly when its complement is. -/
@[simp]
theorem isThreshold_compl_iff [Finite V] : Gᶜ.IsThreshold ↔ G.IsThreshold :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl, IsThreshold.compl⟩

/-- A threshold graph has a description with threshold `0` and weights of absolute value less
than `1`: the weights are transformed by an odd increasing bounded function. -/
theorem IsThreshold.exists_abs_lt_one (h : G.IsThreshold) :
    ∃ w : V → ℝ, (∀ x, |w x| < 1) ∧ ∀ x y, x ≠ y → (G.Adj x y ↔ 0 < w x + w y) := by
  obtain ⟨w, t, hw⟩ := h
  -- From an increasing bijection `e` of `ℝ` to `(-1, 1)`, the odd function `(e u - e (-u)) / 2`.
  let e := orderIsoIooNegOneOne ℝ
  have he (u v : ℝ) : 0 < ((e u : ℝ) - e (-u)) / 2 + ((e v : ℝ) - e (-v)) / 2 ↔ 0 < u + v := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hc
      have h₁ : (e u : ℝ) ≤ e (-v) := e.monotone (by linarith)
      have h₂ : (e v : ℝ) ≤ e (-u) := e.monotone (by linarith)
      linarith
    · have h₁ : (e (-v) : ℝ) < e u := e.strictMono (by linarith)
      have h₂ : (e (-u) : ℝ) < e v := e.strictMono (by linarith)
      linarith
  refine ⟨fun x ↦ ((e (w x - t / 2) : ℝ) - e (-(w x - t / 2))) / 2, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · have h₁ := (e (w x - t / 2)).property
    have h₂ := (e (-(w x - t / 2))).property
    rw [abs_lt]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · rw [hw x y hxy, he]
    constructor <;> intro h <;> linarith

/-- **Adding an isolated or a dominating vertex**: if the graph induced on the complement of a
vertex `x` is a threshold graph and `x` is adjacent to no other vertex or to all of them, then
the graph is a threshold graph. -/
theorem IsThreshold.of_induce_compl_singleton {x : V} (h : (G.induce {x}ᶜ).IsThreshold)
    (hx : (∀ y, y ≠ x → ¬ G.Adj x y) ∨ (∀ y, y ≠ x → G.Adj x y)) : G.IsThreshold := by
  classical
  obtain ⟨w, hw₁, hw⟩ := h.exists_abs_lt_one
  -- The vertex `x` gets the weight `-1` if it is isolated and `1` if it is dominating.
  have key (c : ℝ) (hc : ∀ y (hy : y ≠ x), G.Adj x y ↔ 0 < c + w ⟨y, hy⟩) : G.IsThreshold := by
    refine ⟨fun y ↦ if hy : y = x then c else w ⟨y, hy⟩, 0, fun a b hab ↦ ?_⟩
    by_cases ha : a = x
    · subst ha
      simpa only [↓reduceDIte, hab.symm] using hc b hab.symm
    by_cases hb : b = x
    · subst hb
      simpa only [↓reduceDIte, ha, adj_comm, add_comm] using hc a ha
    · simpa only [ha, hb, ↓reduceDIte, comap_adj, Function.Embedding.subtype_apply] using
        hw ⟨a, ha⟩ ⟨b, hb⟩ (fun h ↦ hab (congrArg Subtype.val h))
  rcases hx with hx | hx
  · exact key (-1) fun y hy ↦ iff_of_false (hx y hy) (by linarith [(abs_lt.1 (hw₁ ⟨y, hy⟩)).2])
  · exact key 1 fun y hy ↦ iff_of_true (hx y hy) (by linarith [(abs_lt.1 (hw₁ ⟨y, hy⟩)).1])

end SimpleGraph
