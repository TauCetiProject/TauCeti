/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.SimpleGraph.SArc
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Ihara.Irreducible

/-!
# The shunting digraph of `s`-arcs

Let `s` be a natural number and `G` a simple graph. An `s`-arc `a` can be shunted onto an `s`-arc
`b` when `a` is the beginning and `b` the end of one `(s + 1)`-arc: `a` is pushed one step forward
onto `b`. The *shunting digraph* of `G` has the `s`-arcs as its vertices and an arrow from `a` to
`b` when `a` can be shunted onto `b`. For `s = 0` it is `G` itself with every edge replaced by its
two orientations, and for `s = 1` it is the digraph of non-backtracking steps between the darts
of `G`.

A finite connected graph of minimum degree at least `2` that is not a cycle has a strongly
connected shunting digraph for every `s`: every `s`-arc can be shunted, in finitely many steps, onto
every other. On a cycle this fails for `s ≥ 1`, since no `s`-arc can be shunted onto its reversal.
Being a cycle is expressed as being `2`-regular. For a finite connected graph this is the same, by
`SimpleGraph.exists_iso_cycleGraph` and `SimpleGraph.isRegularOfDegree_cycleGraph`. The failure for
`s ≥ 1` holds for every `2`-regular graph with at least one vertex, finite or not, connected or not.

## Main definitions

* `SimpleGraph.shuntDigraph G s`: the shunting digraph of the `s`-arcs of `G`.
* `SimpleGraph.shuntDigraphOneIso G`: the `1`-arcs under shunting are the darts under
  non-backtracking steps.

## Main results

* `SimpleGraph.shuntDigraph_adj_iff_isSArc_snoc`: `a` can be shunted onto `b` exactly when `a`
  extended by the last vertex of `b` is an `(s + 1)`-arc and `b` continues `a` without its first
  vertex.
* `SimpleGraph.shuntDigraph_zero_adj`, `SimpleGraph.shuntDigraph_one_adj`,
  `SimpleGraph.shuntDigraph_add_two_adj`: shunting for `s = 0`, for `s = 1` and for `s ≥ 2`. For
  `s ≥ 2` it only asks that `a` without its first vertex be `b` without its last.
* `SimpleGraph.shuntDigraph_smul_adj_smul`: automorphisms of `G` preserve shunting.
* `SimpleGraph.isStronglyConnected_shuntDigraph_zero_iff`,
  `SimpleGraph.isStronglyConnected_shuntDigraph_one_iff`: strong connectivity for `s = 0` is
  preconnectedness of `G`, and for `s = 1` it is reachability between darts by non-backtracking
  steps.
* `SimpleGraph.isStronglyConnected_shuntDigraph_add_two`,
  `SimpleGraph.isStronglyConnected_shuntDigraph_of_succ`: strong connectivity passes from `s` to
  `s + 1` for `s ≥ 1`, and from `s + 1` to `s` if every vertex has at least two neighbours.
* `SimpleGraph.isStronglyConnected_shuntDigraph`: the shunting digraph of a finite preconnected
  graph of minimum degree at least `2` that is not `2`-regular is strongly connected for every `s`.
* `SimpleGraph.not_isStronglyConnected_shuntDigraph_of_isRegularOfDegree_two`: for `s ≥ 1`, the
  shunting digraph of a `2`-regular graph with at least one vertex is not strongly connected.
* `SimpleGraph.isStronglyConnected_shuntDigraph_iff`: for a finite connected graph of minimum
  degree at least `2` and `s ≥ 1`, it is strongly connected exactly when the graph is not
  `2`-regular.

## Implementation notes

The proof of strong connectivity follows Godsil and Royle: the cases `s = 0` and `s = 1`, then
induction on `s`. For `s = 1` the theorem is the statement that every dart can be followed to every
dart by non-backtracking steps, which is proved with the irreducibility of the Hashimoto matrix. The
passage from `s ≥ 1` to `s + 1` lifts a sequence of shunts: a shunt between `s`-arcs is an
`(s + 1)`-arc, and two such shunts in succession are a shunt between `(s + 1)`-arcs. Godsil and
Royle lift through a lemma on homomorphisms of directed graphs. Here the lift is done directly for
shunts.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §4.2: the shunting digraph; Theorem 4.2.2, p. 62: strong connectivity for connected graphs
  of minimum degree `2` that are not cycles, by induction on `s` from the cases `s = 0` and `s = 1`;
  Lemma 4.2.1: the lifting of paths used in the induction. The failure for `2`-regular graphs and
  `s ≥ 1`, and the equivalence that follows from it, are not taken from there.
-/

public section

open Relation

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s : ℕ}

/-! ### Shunting -/

variable (G s) in
/-- The shunting digraph of the `s`-arcs of `G`: there is an arrow from `a` to `b` when some
`(s + 1)`-arc becomes `a` on dropping its last vertex and `b` on dropping its first vertex. -/
def shuntDigraph : Digraph (G.sArcs s) where
  Adj a b := ∃ c : Fin (s + 2) → V, G.IsSArc (s + 1) c ∧ Fin.init c = a.val ∧ Fin.tail c = b.val

/-- Unfolding `SimpleGraph.shuntDigraph`: `a` can be shunted onto `b` exactly when some
`(s + 1)`-arc becomes `a` on dropping its last vertex and `b` on dropping its first vertex. -/
theorem shuntDigraph_adj {a b : G.sArcs s} : (G.shuntDigraph s).Adj a b ↔
    ∃ c : Fin (s + 2) → V, G.IsSArc (s + 1) c ∧ Fin.init c = a.val ∧ Fin.tail c = b.val :=
  Iff.rfl

/-- An `s`-arc `a` can be shunted onto `b` exactly when `a` extended by the last vertex of `b` is
an `(s + 1)`-arc and every vertex of `a` but the first is the preceding vertex of `b`. -/
theorem shuntDigraph_adj_iff_isSArc_snoc {a b : G.sArcs s} : (G.shuntDigraph s).Adj a b ↔
    G.IsSArc (s + 1) (Fin.snoc a.val (b.val (Fin.last s))) ∧
      ∀ i : Fin s, a.val i.succ = b.val i.castSucc := by
  rw [shuntDigraph_adj]
  constructor
  · rintro ⟨c, hc, ha, hb⟩
    have ha' (i : Fin (s + 1)) : a.val i = c i.castSucc := by rw [← ha, Fin.init_def]
    have hb' (i : Fin (s + 1)) : b.val i = c i.succ := by rw [← hb, Fin.tail_def]
    refine ⟨?_, fun i => by rw [ha', hb', Fin.succ_castSucc]⟩
    rwa [hb', Fin.succ_last, ← ha, Fin.snoc_init_self]
  · rintro ⟨hc, hab⟩
    refine ⟨_, hc, Fin.init_snoc _ _, funext fun i => ?_⟩
    simp only [Fin.tail_def]
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_last]
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, hab]

/-- A `0`-arc can be shunted onto another exactly when their vertices are adjacent. -/
@[simp]
theorem shuntDigraph_zero_adj {a b : G.sArcs 0} :
    (G.shuntDigraph 0).Adj a b ↔ G.Adj (a.val 0) (b.val 0) := by
  simp [shuntDigraph_adj_iff_isSArc_snoc, isSArc_snoc_iff]

/-- A `1`-arc can be shunted onto another exactly when it ends where the other starts and does not
start where the other ends. -/
@[simp]
theorem shuntDigraph_one_adj {a b : G.sArcs 1} :
    (G.shuntDigraph 1).Adj a b ↔ a.val 1 = b.val 0 ∧ a.val 0 ≠ b.val 1 := by
  have ha := mem_sArcs.1 a.property
  have hb := (isSArc_one_iff _).1 (mem_sArcs.1 b.property)
  rw [shuntDigraph_adj_iff_isSArc_snoc, isSArc_snoc_iff, Fin.forall_fin_one, Fin.forall_fin_two]
  refine ⟨fun ⟨⟨_, _, hne, _⟩, hab⟩ => ⟨hab, hne rfl⟩, fun ⟨hab, hne⟩ => ⟨⟨ha, ?_, ?_⟩, hab⟩⟩
  · exact hab ▸ hb
  · simpa using hne

/-- For `s ≥ 2`, an `s`-arc can be shunted onto another exactly when dropping its first vertex and
dropping the last vertex of the other give the same `(s - 1)`-arc. -/
@[simp]
theorem shuntDigraph_add_two_adj {a b : G.sArcs (s + 2)} :
    (G.shuntDigraph (s + 2)).Adj a b ↔ Fin.tail a.val = Fin.init b.val := by
  have ha := mem_sArcs.1 a.property
  have hb := mem_sArcs.1 b.property
  rw [shuntDigraph_adj_iff_isSArc_snoc, isSArc_snoc_iff]
  simp only [funext_iff, Fin.tail_def, Fin.init_def]
  refine ⟨And.right, fun h => ⟨⟨ha, ?_, fun i hi => ?_⟩, h⟩⟩
  · rw [← Fin.succ_last, h]
    exact hb.adj (Fin.last _)
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show i ≠ 0 by rintro rfl; simp at hi)
    rw [h]
    exact hb.ne (by simpa using hi.symm)

/-- An automorphism of `G` preserves and reflects shunting of `s`-arcs. -/
@[simp]
theorem shuntDigraph_smul_adj_smul (φ : G ≃g G) {a b : G.sArcs s} :
    (G.shuntDigraph s).Adj (φ • a) (φ • b) ↔ (G.shuntDigraph s).Adj a b := by
  have hsmul (c : G.sArcs s) : (φ • c).val = φ ∘ c.val := by
    ext i
    simp
  rw [shuntDigraph_adj_iff_isSArc_snoc, shuntDigraph_adj_iff_isSArc_snoc, hsmul, hsmul,
    Function.comp_apply, ← Fin.comp_snoc, Iso.isSArc_comp_iff]
  simp

variable (G) in
/-- The `1`-arcs of `G` correspond to its darts, and a `1`-arc can be shunted onto another exactly
when the dart of the second follows that of the first without backtracking. -/
def shuntDigraphOneIso : (G.shuntDigraph 1).Adj ≃r G.NonBacktrackingDartAdj where
  toFun a := ⟨(a.val 0, a.val 1), (isSArc_one_iff _).1 (mem_sArcs.1 a.property)⟩
  invFun d := ⟨![d.fst, d.snd], mem_sArcs.2 ((isSArc_one_iff _).2 (by simp))⟩
  left_inv a := by ext i; fin_cases i <;> simp
  right_inv d := by ext <;> simp
  map_rel_iff' := by simp [nonBacktrackingDartAdj_iff, ne_comm]

/-- The dart of a `1`-arc `a` runs from `a 0` to `a 1`. -/
@[simp]
theorem shuntDigraphOneIso_apply_toProd (a : G.sArcs 1) :
    (G.shuntDigraphOneIso a).toProd = (a.val 0, a.val 1) :=
  (rfl)

/-- The `1`-arc of a dart consists of its start and its end. -/
@[simp]
theorem coe_shuntDigraphOneIso_symm_apply (d : G.Dart) :
    ((G.shuntDigraphOneIso.symm d : G.sArcs 1) : Fin 2 → V) = ![d.fst, d.snd] :=
  (rfl)

/-! ### Strong connectivity for different lengths -/

/-- The shunting digraph of the `0`-arcs is strongly connected exactly when the graph is
preconnected. -/
theorem isStronglyConnected_shuntDigraph_zero_iff :
    @Quiver.IsStronglyConnected (G.sArcs 0) ⟨(G.shuntDigraph 0).AdjHom⟩ ↔ G.Preconnected := by
  let f (v : V) : G.sArcs 0 := ⟨fun _ => v, mem_sArcs.2 (isSArc_zero _)⟩
  have hf : Function.Surjective f := fun a =>
    ⟨a.val 0, Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])⟩
  rw [Digraph.isStronglyConnected_iff, hf.forall₂]
  refine forall₂_congr fun u v => ?_
  rw [reachable_iff_reflTransGen]
  exact ⟨fun h => h.lift (fun a => a.val 0) fun _ _ => shuntDigraph_zero_adj.1,
    fun h => h.lift f fun _ _ => shuntDigraph_zero_adj.2⟩

/-- The shunting digraph of the `1`-arcs is strongly connected exactly when every dart can be
followed to every dart by non-backtracking steps. -/
theorem isStronglyConnected_shuntDigraph_one_iff :
    @Quiver.IsStronglyConnected (G.sArcs 1) ⟨(G.shuntDigraph 1).AdjHom⟩ ↔
      ∀ d d' : G.Dart, ReflTransGen G.NonBacktrackingDartAdj d d' := by
  rw [Digraph.isStronglyConnected_iff, G.shuntDigraphOneIso.symm.surjective.forall₂]
  refine forall₂_congr fun d d' => ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [Function.onFun, RelIso.apply_symm_apply] using
      h.lift G.shuntDigraphOneIso fun _ _ => G.shuntDigraphOneIso.map_rel_iff.2
  · exact h.lift G.shuntDigraphOneIso.symm fun _ _ => G.shuntDigraphOneIso.symm.map_rel_iff.2

/-- Shunts of the `(s + 1)`-arc left when an `(s + 2)`-arc `a` drops its first vertex lift to
shunts of `a`: the lifting of paths in the proof of Godsil–Royle, Theorem 4.2.2. -/
private theorem exists_reflTransGen_shuntDigraph_tail_eq {a : G.sArcs (s + 2)}
    {x y : G.sArcs (s + 1)} (ha : Fin.tail a.val = x.val)
    (h : ReflTransGen (G.shuntDigraph (s + 1)).Adj x y) :
    ∃ c, ReflTransGen (G.shuntDigraph (s + 2)).Adj a c ∧ Fin.tail c.val = y.val := by
  induction h with
  | refl => exact ⟨a, .refl, ha⟩
  | tail _ hyz ih =>
    obtain ⟨c, hac, hc⟩ := ih
    obtain ⟨e, he, hey, hez⟩ := shuntDigraph_adj.1 hyz
    exact ⟨⟨e, mem_sArcs.2 he⟩, hac.tail (shuntDigraph_add_two_adj.2 (hc.trans hey.symm)), hez⟩

/-- If the shunting digraph of the `(s + 1)`-arcs is strongly connected, so is that of the
`(s + 2)`-arcs. This is the induction step in the proof of Godsil–Royle, Theorem 4.2.2. The step
from `0`-arcs to `1`-arcs is not covered: it fails on a cycle. -/
theorem isStronglyConnected_shuntDigraph_add_two
    (h : @Quiver.IsStronglyConnected (G.sArcs (s + 1)) ⟨(G.shuntDigraph (s + 1)).AdjHom⟩) :
    @Quiver.IsStronglyConnected (G.sArcs (s + 2)) ⟨(G.shuntDigraph (s + 2)).AdjHom⟩ := by
  rw [Digraph.isStronglyConnected_iff] at h ⊢
  intro a b
  have ha : G.IsSArc (s + 1) (Fin.tail a.val) := by
    simpa only [Fin.tail_def] using (mem_sArcs.1 a.property).tail
  -- shunt `a` until its last `s + 2` vertices are the first `s + 2` vertices of `b`
  obtain ⟨c, hac, hc⟩ := exists_reflTransGen_shuntDigraph_tail_eq
    (x := ⟨_, mem_sArcs.2 ha⟩) rfl (h _ ⟨_, mem_sArcs.2 (mem_sArcs.1 b.property).init⟩)
  exact hac.tail (shuntDigraph_add_two_adj.2 hc)

/-- If every vertex has at least two neighbours and the shunting digraph of the `(s + 1)`-arcs is
strongly connected, so is that of the `s`-arcs. -/
theorem isStronglyConnected_shuntDigraph_of_succ (hG : ∀ v, (G.neighborSet v).Nontrivial)
    (h : @Quiver.IsStronglyConnected (G.sArcs (s + 1)) ⟨(G.shuntDigraph (s + 1)).AdjHom⟩) :
    @Quiver.IsStronglyConnected (G.sArcs s) ⟨(G.shuntDigraph s).AdjHom⟩ := by
  rw [Digraph.isStronglyConnected_iff] at h ⊢
  -- dropping the last vertex maps the `(s + 1)`-arcs onto the `s`-arcs and preserves shunting
  let f (a : G.sArcs (s + 1)) : G.sArcs s :=
    ⟨Fin.init a.val, mem_sArcs.2 (mem_sArcs.1 a.property).init⟩
  have hf : Function.Surjective f := fun a => by
    obtain ⟨v, hv⟩ := (mem_sArcs.1 a.property).exists_isSArc_snoc (hG _)
    exact ⟨⟨_, mem_sArcs.2 hv⟩, Subtype.ext (Fin.init_snoc (α := fun _ => V) v a.val)⟩
  refine hf.forall₂.2 fun a b => (h a b).lift f fun a b hab => ?_
  obtain ⟨c, -, ha, hb⟩ := shuntDigraph_adj.1 hab
  refine shuntDigraph_adj.2 ⟨a.val, mem_sArcs.1 a.property, rfl, ?_⟩
  rw [← ha, Fin.tail_init_eq_init_tail, hb]

/-! ### Strong connectivity and `2`-regular graphs -/

/-- **Godsil–Royle, Theorem 4.2.2.** In a finite preconnected graph in which every vertex has
degree at least `2` and which is not `2`-regular, that is, not a cycle, the shunting digraph of the
`s`-arcs is strongly connected for every `s`. Finiteness cannot be dropped: in the infinite
`3`-regular tree no `1`-arc can be shunted, in any number of steps, onto its reversal. -/
theorem isStronglyConnected_shuntDigraph [Finite V] [G.LocallyFinite] (hc : G.Preconnected)
    (h2 : ∀ v, 2 ≤ G.degree v) (hn : ¬ G.IsRegularOfDegree 2) (s : ℕ) :
    @Quiver.IsStronglyConnected (G.sArcs s) ⟨(G.shuntDigraph s).AdjHom⟩ := by
  classical
  have := Fintype.ofFinite V
  cases s with
  | zero => exact isStronglyConnected_shuntDigraph_zero_iff.2 hc
  | succ s =>
    induction s with
    | zero =>
      -- `convert` identifies the given `Fintype` instances on the neighbour sets with those
      -- derived from `Fintype V`
      have he := card_mul_lt_two_mul_card_edgeFinset (G := G) (d := 2)
        (fun v => by convert h2 v) fun h => hn fun v => by convert h v
      exact isStronglyConnected_shuntDigraph_one_iff.2 fun d d' =>
        (transGen_nonBacktrackingDartAdj_of_preconnected hc (transGen_nonBacktrackingDartAdj_symm
          hc (fun v => by convert h2 v) (by omega)) d d').to_reflTransGen
    | succ s ih => exact isStronglyConnected_shuntDigraph_add_two ih

/-- For `s ≥ 1`, the shunting digraph of the `s`-arcs of a `2`-regular graph with at least one
vertex is not strongly connected. The graph need not be finite or connected. -/
theorem not_isStronglyConnected_shuntDigraph_of_isRegularOfDegree_two [G.LocallyFinite]
    [Nonempty V] (hG : G.IsRegularOfDegree 2) (hs : s ≠ 0) :
    ¬ @Quiver.IsStronglyConnected (G.sArcs s) ⟨(G.shuntDigraph s).AdjHom⟩ := by
  intro h
  have h1 : @Quiver.IsStronglyConnected (G.sArcs 1) ⟨(G.shuntDigraph 1).AdjHom⟩ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    induction s with
    | zero => exact h
    | succ s ih =>
      exact ih s.succ_ne_zero (isStronglyConnected_shuntDigraph_of_succ
        (fun v => (neighborSet_nontrivial_iff_one_lt_degree v).2 (hG v).ge) h)
  -- on a `2`-regular graph no dart can be followed to its reversal
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).1 (two_pos.trans_le (hG v).ge)
  let d : G.Dart := ⟨(v, w), hvw⟩
  exact not_transGen_nonBacktrackingDartAdj_symm_of_isRegularOfDegree_two hG d <|
    (reflTransGen_iff_eq_or_transGen.1
      (isStronglyConnected_shuntDigraph_one_iff.1 h1 d d.symm)).resolve_left d.ne_symm.symm

/-- For `s ≥ 1` and a finite connected graph in which every vertex has degree at least `2`, the
shunting digraph of the `s`-arcs is strongly connected exactly when the graph is not `2`-regular,
that is, not a cycle. -/
theorem isStronglyConnected_shuntDigraph_iff [Finite V] [G.LocallyFinite] (hc : G.Connected)
    (h2 : ∀ v, 2 ≤ G.degree v) (hs : s ≠ 0) :
    @Quiver.IsStronglyConnected (G.sArcs s) ⟨(G.shuntDigraph s).AdjHom⟩ ↔
      ¬ G.IsRegularOfDegree 2 := by
  have := hc.nonempty
  exact ⟨fun h hG => not_isStronglyConnected_shuntDigraph_of_isRegularOfDegree_two hG hs h,
    fun hn => isStronglyConnected_shuntDigraph hc.preconnected h2 hn s⟩

/-- In the complete graph on four vertices, every `s`-arc can be shunted onto every other in
finitely many steps. -/
example (s : ℕ) : @Quiver.IsStronglyConnected ((⊤ : SimpleGraph (Fin 4)).sArcs s)
    ⟨((⊤ : SimpleGraph (Fin 4)).shuntDigraph s).AdjHom⟩ :=
  isStronglyConnected_shuntDigraph preconnected_top (by simp) (fun h => by simpa using h 0) s

/-- On the cycle of length five this fails for every `s ≥ 1`. -/
example (hs : s ≠ 0) : ¬ @Quiver.IsStronglyConnected ((cycleGraph 5).sArcs s)
    ⟨((cycleGraph 5).shuntDigraph s).AdjHom⟩ :=
  not_isStronglyConnected_shuntDigraph_of_isRegularOfDegree_two
    (isRegularOfDegree_cycleGraph (by simp)) hs

end SimpleGraph
