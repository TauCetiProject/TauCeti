/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import TauCeti.Combinatorics.SimpleGraph.Arborescence
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition

/-!
# The first-entrance tree of a path

For a path `ω : ℕ → V` in a finite type, every vertex `u ≠ ω 0` that the path visits is entered
for the first time at some time `τ_u ≥ 1`, coming from the vertex `ω (τ_u - 1)`. The
*first-entrance tree* of `ω` is the set of the pairs `s(u, ω (τ_u - 1))` over these vertices.
Equivalently, it is the set of the pairs `s(ω (n + 1), ω n)` over the times `n` at which the path
steps to a vertex it has not visited before.

When the path visits every vertex, the first-entrance tree is a tree on the whole vertex type: the
vertex from which the path first enters `u` was visited before `u`, so following these pairs back
from any vertex leads to `ω 0`. So these pairs are the edges of the arborescence that sends each
vertex `u ≠ ω 0` to `ω (τ_u - 1)`, with the directions forgotten. If moreover each move of the
path is along an edge of a graph `G`, the first-entrance tree is a spanning tree of `G`. The
first-entrance tree is a measurable function of the path, for the product σ-algebra on `ℕ → V`.

The first-entrance tree also arises by moving the root of a tree. Start from any spanning tree `T`,
and move its root back along the path from time `n` to time `0`, one `SimpleGraph.treeStep` at a
time (`Finset.treeStepBack`). The step from `ω (k + 1)` to `ω k` makes `ω k` the parent of
`ω (k + 1)`, and the steps after it change this parent only if the path visits `ω (k + 1)` before
time `k + 1`. So if the path has visited every vertex by time `n`, the result is the first-entrance
tree of the path, whatever `T` was.

For the random walk of a connected electrical network, the Aldous–Broder theorem says that the
first-entrance tree has the law of the weighted uniform spanning tree.

## Main definitions

* `TauCeti.firstEntranceTree`: the first-entrance tree of a path.
* `Finset.treeStepBack`: the edge set obtained by moving the root of a tree back along a path.

## Main results

* `TauCeti.mem_firstEntranceTree`: the pairs of the first-entrance tree are the pairs
  `s(ω (n + 1), ω n)` at the times `n` at which the path enters a new vertex.
* `TauCeti.firstEntranceTree_congr`: the first-entrance tree of a path depends only on the path up
  to the time by which it has visited every vertex.
* `TauCeti.firstEntranceTree_comp`: a path that stays put for some steps has the same first-entrance
  tree as the path without these steps.
* `TauCeti.firstEntranceTree_eq_image`: for a path visiting every vertex, the first-entrance tree is
  the image of the vertices other than `ω 0` under `u ↦ s(u, ω (τ_u - 1))`.
* `TauCeti.isTree_firstEntranceTree`: the first-entrance tree of a path visiting every vertex is a
  tree.
* `TauCeti.firstEntranceTree_mem_spanningTrees`: the first-entrance tree of a path visiting every
  vertex and moving along the edges of `G` is a spanning tree of `G`.
* `Finset.treeStepBack_mem_spanningTrees`: moving the root back along the edges of `G` takes
  spanning trees of `G` to spanning trees of `G`.
* `Finset.treeStepBack_eq_firstEntranceTree`: moving the root of any spanning tree back along a
  path that has visited every vertex gives the first-entrance tree of the path.
* `TauCeti.measurable_firstEntranceTree`, `Finset.measurable_treeStepBack`: these edge sets are
  measurable functions of the path.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4.
* D. J. Aldous, The random walk construction of uniform spanning trees and uniform labelled trees,
  *SIAM Journal on Discrete Mathematics* 3 (1990), 450–465.
* A. Z. Broder, Generating random spanning trees, *30th Annual Symposium on Foundations of
  Computer Science* (1989), 442–447.
-/

public section

open Finset MeasureTheory SimpleGraph

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The first-entrance tree of a path `ω : ℕ → V`: for every vertex `u ≠ ω 0` that the path visits,
the pair joining `u` to the state `ω (τ_u - 1)` just before the first visit `τ_u` to `u`. -/
noncomputable def firstEntranceTree (ω : ℕ → V) : Finset (Sym2 V) :=
  univ.biUnion fun u =>
    if h : ∃ n, ω n = u then (if u = ω 0 then ∅ else {s(u, ω (Nat.find h - 1))}) else ∅

/-- **The pairs of the first-entrance tree.** A pair lies in the first-entrance tree of `ω` exactly
when it is `s(ω (n + 1), ω n)` for a time `n` at which the path steps to a vertex it has not
visited before. -/
theorem mem_firstEntranceTree {ω : ℕ → V} {e : Sym2 V} :
    e ∈ firstEntranceTree ω ↔ ∃ n, (∀ k ≤ n, ω k ≠ ω (n + 1)) ∧ s(ω (n + 1), ω n) = e := by
  classical
  simp only [firstEntranceTree, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩
    by_cases h : ∃ n, ω n = u
    · by_cases hu0 : u = ω 0
      · simp [hu0] at hu
      · simp only [h, hu0, ↓reduceDIte, ↓reduceIte, mem_singleton] at hu
        -- The first visit to `u` is at a positive time `n + 1`.
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero
          fun h0 => hu0 (((Nat.find_eq_zero h).1 h0).symm)
        have hspec : ω (n + 1) = u := hn ▸ Nat.find_spec h
        refine ⟨n, fun k hk hk' => Nat.find_min h (by omega : k < Nat.find h) (hk'.trans hspec),
          ?_⟩
        rw [hu, hspec, hn, Nat.add_sub_cancel]
    · simp [h] at hu
  · rintro ⟨n, hnew, rfl⟩
    have h : ∃ m, ω m = ω (n + 1) := ⟨n + 1, rfl⟩
    have hfind : Nat.find h = n + 1 :=
      (Nat.find_eq_iff h).2 ⟨rfl, fun k hk => hnew k (by omega)⟩
    refine ⟨ω (n + 1), ?_⟩
    simp [h, hfind, (hnew 0 (Nat.zero_le n)).symm]

/-- A constant path has the empty first-entrance tree. -/
@[simp]
theorem firstEntranceTree_const (x : V) : firstEntranceTree (fun _ : ℕ => x) = ∅ :=
  eq_empty_of_forall_notMem fun _ he => by
    obtain ⟨n, hnew, -⟩ := mem_firstEntranceTree.1 he
    exact hnew 0 (Nat.zero_le n) rfl

omit [Fintype V] [DecidableEq V] in
/-- A path that has visited every vertex by time `m` enters no new vertex after time `m`. -/
private theorem lt_of_forall_ne {ω : ℕ → V} {m n : ℕ} (hcover : ∀ u, ∃ k ≤ m, ω k = u)
    (hnew : ∀ k ≤ n, ω k ≠ ω (n + 1)) : n < m := by
  obtain ⟨k, hk, hku⟩ := hcover (ω (n + 1))
  by_contra hmn
  exact hnew k (by omega) hku

/-- **The first-entrance tree depends only on the path up to its cover time.** If `ω` has visited
every vertex by time `m` and `ω'` agrees with `ω` up to time `m`, they have the same first-entrance
tree. -/
theorem firstEntranceTree_congr {ω ω' : ℕ → V} {m : ℕ} (hcover : ∀ u, ∃ k ≤ m, ω k = u)
    (h : ∀ n ≤ m, ω' n = ω n) : firstEntranceTree ω' = firstEntranceTree ω := by
  have hcover' : ∀ u, ∃ k ≤ m, ω' k = u := fun u =>
    (hcover u).imp fun k ⟨hk, hku⟩ => ⟨hk, (h k hk).trans hku⟩
  ext e
  simp only [mem_firstEntranceTree]
  constructor
  · rintro ⟨n, hnew, rfl⟩
    have hn := lt_of_forall_ne hcover' hnew
    refine ⟨n, fun k hk => ?_, by rw [h (n + 1) hn, h n (by omega)]⟩
    rw [← h k (by omega), ← h (n + 1) hn]
    exact hnew k hk
  · rintro ⟨n, hnew, rfl⟩
    have hn := lt_of_forall_ne hcover hnew
    refine ⟨n, fun k hk => ?_, by rw [h (n + 1) hn, h n (by omega)]⟩
    rw [h k (by omega), h (n + 1) hn]
    exact hnew k hk

/-- **Staying put does not change the first-entrance tree.** If `φ` is monotone and surjective, the
path `ω ∘ φ` visits the states of `ω` in the same order, but may stay at each of them for several
steps. It has the same first-entrance tree as `ω`. -/
theorem firstEntranceTree_comp {φ : ℕ → ℕ} (hφ : Monotone φ) (hφ' : Function.Surjective φ)
    (ω : ℕ → V) : firstEntranceTree (ω ∘ φ) = firstEntranceTree ω := by
  -- At each step the time change `φ` stays put or advances by one.
  have hstep (n : ℕ) : φ (n + 1) ≤ φ n + 1 := by
    obtain ⟨m, hm⟩ := hφ' (φ n + 1)
    have hnm : n < m := hφ.reflect_lt (by omega)
    exact (hφ hnm).trans_eq hm
  ext e
  simp only [mem_firstEntranceTree, Function.comp_apply]
  constructor
  · rintro ⟨n, hnew, rfl⟩
    -- The path `ω ∘ φ` moves at time `n`, so `φ` advances there.
    have hne : φ (n + 1) ≠ φ n := fun h => hnew n le_rfl (by rw [h])
    have hn : φ (n + 1) = φ n + 1 := by
      have := hφ (Nat.le_add_right n 1)
      have := hstep n
      omega
    refine ⟨φ n, fun k hk => ?_, by rw [hn]⟩
    obtain ⟨j, rfl⟩ := hφ' k
    rw [← hn]
    have hj : j < n + 1 := hφ.reflect_lt (by omega)
    exact hnew j (by omega)
  · rintro ⟨m, hnew, rfl⟩
    -- Take the first time at which `φ` reaches `m + 1`.
    classical
    have hm := Nat.find_spec (hφ' (m + 1))
    obtain ⟨n, hn⟩ : ∃ n, Nat.find (hφ' (m + 1)) = n + 1 := by
      refine Nat.exists_eq_add_one_of_ne_zero fun h0 => ?_
      obtain ⟨j, hj⟩ := hφ' 0
      have := hφ j.zero_le
      rw [h0] at hm
      omega
    rw [hn] at hm
    have hlt : φ n ≠ m + 1 := Nat.find_min (hφ' (m + 1)) (by omega)
    have hnm : φ n = m := by
      have := hφ (Nat.le_add_right n 1)
      have := hstep n
      omega
    refine ⟨n, fun k hk => ?_, by rw [hm, hnm]⟩
    rw [hm]
    exact hnew _ (hnm ▸ hφ hk)

section Covering

variable {ω : ℕ → V}

/-- **The first-entrance tree of a covering path.** For a path visiting every vertex, the
first-entrance tree consists of the pairs `s(u, ω (τ_u - 1))` over the vertices `u ≠ ω 0`, where
`τ_u` is the first time the path visits `u`. -/
theorem firstEntranceTree_eq_image (hcover : ∀ u, ∃ n, ω n = u) :
    firstEntranceTree ω =
      (univ.erase (ω 0)).image fun u => s(u, ω (Nat.find (hcover u) - 1)) := by
  classical
  ext e
  simp only [firstEntranceTree, mem_biUnion, mem_univ, true_and, mem_image, mem_erase]
  refine exists_congr fun u => ?_
  by_cases hu0 : u = ω 0
  · simp [hu0]
  · simp only [hcover u, hu0, ↓reduceDIte, ↓reduceIte, mem_singleton]
    simp [hu0, eq_comm]

omit [Fintype V] in
/-- The vertex from which a covering path first enters `u ≠ ω 0` is visited before `u`. -/
private theorem find_lt_find (hcover : ∀ u, ∃ n, ω n = u) {u : V} (hu : u ≠ ω 0) :
    Nat.find (hcover (ω (Nat.find (hcover u) - 1))) < Nat.find (hcover u) := by
  have hpos : Nat.find (hcover u) ≠ 0 := fun h0 => hu ((Nat.find_eq_zero _).1 h0).symm
  exact (Nat.find_min' (hcover _) rfl).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hpos) Nat.one_pos)

/-- **The first-entrance tree is a tree.** The first-entrance tree of a path visiting every vertex
spans a tree on the whole vertex type. -/
theorem isTree_firstEntranceTree (hcover : ∀ u, ∃ n, ω n = u) :
    (fromEdgeSet (firstEntranceTree ω : Set (Sym2 V))).IsTree := by
  set p : V → V := fun u => ω (Nat.find (hcover u) - 1)
  -- The parent map `p` is an arborescence converging to `ω 0`: it fixes `ω 0`, and every other
  -- vertex is first visited after its parent, so iterating `p` reaches `ω 0`.
  have hp : IsArborescence (ω 0) p :=
    isArborescence_of_forall_lt (d := fun u => Nat.find (hcover u))
      (by simp [p, (Nat.find_eq_zero (hcover (ω 0))).2 rfl]) fun _ hu => find_lt_find hcover hu
  -- The first-entrance tree is the parent graph of `p`.
  convert hp.isTree_parentGraph using 1
  ext a b
  simp only [fromEdgeSet_adj, firstEntranceTree_eq_image hcover, coe_image, coe_erase, coe_univ,
    Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, Sym2.eq_iff,
    parentGraph_adj]
  constructor
  · rintro ⟨⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hab⟩
    exacts [⟨hab, .inl ⟨hx, rfl⟩⟩, ⟨hab, .inr ⟨hx, rfl⟩⟩]
  · rintro ⟨hab, ⟨ha, rfl⟩ | ⟨hb, rfl⟩⟩
    exacts [⟨⟨a, ha, .inl ⟨rfl, rfl⟩⟩, hab⟩, ⟨⟨b, hb, .inr ⟨rfl, rfl⟩⟩, hab⟩]

/-- **The first-entrance tree of a walk on a graph.** If a path visits every vertex and each of its
moves joins two adjacent vertices of `G`, its first-entrance tree is a spanning tree of `G`. -/
theorem firstEntranceTree_mem_spanningTrees {G : SimpleGraph V} [Fintype G.edgeSet]
    (hcover : ∀ u, ∃ n, ω n = u) (hstep : ∀ n, ω n ≠ ω (n + 1) → G.Adj (ω n) (ω (n + 1))) :
    firstEntranceTree ω ∈ G.spanningTrees := by
  refine mem_spanningTrees.2 ⟨fun e he => ?_, isTree_firstEntranceTree hcover⟩
  obtain ⟨n, hnew, rfl⟩ := mem_firstEntranceTree.1 he
  exact mem_edgeFinset.2 (G.mem_edgeSet.2 (hstep n (hnew n le_rfl)).symm)

end Covering

section TreeStepBack

omit [Fintype V]

/-- The edge set obtained from `T` by moving its root back along the path `ω` from time `n` to
time `0`: through `ω n, ω (n - 1), …, ω 0`, one `SimpleGraph.treeStep` at a time. This is the
backward composition `TauCeti.Probability.backwardMap` of the steps from `ω (k + 1)` to `ω k`. -/
noncomputable def _root_.Finset.treeStepBack (T : Finset (Sym2 V)) (n : ℕ) (ω : ℕ → V) :
    Finset (Sym2 V) :=
  Probability.backwardMap (fun S (q : V × V) => treeStep S q.1 q.2) (fun k => (ω (k + 1), ω k)) n T

/-- Moving the root back from time `0` changes nothing. -/
@[simp]
theorem _root_.Finset.treeStepBack_zero (T : Finset (Sym2 V)) (ω : ℕ → V) :
    T.treeStepBack 0 ω = T := by
  rw [treeStepBack, Probability.backwardMap_zero, id]

/-- To move the root back from time `n + 1`, move it back to time `1`, that is, along the path seen
from time `1`, and then from `ω 1` to `ω 0`. -/
theorem _root_.Finset.treeStepBack_succ (T : Finset (Sym2 V)) (n : ℕ) (ω : ℕ → V) :
    T.treeStepBack (n + 1) ω =
      treeStep (T.treeStepBack n fun k => ω (k + 1)) (ω 1) (ω 0) := by
  rw [treeStepBack, Probability.backwardMap_succ', treeStepBack]

/-- Moving the root of a spanning tree of `G` back along a path whose moves are along edges of `G`
gives a spanning tree of `G`. -/
theorem _root_.Finset.treeStepBack_mem_spanningTrees {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees) {n : ℕ} {ω : ℕ → V}
    (hstep : ∀ k < n, ω k ≠ ω (k + 1) → G.Adj (ω k) (ω (k + 1))) :
    T.treeStepBack n ω ∈ G.spanningTrees := by
  induction n generalizing ω with
  | zero => rwa [treeStepBack_zero]
  | succ n ih =>
    have h := ih (ω := fun k => ω (k + 1)) fun k hk => hstep (k + 1) (by omega)
    rw [treeStepBack_succ]
    by_cases h01 : ω 0 = ω 1
    · rwa [h01, treeStep_self]
    · exact treeStep_mem_spanningTrees h (hstep 0 n.succ_pos h01).symm

end TreeStepBack

/-- Oriented towards `ω 0`, the tree obtained from a spanning tree by moving its root back from time
`n` along `ω` sends every vertex that `ω` first visits at a time `k + 1 ≤ n` to `ω k`. -/
private theorem exists_isArborescence_treeStepBack {T : Finset (Sym2 V)}
    (hT : T ∈ (⊤ : SimpleGraph V).spanningTrees) (n : ℕ) (ω : ℕ → V) :
    ∃ p, IsArborescence (ω 0) p ∧
      (univ.erase (ω 0)).image (fun v => s(v, p v)) = T.treeStepBack n ω ∧
      ∀ k < n, (∀ j ≤ k, ω j ≠ ω (k + 1)) → p (ω (k + 1)) = ω k := by
  induction n generalizing ω with
  | zero =>
    obtain ⟨p, ⟨hp, -⟩, hpT⟩ := ((⊤ : SimpleGraph V).bijOn_image_spanningTrees (ω 0)).surjOn hT
    exact ⟨p, hp, by simpa using hpT, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp, hpT, hpω⟩ := ih fun k => ω (k + 1)
    refine ⟨_, hp.update_update (ω 0), ?_, fun k hk hnew => ?_⟩
    · rw [treeStepBack_succ, ← hpT]
      exact (hp.treeStep_image (ω 0)).symm
    · have h0 : ω (k + 1) ≠ ω 0 := (hnew 0 k.zero_le).symm
      cases k with
      | zero => simp [h0]
      | succ k =>
        -- The vertex is also new for the path seen from time `1`, where it keeps its parent.
        have h1 : ω (k + 1 + 1) ≠ ω 1 := (hnew 1 (by omega)).symm
        simpa [h0, h1] using hpω k (by omega) fun j hj => hnew (j + 1) (by omega)

/-- **Moving the root back along a covering path gives the first-entrance tree.** If the path `ω`
has visited every vertex by time `n`, then moving the root of any spanning tree `T` back from time
`n` along `ω` gives the first-entrance tree of `ω`: nothing is left of the tree `T`. -/
theorem _root_.Finset.treeStepBack_eq_firstEntranceTree {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees) {n : ℕ} {ω : ℕ → V}
    (hcover : ∀ u, ∃ k ≤ n, ω k = u) : T.treeStepBack n ω = firstEntranceTree ω := by
  replace hT : T ∈ (⊤ : SimpleGraph V).spanningTrees := spanningTrees_mono le_top hT
  obtain ⟨p, -, hpT, hpω⟩ := exists_isArborescence_treeStepBack hT n ω
  have h₁ := treeStepBack_mem_spanningTrees hT (n := n) (ω := ω) fun _ _ h => h
  have h₂ : firstEntranceTree ω ∈ (⊤ : SimpleGraph V).spanningTrees :=
    firstEntranceTree_mem_spanningTrees (fun u => (hcover u).imp fun _ h => h.2) fun _ h => h
  -- Both are spanning trees, so it is enough to compare them in one direction.
  refine (eq_of_subset_of_card_le (fun e he => ?_) ?_).symm
  · obtain ⟨k, hnew, rfl⟩ := mem_firstEntranceTree.1 he
    rw [← hpT, ← hpω k (lt_of_forall_ne hcover hnew) hnew]
    exact mem_image_of_mem _ (mem_erase.2 ⟨(hnew 0 k.zero_le).symm, mem_univ _⟩)
  · have := card_add_one_of_mem_spanningTrees h₁
    have := card_add_one_of_mem_spanningTrees h₂
    omega

section Measurability

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Measurability.** The first-entrance tree is a measurable function of the path, for the
product σ-algebra on `ℕ → V`. -/
@[fun_prop]
theorem measurable_firstEntranceTree :
    Measurable (firstEntranceTree : (ℕ → V) → Finset (Sym2 V)) := by
  refine measurable_finset_iff.2 fun e => ?_
  simp only [mem_firstEntranceTree]
  have hpair (i j : ℕ) : Measurable fun ω : ℕ → V => (ω i, ω j) := by fun_prop
  exact Measurable.exists fun n => Measurable.and
    (Measurable.forall fun k => measurable_const.imp
      ((measurable_of_countable fun q : V × V => q.1 ≠ q.2).comp (hpair k (n + 1))))
    ((measurable_of_countable fun q : V × V => s(q.1, q.2) = e).comp (hpair (n + 1) n))

omit [Fintype V] in
/-- **Measurability.** Moving the root of a fixed edge set back along a path from a fixed time is a
measurable function of the path, for the product σ-algebra on `ℕ → V`. -/
@[fun_prop]
theorem _root_.Finset.measurable_treeStepBack [Countable V] (T : Finset (Sym2 V)) (n : ℕ) :
    Measurable (T.treeStepBack n) := by
  unfold treeStepBack
  exact (measurable_pi_apply T).comp
    ((Probability.measurable_backwardMap (measurable_of_countable _) n).comp (by fun_prop))

end Measurability

end TauCeti
