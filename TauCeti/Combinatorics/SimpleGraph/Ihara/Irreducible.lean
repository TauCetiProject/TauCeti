/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Combinatorics.SimpleGraph.Hashimoto

/-!
# Irreducibility of the Hashimoto matrix

The Hashimoto matrix `B` of a finite simple graph is irreducible (its quiver of positive entries
is strongly connected) exactly when every dart can be followed, by a walk that never steps
straight back, to every dart. For a graph with at least one vertex and no isolated vertex this
happens if and only if the graph is connected, every vertex has degree at least `2`, and the
graph has more edges than vertices. For a connected graph of minimum degree `2` the last
condition says that the graph is not a cycle: on a cycle a dart is never followed by its reversal.

## Main results

* `SimpleGraph.isIrreducible_hashimotoMatrix_iff_transGen`: `B` is irreducible exactly when any
  dart can be followed to any dart by a non-backtracking walk of positive length.
* `SimpleGraph.isIrreducible_hashimotoMatrix`: for a connected graph of minimum degree `2` with
  more edges than vertices, `B` is irreducible.
* `SimpleGraph.not_isIrreducible_hashimotoMatrix_of_isRegularOfDegree_two`: for a nonempty
  `2`-regular graph, such as a cycle, `B` is not irreducible.
* `SimpleGraph.isIrreducible_hashimotoMatrix_iff`: for a graph with at least one vertex and no
  isolated vertex, `B` is irreducible if and only if the graph is connected, has minimum degree
  `2` and has more edges than vertices.

## Implementation notes

Sufficiency is a counting argument. In a connected graph of minimum degree `2` in which some dart
`a` cannot be followed to its reversal, the darts reachable from `a` contain no dart together
with its reversal and are closed under non-backtracking steps. Each of them is then the unique
reachable dart into its end, so following one non-backtracking step permutes them; hence each
end has degree exactly `2`, and the ends are closed under adjacency, so every vertex has
degree `2` and the graph has as many edges as vertices.

## References

* A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge Studies in Advanced
  Mathematics 128, Cambridge University Press, 2011, Theorem 11.10(3): sufficiency, for graphs
  whose fundamental group has rank at least `2`, proved there by building non-backtracking walks
  from a spanning tree. The counting argument above and the converse are not taken from there.
-/

public section

open Finset Matrix Relation

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Irreducibility as reachability of darts -/

/-- The Hashimoto matrix is irreducible exactly when every dart can be followed to every dart by a
non-backtracking walk of positive length. -/
theorem isIrreducible_hashimotoMatrix_iff_transGen [DecidableEq V] {R : Type*} [Ring R]
    [LinearOrder R] [IsOrderedRing R] [Nontrivial R] :
    (G.hashimotoMatrix R).IsIrreducible ↔ ∀ a b, TransGen G.NonBacktrackingDartAdj a b := by
  have hpos {a b : G.Dart} : 0 < G.hashimotoMatrix R a b ↔ G.NonBacktrackingDartAdj a b := by
    rw [hashimotoMatrix_apply]
    split_ifs with h <;> simpa using h
  have hB (a b : G.Dart) : 0 ≤ G.hashimotoMatrix R a b := by
    rw [hashimotoMatrix_apply]
    split_ifs <;> simp
  let : Quiver G.Dart := toQuiver (G.hashimotoMatrix R)
  have hpath {a b : G.Dart} (p : Quiver.Path a b) : ReflTransGen G.NonBacktrackingDartAdj a b := by
    induction p with
    | nil => rfl
    | cons _ e ih => exact ih.tail (hpos.mp e.down)
  rw [isIrreducible_iff, and_iff_right hB, Quiver.isSStronglyConnected_iff]
  refine forall₂_congr fun a b => ⟨fun ⟨p, hp⟩ => ?_, fun h => ?_⟩
  · cases p with
    | nil => simp at hp
    | cons q e => exact .tail' (hpath q) (hpos.mp e.down)
  · induction h with
    | single h => exact ⟨Quiver.Path.nil.cons ⟨hpos.mpr h⟩, by simp⟩
    | tail _ h ih =>
      obtain ⟨p, -⟩ := ih
      exact ⟨p.cons ⟨hpos.mpr h⟩, by simp⟩

/-! ### Non-backtracking reachability of darts -/

/-- In a preconnected graph, if every dart can be followed to its reversal, then every dart can
be followed to every dart. -/
theorem transGen_nonBacktrackingDartAdj_of_preconnected (hc : G.Preconnected)
    (h : ∀ a : G.Dart, TransGen G.NonBacktrackingDartAdj a a.symm) (a b : G.Dart) :
    TransGen G.NonBacktrackingDartAdj a b := by
  have step (a b : G.Dart) (hab : a.snd = b.fst) : TransGen G.NonBacktrackingDartAdj a b := by
    by_cases hb : b = a.symm
    · exact hb ▸ h a
    · exact .single ⟨hab, hb⟩
  have walk {x y : V} (p : G.Walk x y) :
      ∀ a b : G.Dart, a.snd = x → b.fst = y → TransGen G.NonBacktrackingDartAdj a b := by
    induction p with
    | nil => exact fun a b ha hb => step a b (ha.trans hb.symm)
    | cons hxz _ ih => exact fun a b ha hb => (step a ⟨(_, _), hxz⟩ ha).trans (ih _ b rfl hb)
  exact walk (hc a.snd b.fst).some a b rfl rfl

variable [Fintype V] [DecidableRel G.Adj]

/-- In a preconnected graph of minimum degree `2`, if a nonempty set `W` of darts is closed under
non-backtracking steps and contains no dart together with its reversal, then every vertex has
degree `2`. -/
private theorem degree_eq_two_of_closed (hc : G.Preconnected) (h2 : ∀ v, 2 ≤ G.degree v)
    {W : Set G.Dart} (hW : ∀ b c, b ∈ W → G.NonBacktrackingDartAdj b c → c ∈ W)
    (hWs : ∀ b ∈ W, b.symm ∉ W) {a : G.Dart} (ha : a ∈ W) (v : V) : G.degree v = 2 := by
  classical
  -- A dart of `W` is the only dart of `W` ending at its end.
  have hinj {b b' : G.Dart} (hb : b ∈ W) (hb' : b' ∈ W) (h : b.snd = b'.snd) : b = b' := by
    by_contra hne
    refine hWs b' hb' (hW b _ hb ⟨by simp [h], fun h' => hne ?_⟩)
    exact Dart.symm_involutive.injective h'.symm
  choose s hs using fun b : W => exists_nonBacktrackingDartAdj_iff.mpr (h2 b.val.snd)
  let t : W → W := fun b => ⟨s b, hW _ _ b.property (hs b)⟩
  have ht : t.Injective := fun b b' h => Subtype.ext <| hinj b.property b'.property <|
    ((hs b).1.trans (congrArg (fun c : W => c.val.fst) h)).trans (hs b').1.symm
  have hsurj := Finite.injective_iff_surjective.mp ht
  -- Every dart of `W` starts at the end of a dart of `W`.
  have hpred {c : G.Dart} (hc : c ∈ W) : ∃ b ∈ W, b.snd = c.fst := by
    obtain ⟨b, hb⟩ := hsurj ⟨c, hc⟩
    have hbc : s b = c := congrArg Subtype.val hb
    exact ⟨b.val, b.property, (hs b).1.trans (by rw [hbc])⟩
  -- The only successor of a dart of `W` is the chosen one.
  have huniq (b : W) {c : G.Dart} (hbc : G.NonBacktrackingDartAdj b.val c) : c = s b := by
    obtain ⟨b', hb'⟩ := hsurj ⟨c, hW _ _ b.property hbc⟩
    obtain rfl : b' = b := Subtype.ext <| hinj b'.property b.property <|
      (hs b').1.trans ((congrArg (fun c : W => c.val.fst) hb').trans hbc.1.symm)
    exact (congrArg Subtype.val hb').symm
  -- The ends of the darts of `W` are closed under adjacency and have degree at most `2`.
  let Y : Set V := {y | ∃ b ∈ W, b.snd = y}
  have hY {y z : V} (hy : y ∈ Y) (hyz : G.Adj y z) : z ∈ Y := by
    obtain ⟨b, hb, rfl⟩ := hy
    by_cases hz : z = b.fst
    · obtain ⟨b₀, hb₀, h₀⟩ := hpred hb
      exact ⟨b₀, hb₀, h₀.trans hz.symm⟩
    · refine ⟨⟨(b.snd, z), hyz⟩, hW _ _ hb ⟨rfl, fun h => hz ?_⟩, rfl⟩
      simpa using congrArg (·.snd) h
  have hmem {x y : V} (p : G.Walk x y) (hx : x ∈ Y) : y ∈ Y := by
    induction p with
    | nil => exact hx
    | cons h _ ih => exact ih (hY hx h)
  obtain ⟨b, hb, rfl⟩ := hmem (hc a.snd v).some ⟨a, ha, rfl⟩
  refine le_antisymm ?_ (h2 _)
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card fun z hz => ?_).trans (card_le_two (a := b.fst) (b := (s ⟨b, hb⟩).snd))
  rw [mem_neighborFinset] at hz
  by_cases hzb : z = b.fst
  · simp [hzb]
  · have := huniq ⟨b, hb⟩ (c := ⟨(b.snd, z), hz⟩)
      ⟨rfl, fun h => hzb (by simpa using congrArg (·.snd) h)⟩
    simp [← this]

/-- In a preconnected graph of minimum degree `2` with more edges than vertices, every dart can be
followed to its reversal by a non-backtracking walk. -/
theorem transGen_nonBacktrackingDartAdj_symm (hc : G.Preconnected) (h2 : ∀ v, 2 ≤ G.degree v)
    (he : Fintype.card V < #G.edgeFinset) (a : G.Dart) :
    TransGen G.NonBacktrackingDartAdj a a.symm := by
  by_contra ha
  have hdeg := degree_eq_two_of_closed hc h2 (W := {b | ReflTransGen G.NonBacktrackingDartAdj a b})
    (fun b c hb hbc => hb.tail hbc) (fun b hb hbs => ha ?_) ReflTransGen.refl
  · have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_const, card_univ, smul_eq_mul] at hsum
    lia
  · obtain h | ⟨c, hac, hc⟩ :=
      (hb.trans (reflTransGen_nonBacktrackingDartAdj_symm_symm.mpr hbs)).cases_head
    · exact absurd h (Dart.ne_symm a)
    · exact .head' hac hc

/-- In a `2`-regular graph, such as a cycle, no dart can be followed to its reversal by a
non-backtracking walk. -/
theorem not_transGen_nonBacktrackingDartAdj_symm_of_isRegularOfDegree_two
    (hG : G.IsRegularOfDegree 2) (a : G.Dart) :
    ¬ TransGen G.NonBacktrackingDartAdj a a.symm := by
  choose s hs using fun b : G.Dart => exists_nonBacktrackingDartAdj_iff.mpr (hG b.snd).ge
  -- Every dart has exactly one successor.
  have huniq {b c : G.Dart} (hbc : G.NonBacktrackingDartAdj b c) : c = s b := by
    by_contra hne
    have h3 : 2 < (G.neighborFinset b.snd).card := by
      refine two_lt_card.mpr ⟨b.fst, by simpa using b.adj.symm, c.snd, ?_, (s b).snd, ?_, ?_⟩
      · simp [hbc.1]
      · simp [(hs b).1]
      refine ⟨fun h => hbc.2 (Dart.ext _ _ ?_), fun h => (hs b).2 (Dart.ext _ _ ?_),
        fun h => hne (Dart.ext _ _ ?_)⟩ <;>
        simp [Prod.ext_iff, ← hbc.1, ← (hs b).1, h]
    rw [card_neighborFinset_eq_degree, hG b.snd] at h3
    lia
  -- Reversal conjugates the successor map to its inverse.
  have hsymm (b : G.Dart) : s (s b).symm = b.symm :=
    (huniq (nonBacktrackingDartAdj_symm_symm.mpr (hs b))).symm
  have hinj : s.Injective := fun b b' h => Dart.symm_involutive.injective <| by
    rw [← hsymm b, ← hsymm b', h]
  have hiter (n : ℕ) (b : G.Dart) : s^[n] (s^[n] b).symm = b.symm := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hsymm, ih]
  -- A dart can be followed exactly to the positive iterates of the successor map.
  have hreach {b : G.Dart} (h : TransGen G.NonBacktrackingDartAdj a b) :
      ∃ k, s^[k + 1] a = b := by
    induction h with
    | single h => exact ⟨0, (huniq h).symm⟩
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := ih
      exact ⟨k + 1, by rw [Function.iterate_succ_apply' _ (k + 1), huniq h]⟩
  intro h
  obtain ⟨k, hk⟩ := hreach h
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (k + 1)
  · -- An even number of steps would make `s^[j] a` its own reversal.
    rw [hj, two_mul, Function.iterate_add_apply, ← hiter j a] at hk
    exact Dart.ne_symm _ (hinj.iterate j hk)
  · -- An odd number of steps would make `s^[j] a` be followed by its reversal.
    rw [hj, two_mul, add_right_comm, Function.iterate_add_apply, Function.iterate_succ_apply,
      ← hiter j a] at hk
    exact (hs _).2 (hinj.iterate j hk)

/-! ### The irreducibility criterion -/

variable [DecidableEq V] {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] [Nontrivial R]

/-- **Sufficiency of the irreducibility criterion.** The Hashimoto matrix of a preconnected
graph of minimum degree `2` with more edges than vertices is irreducible. -/
theorem isIrreducible_hashimotoMatrix (hc : G.Preconnected) (h2 : ∀ v, 2 ≤ G.degree v)
    (he : Fintype.card V < #G.edgeFinset) : (G.hashimotoMatrix R).IsIrreducible :=
  isIrreducible_hashimotoMatrix_iff_transGen.mpr <|
    transGen_nonBacktrackingDartAdj_of_preconnected hc
      (transGen_nonBacktrackingDartAdj_symm hc h2 he)

/-- The Hashimoto matrix of a nonempty `2`-regular graph, such as a cycle, is not irreducible. -/
theorem not_isIrreducible_hashimotoMatrix_of_isRegularOfDegree_two [Nonempty V]
    (hG : G.IsRegularOfDegree 2) : ¬ (G.hashimotoMatrix R).IsIrreducible := by
  rw [isIrreducible_hashimotoMatrix_iff_transGen]
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hvw⟩ := G.degree_pos_iff_exists_adj v |>.mp (by rw [hG v]; norm_num)
  exact fun h => not_transGen_nonBacktrackingDartAdj_symm_of_isRegularOfDegree_two hG
    ⟨(v, w), hvw⟩ (h _ _)

/-- If the Hashimoto matrix is irreducible, every vertex of positive degree has degree at
least `2`. -/
theorem two_le_degree_of_isIrreducible_hashimotoMatrix (hB : (G.hashimotoMatrix R).IsIrreducible)
    {v : V} (hv : 0 < G.degree v) : 2 ≤ G.degree v := by
  obtain ⟨w, hvw⟩ := G.degree_pos_iff_exists_adj v |>.mp hv
  obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp <|
    isIrreducible_hashimotoMatrix_iff_transGen.mp hB ⟨(w, v), hvw.symm⟩ ⟨(v, w), hvw⟩
  exact exists_nonBacktrackingDartAdj_iff.mp ⟨c, hc⟩

/-- If the Hashimoto matrix of a nonempty graph without isolated vertices is irreducible, the
graph is connected. -/
theorem connected_of_isIrreducible_hashimotoMatrix [Nonempty V]
    (hB : (G.hashimotoMatrix R).IsIrreducible) (h : ∀ v, 0 < G.degree v) : G.Connected := by
  have hdart (v : V) : ∃ d : G.Dart, d.fst = v := by
    obtain ⟨w, hvw⟩ := G.degree_pos_iff_exists_adj v |>.mp (h v)
    exact ⟨⟨(v, w), hvw⟩, rfl⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨a, rfl⟩ := hdart u
  obtain ⟨b, rfl⟩ := hdart v
  induction (isIrreducible_hashimotoMatrix_iff_transGen.mp hB a b).to_reflTransGen with
  | refl => rfl
  | @tail c d _ hcd ih => exact ih.trans (hcd.1 ▸ c.adj.reachable)

/-- If the Hashimoto matrix of a nonempty graph of minimum degree `2` is irreducible, the graph
has more edges than vertices. -/
theorem card_lt_card_edgeFinset_of_isIrreducible_hashimotoMatrix [Nonempty V]
    (hB : (G.hashimotoMatrix R).IsIrreducible) (h2 : ∀ v, 2 ≤ G.degree v) :
    Fintype.card V < #G.edgeFinset := by
  by_contra he
  refine not_isIrreducible_hashimotoMatrix_of_isRegularOfDegree_two (fun v => ?_) hB
  have hsum : ∑ _v : V, 2 = ∑ v, G.degree v := by
    refine le_antisymm (sum_le_sum fun v _ => h2 v) ?_
    rw [sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul]
    lia
  exact ((sum_eq_sum_iff_of_le fun v _ => h2 v).mp hsum v (mem_univ v)).symm

/-- **The irreducibility criterion for the Hashimoto matrix.** For a graph with at least one
vertex and no isolated vertex, the Hashimoto matrix is irreducible if and only if the graph is
connected, every vertex has degree at least `2`, and there are more edges than vertices. For a
connected graph of minimum degree `2` the last condition says that the graph is not a cycle. -/
theorem isIrreducible_hashimotoMatrix_iff [Nonempty V] (h : ∀ v, 0 < G.degree v) :
    (G.hashimotoMatrix R).IsIrreducible ↔
      G.Connected ∧ (∀ v, 2 ≤ G.degree v) ∧ Fintype.card V < #G.edgeFinset := by
  refine ⟨fun hB => ?_, fun ⟨hc, h2, he⟩ =>
    isIrreducible_hashimotoMatrix hc.preconnected h2 he⟩
  have h2 (v : V) : 2 ≤ G.degree v := two_le_degree_of_isIrreducible_hashimotoMatrix hB (h v)
  exact ⟨connected_of_isIrreducible_hashimotoMatrix hB h, h2,
    card_lt_card_edgeFinset_of_isIrreducible_hashimotoMatrix hB h2⟩

end SimpleGraph
