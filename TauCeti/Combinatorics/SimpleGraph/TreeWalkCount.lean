/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.ModEq
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import TauCeti.Combinatorics.SimpleGraph.Backtracking

/-!
# Regular tree walk counts and closed walks in simple graphs

`TauCeti.treeWalkCount` counts walks in the rooted regular tree by length and final height.
The recurrence uses only the numbers of choices toward and away from the root, without
constructing a `SimpleGraph`. The count vanishes above the length and at heights of the wrong
parity, since each step changes the height by one. Parity is expressed using `Nat.ModEq`.

Classifying walks ending at a fixed vertex `v` of a simple graph `G` by the length of their
backtracking reduction (`SimpleGraph.Walk.reduce`) compares closed walks in `G` with closed walks
in the `d`-regular tree (McKay, Lemma 2.1): when `G` has minimum degree at least `d`, at least
`treeWalkCount d ℓ 0` length-`ℓ` walks ending at `v` contract to the empty walk at `v` and hence
are closed walks at `v`, with equality when `G` is `d`-regular and the ball of radius `ℓ / 2`
around `v` induces an acyclic subgraph.

## Main results

* `SimpleGraph.treeWalkCount_le_card_walk`: in a locally finite graph of minimum degree at least
  `d`, at least `treeWalkCount d ℓ 0` closed walks of length `ℓ` start and end at `v`.
* `SimpleGraph.card_walk_eq_treeWalkCount_of_isAcyclic`: equality holds when `G` is `d`-regular
  and the vertices at distance at most `ℓ / 2` from `v` induce an acyclic subgraph.
* `SimpleGraph.treeWalkCount_le_adjMatrix_pow_apply`: adjacency-matrix power reformulation
  `treeWalkCount d ℓ 0 ≤ (G.adjMatrix ℕ ^ ℓ) v v` for finite graphs of minimum degree at least `d`.
* `SimpleGraph.adjMatrix_pow_apply_eq_treeWalkCount_of_isAcyclic`: adjacency-matrix power equality
  `(G.adjMatrix ℕ ^ ℓ) v v = treeWalkCount d ℓ 0` under regularity and local acyclicity.

## References

* B. D. McKay, *The expected eigenvalue distribution of a large regular graph*, Linear Algebra
  and its Applications 40 (1981), 203–216, Lemma 2.1.
-/

public section

namespace TauCeti

/-- `treeWalkCount d ℓ h` counts the length-`ℓ` walks from the root ending at distance `h` in
a `d`-regular tree, summed over all vertices at that distance. A step away from the root has
`d` choices at the root and `d - 1` choices elsewhere; a step toward the root has one choice at
positive height. At `h = 0` these are the closed-walk numbers of McKay, _The expected eigenvalue
distribution of a large regular graph_, Lemma 2.1. -/
def treeWalkCount (d : ℕ) : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | ℓ + 1, 0 => treeWalkCount d ℓ 1
  | ℓ + 1, h + 1 =>
    (if h = 0 then d else d - 1) * treeWalkCount d ℓ h + treeWalkCount d ℓ (h + 2)

/-- The empty walk stays at the root, so its final height is `0`. -/
@[simp] theorem treeWalkCount_zero_left (d h : ℕ) :
    treeWalkCount d 0 h = if h = 0 then 1 else 0 := (rfl)

/-- A nonempty walk ending at the root must take its last step from height `1`. -/
@[simp] theorem treeWalkCount_succ_zero (d ℓ : ℕ) :
    treeWalkCount d (ℓ + 1) 0 = treeWalkCount d ℓ 1 := (rfl)

/-- A final step to height `h + 1` is either a step from height `h`, with the appropriate
number of choices away from the root, or the unique step toward the root from height `h + 2`. -/
@[simp] theorem treeWalkCount_succ_succ (d ℓ h : ℕ) :
    treeWalkCount d (ℓ + 1) (h + 1) =
      (if h = 0 then d else d - 1) * treeWalkCount d ℓ h +
        treeWalkCount d ℓ (h + 2) := (rfl)

/-- No walk of length `ℓ` reaches height `h` when `ℓ < h`. -/
theorem treeWalkCount_eq_zero_of_height_gt (d : ℕ) {ℓ h : ℕ} (hlt : ℓ < h) :
    treeWalkCount d ℓ h = 0 := by
  induction ℓ generalizing h with
  | zero =>
    simp only [treeWalkCount_zero_left, ite_eq_right (Nat.ne_of_gt hlt)]
  | succ ℓ ih =>
    cases h with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ h =>
      have hlo : ℓ < h := Nat.lt_of_succ_lt_succ hlt
      have hhi : ℓ < h + 2 := by omega
      simp only [treeWalkCount_succ_succ, ih hlo, ih hhi, mul_zero, zero_add]

/-- No walk of length `ℓ` reaches height `h` when `ℓ` and `h` have different parity. -/
theorem treeWalkCount_eq_zero_of_not_modEq (d : ℕ) {ℓ h : ℕ} (hpar : ¬ ℓ ≡ h [MOD 2]) :
    treeWalkCount d ℓ h = 0 := by
  induction ℓ generalizing h with
  | zero =>
    have hne : h ≠ 0 := by
      intro heq
      subst h
      exact hpar (Nat.ModEq.refl 0)
    simp only [treeWalkCount_zero_left, ite_eq_right hne]
  | succ ℓ ih =>
    cases h with
    | zero =>
      have hprev : ¬ ℓ ≡ 1 [MOD 2] :=
        fun heq => hpar ((heq.add_right 1).trans Nat.modulus_modEq_zero)
      simp only [treeWalkCount_succ_zero, ih hprev]
    | succ h =>
      have hlo : ¬ ℓ ≡ h [MOD 2] := fun heq => hpar (heq.add_right 1)
      have hhi : ¬ ℓ ≡ h + 2 [MOD 2] := fun heq => hlo (Nat.modEq_add_modulus_iff.mp heq)
      simp only [treeWalkCount_succ_succ, ih hlo, ih hhi, mul_zero, zero_add]

end TauCeti

namespace SimpleGraph

open Finset TauCeti

section LocallyFinite

variable {V : Type*} (G : SimpleGraph V) [DecidableEq V] [LocallyFinite G]

omit [DecidableEq V] in
private def stepWalkTo {v : V} (w : V) (p : G.Walk w v) :
    G.neighborFinset w ↪ Σ u, G.Walk u v where
  toFun u := ⟨u.val, .cons ((G.mem_neighborFinset w u.val).1 u.property).symm p⟩
  inj' _ _ h := Subtype.ext (congrArg Sigma.fst h)

omit [DecidableEq V] in
@[simp]
private theorem stepWalkTo_apply {v w : V} (p : G.Walk w v) (u : G.neighborFinset w) :
    stepWalkTo G w p u =
      ⟨u.val, .cons ((G.mem_neighborFinset w u.val).1 u.property).symm p⟩ := (rfl)

omit [DecidableEq V] in
private theorem stepWalkTo_disjoint {v : V} {x y : Σ u, G.Walk u v} (hxy : x ≠ y) :
    Disjoint ((G.neighborFinset x.1).attach.map (stepWalkTo G x.1 x.2))
      ((G.neighborFinset y.1).attach.map (stepWalkTo G y.1 y.2)) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rcases x with ⟨wx, px⟩
  rcases y with ⟨wy, py⟩
  dsimp only at hzx hzy
  obtain ⟨⟨ua, _⟩, _, rfl⟩ := mem_map.1 hzx
  obtain ⟨⟨ub, _⟩, _, hb⟩ := mem_map.1 hzy
  rw [stepWalkTo_apply, stepWalkTo_apply] at hb
  have hw : wy = wx := by
    simpa using congrArg (fun t : Σ u, G.Walk u v => t.2.snd) hb
  subst hw
  rcases Sigma.mk.inj_iff.1 hb with ⟨rfl, hcons⟩
  rw [heq_eq_eq, Walk.cons.injEq] at hcons
  exact hxy (Sigma.ext rfl hcons.2.symm)

private def walksTo (v : V) : ℕ → Finset (Σ u, G.Walk u v)
  | 0 => {⟨v, .nil⟩}
  | ℓ + 1 =>
    (walksTo v ℓ).biUnion fun x => (G.neighborFinset x.1).attach.map (stepWalkTo G x.1 x.2)

private theorem mem_walksTo {v : V} {ℓ : ℕ} {z : Σ u, G.Walk u v} :
    z ∈ walksTo G v ℓ ↔ z.2.length = ℓ := by
  induction ℓ generalizing z with
  | zero =>
    rcases z with ⟨u, p⟩
    constructor
    · intro h
      rcases mem_singleton.1 h with ⟨⟩
      rfl
    · intro h
      cases p with
      | nil => exact mem_singleton_self _
      | cons _ _ => simp at h
  | succ ℓ ih =>
    rw [walksTo, mem_biUnion]
    constructor
    · rintro ⟨⟨w, q⟩, hq, hmem⟩
      dsimp only at hmem
      obtain ⟨_, _, rfl⟩ := mem_map.1 hmem
      rw [stepWalkTo_apply]
      simpa only [Walk.length_cons, Nat.add_right_cancel_iff] using ih.1 hq
    · rcases z with ⟨u, p⟩
      intro hp
      cases p with
      | nil => simp at hp
      | @cons _ w _ hadj q =>
        simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hp
        exact ⟨⟨w, q⟩, ih.2 hp,
          mem_map.2 ⟨⟨u, (G.mem_neighborFinset w u).2 hadj.symm⟩, mem_attach _ _, rfl⟩⟩

private def reducedWalksTo (v : V) (ℓ h : ℕ) : Finset (Σ u, G.Walk u v) :=
  {z ∈ walksTo G v ℓ | z.2.reduce.length = h}

private theorem card_reducedWalksTo_zero (v : V) (h : ℕ) :
    #(reducedWalksTo G v 0 h) = if h = 0 then 1 else 0 := by
  rcases h with _ | h <;> simp [reducedWalksTo, walksTo, filter_singleton]

private def stepFiber {v : V} (x : Σ u, G.Walk u v) (k : ℕ) :
    Finset {u // u ∈ G.neighborFinset x.1} :=
  {a ∈ (G.neighborFinset x.1).attach |
    (Walk.cons ((G.mem_neighborFinset x.1 a.val).1 a.property).symm x.2).reduce.length = k}

private theorem card_reducedWalksTo_succ (v : V) (ℓ k : ℕ) :
    #(reducedWalksTo G v (ℓ + 1) k) =
      ∑ x ∈ walksTo G v ℓ, #(stepFiber G x k) := by
  rw [reducedWalksTo, walksTo, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun x _ => ?_
    rw [filter_map, card_map]
    rfl
  · intro x _ y _ hxy
    exact (stepWalkTo_disjoint G hxy).mono (filter_subset _ _) (filter_subset _ _)

private theorem card_stepFiber_zero {v : V} (x : Σ u, G.Walk u v) :
    #(stepFiber G x 0) = if x.2.reduce.length = 1 then 1 else 0 := by
  rcases x with ⟨w, p⟩
  dsimp only [stepFiber]
  rcases hp : p.reduce with _ | @⟨_, y, _, h', q⟩
  · simp [Walk.reduce_cons, hp]
  · have hy : y ∈ G.neighborFinset w := (G.mem_neighborFinset w y).2 h'
    have hpred : ∀ a : {u // u ∈ G.neighborFinset w},
        (Walk.cons ((G.mem_neighborFinset w a.val).1 a.property).symm p).reduce.length = 0 ↔
          q.length = 0 ∧ a.val = y := by
      intro a
      rw [Walk.reduce_cons, hp]
      dsimp only
      split_ifs with hay <;> simp [hay]
    simp only [hpred, Walk.length_cons]
    by_cases hq : q.length = 0
    · simp only [hq, true_and, zero_add, ↓reduceIte]
      have hsing : {a ∈ (G.neighborFinset w).attach | a.val = y} = {⟨y, hy⟩} := by
        ext a
        simp [Subtype.ext_iff]
      rw [hsing, card_singleton]
    · simp [hq]

private theorem card_stepFiber_succ {v : V} (x : Σ u, G.Walk u v) (h : ℕ) :
    #(stepFiber G x (h + 1)) =
      (if x.2.reduce.length = h then
        if h = 0 then G.degree v else G.degree x.1 - 1
      else 0) +
      (if x.2.reduce.length = h + 2 then 1 else 0) := by
  rcases x with ⟨w, p⟩
  dsimp only [stepFiber]
  rcases hp : p.reduce with _ | @⟨_, y, _, h', q⟩
  · simp only [Walk.reduce_cons, hp, Walk.length_cons, Walk.length_nil, zero_add]
    rcases h with _ | h
    · simp [card_attach, card_neighborFinset_eq_degree]
    · simp
  · have hy : y ∈ G.neighborFinset w := (G.mem_neighborFinset w y).2 h'
    have hpred : ∀ a : {u // u ∈ G.neighborFinset w},
        (Walk.cons ((G.mem_neighborFinset w a.val).1 a.property).symm p).reduce.length = h + 1 ↔
          (q.length + 1 = h ∧ a.val ≠ y) ∨ (q.length = h + 1 ∧ a.val = y) := by
      intro a
      rw [Walk.reduce_cons, hp]
      dsimp only
      split_ifs with hay
      · simp [hay]
      · simp only [Walk.length_cons, Nat.add_right_cancel_iff]
        exact ⟨fun hl => Or.inl ⟨hl, hay⟩,
          fun hr => hr.elim And.left fun h2 => (hay h2.2).elim⟩
    simp only [hpred, Walk.length_cons]
    by_cases hq1 : q.length + 1 = h
    · have hq2 : ¬(q.length = h + 1) := by omega
      have hh0 : h ≠ 0 := by omega
      have hh2 : ¬(h = h + 2) := by omega
      simp only [hq1, true_and, hq2, false_and, or_false, ↓reduceIte, hh0, hh2, add_zero]
      have hcard :
          #{a ∈ (G.neighborFinset w).attach | a.val ≠ y} = #((G.neighborFinset w).erase y) := by
        refine card_bij (fun a _ => a.val) (fun a ha => ?_)
          (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ?_)
        · exact mem_erase.2 ⟨(mem_filter.1 ha).2, a.property⟩
        · exact ⟨⟨u, mem_of_mem_erase hu⟩,
            mem_filter.2 ⟨mem_attach _ _, (mem_erase.1 hu).1⟩, rfl⟩
      rw [hcard, card_erase_of_mem hy, card_neighborFinset_eq_degree]
    · by_cases hq2 : q.length = h + 1
      · have hh2 : ¬(h + 1 + 1 = h) := by omega
        simp only [hq2, hh2, false_and, true_and, false_or, ↓reduceIte, zero_add]
        have hsing : {a ∈ (G.neighborFinset w).attach | a.val = y} = {⟨y, hy⟩} := by
          ext a
          simp [Subtype.ext_iff]
        rw [hsing, card_singleton]
      · simp [hq1, hq2]

private theorem card_reducedWalksTo_succ_zero (v : V) (ℓ : ℕ) :
    #(reducedWalksTo G v (ℓ + 1) 0) = #(reducedWalksTo G v ℓ 1) := by
  rw [card_reducedWalksTo_succ]
  simp_rw [card_stepFiber_zero]
  simp [reducedWalksTo]

private theorem card_reducedWalksTo_succ_succ (v : V) (ℓ h : ℕ) :
    #(reducedWalksTo G v (ℓ + 1) (h + 1)) =
      (∑ x ∈ reducedWalksTo G v ℓ h, if h = 0 then G.degree v else G.degree x.1 - 1) +
        #(reducedWalksTo G v ℓ (h + 2)) := by
  rw [card_reducedWalksTo_succ]
  simp_rw [card_stepFiber_succ, sum_add_distrib]
  congr 1
  · rw [reducedWalksTo, sum_filter]
  · simp [reducedWalksTo]

private theorem treeWalkCount_le_card_reducedWalksTo {d : ℕ} (hd : ∀ w, d ≤ G.degree w)
    (v : V) (ℓ h : ℕ) :
    treeWalkCount d ℓ h ≤ #(reducedWalksTo G v ℓ h) := by
  induction ℓ generalizing h with
  | zero => simp [card_reducedWalksTo_zero]
  | succ ℓ ih =>
    cases h with
    | zero =>
      rw [treeWalkCount_succ_zero, card_reducedWalksTo_succ_zero]
      exact ih 1
    | succ h =>
      rw [treeWalkCount_succ_succ, card_reducedWalksTo_succ_succ]
      refine Nat.add_le_add ?_ (ih (h + 2))
      calc (if h = 0 then d else d - 1) * treeWalkCount d ℓ h
          ≤ (if h = 0 then d else d - 1) * #(reducedWalksTo G v ℓ h) :=
            Nat.mul_le_mul_left _ (ih h)
        _ = ∑ _x ∈ reducedWalksTo G v ℓ h, (if h = 0 then d else d - 1) := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ reducedWalksTo G v ℓ h,
              (if h = 0 then G.degree v else G.degree x.1 - 1) := by
            refine sum_le_sum fun x _ => ?_
            split_ifs
            · exact hd v
            · exact Nat.sub_le_sub_right (hd x.1) 1

private theorem card_reducedWalksTo_eq_treeWalkCount {d : ℕ} (hd : G.IsRegularOfDegree d)
    (v : V) (ℓ h : ℕ) :
    #(reducedWalksTo G v ℓ h) = treeWalkCount d ℓ h := by
  induction ℓ generalizing h with
  | zero => simp [card_reducedWalksTo_zero]
  | succ ℓ ih =>
    cases h with
    | zero =>
      rw [card_reducedWalksTo_succ_zero, treeWalkCount_succ_zero, ih 1]
    | succ h =>
      rw [card_reducedWalksTo_succ_succ, treeWalkCount_succ_succ, ih (h + 2)]
      have hdeg : ∀ x ∈ reducedWalksTo G v ℓ h,
          (if h = 0 then G.degree v else G.degree x.1 - 1) = if h = 0 then d else d - 1 := by
        intro x _
        simp [hd v, hd x.1]
      rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm, ih h]

private def closedWalkEmb (v : V) : G.Walk v v ↪ Σ u, G.Walk u v where
  toFun p := ⟨v, p⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj_iff.1 h).2

private theorem reducedWalksTo_zero_subset_map_finsetWalkLength (v : V) (ℓ : ℕ) :
    reducedWalksTo G v ℓ 0 ⊆ (G.finsetWalkLength ℓ v v).map (closedWalkEmb (G := G) v) := by
  rintro ⟨u, p⟩ hz
  obtain ⟨hlen, hred⟩ := mem_filter.1 hz
  have huv : u = v := p.reduce.eq_of_length_eq_zero hred
  subst huv
  exact mem_map.2 ⟨p, (G.mem_finsetWalkLength_iff).2 ((mem_walksTo G).1 hlen), rfl⟩

/-- In a locally finite simple graph of minimum degree at least `d`, the number of closed walks
of length `ℓ` at any vertex `v` is at least `treeWalkCount d ℓ 0`. -/
theorem treeWalkCount_le_card_walk {d : ℕ} (hd : ∀ w, d ≤ G.degree w) (v : V) (ℓ : ℕ) :
    treeWalkCount d ℓ 0 ≤ Fintype.card {p : G.Walk v v | p.length = ℓ} := by
  rw [G.card_set_walk_length_eq v v ℓ, ← card_map (closedWalkEmb (G := G) v)]
  exact (treeWalkCount_le_card_reducedWalksTo G hd v ℓ 0).trans
    (card_le_card (reducedWalksTo_zero_subset_map_finsetWalkLength G v ℓ))

omit [DecidableEq V] [LocallyFinite G] in
private theorem edist_le_half_of_mem_support {v w : V} {p : G.Walk v v}
    (hw : w ∈ p.support) : G.edist v w ≤ ((p.length / 2 : ℕ) : ℕ∞) := by
  classical
  have hsum : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
    simpa only [← Walk.length_append] using congrArg Walk.length (p.take_spec hw)
  by_cases hle : (p.takeUntil w hw).length ≤ p.length / 2
  · exact (G.edist_le (p.takeUntil w hw)).trans (Nat.cast_le.2 hle)
  · have hle' : (p.dropUntil w hw).reverse.length ≤ p.length / 2 := by
      rw [Walk.length_reverse]
      omega
    exact (G.edist_le (p.dropUntil w hw).reverse).trans (Nat.cast_le.2 hle')

/-- In a locally finite `d`-regular graph, if the vertices at distance at most `ℓ / 2` from `v`
induce an acyclic subgraph, then the number of closed walks of length `ℓ` at `v` equals
`treeWalkCount d ℓ 0`. -/
theorem card_walk_eq_treeWalkCount_of_isAcyclic {d : ℕ} (hd : G.IsRegularOfDegree d)
    (v : V) (ℓ : ℕ) (hAcyc : (G.induce {w | G.edist v w ≤ ((ℓ / 2 : ℕ) : ℕ∞)}).IsAcyclic) :
    Fintype.card {p : G.Walk v v | p.length = ℓ} = treeWalkCount d ℓ 0 := by
  rw [G.card_set_walk_length_eq v v ℓ, ← card_map (closedWalkEmb (G := G) v),
    ← card_reducedWalksTo_eq_treeWalkCount G hd v ℓ 0]
  refine congrArg card (Subset.antisymm ?_ (reducedWalksTo_zero_subset_map_finsetWalkLength G v ℓ))
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hz
  have hplen : p.length = ℓ := (G.mem_finsetWalkLength_iff).1 hp
  refine mem_filter.2 ⟨(mem_walksTo G).2 hplen, ?_⟩
  let S : Set V := {w | G.edist v w ≤ ((ℓ / 2 : ℕ) : ℕ∞)}
  have hsub : ∀ w ∈ p.reduce.support, w ∈ S := fun w hw => by
    refine Set.mem_ofPred.2 ?_
    rw [← hplen]
    exact edist_le_half_of_mem_support G (p.support_reduce_subset hw)
  let q := p.reduce.induce S hsub
  have hchain : q.edges.IsChain (· ≠ ·) := by
    have hmap : (q.map (Embedding.induce S).toHom).edges.IsChain (· ≠ ·) := by
      rw [Walk.map_induce]
      exact p.isChain_ne_edges_reduce
    rw [Walk.edges_map, List.isChain_map] at hmap
    exact hmap.imp fun _ _ hne heq => hne (congrArg _ heq)
  have hq0 : q.length = 0 :=
    (Walk.isPath_iff_nil.1 ((hAcyc.isPath_iff_isChain q).2 hchain)).length_eq_zero
  exact (Walk.length_induce hsub).symm.trans hq0

end LocallyFinite

section Fintype

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a finite simple graph of minimum degree at least `d`, the `(v, v)` entry of the `ℓ`-th
power of the adjacency matrix is at least `treeWalkCount d ℓ 0`. -/
theorem treeWalkCount_le_adjMatrix_pow_apply {d : ℕ} (hd : ∀ w, d ≤ G.degree w)
    (v : V) (ℓ : ℕ) :
    treeWalkCount d ℓ 0 ≤ (G.adjMatrix ℕ ^ ℓ) v v := by
  rw [G.adjMatrix_pow_apply_eq_card_walk ℓ v v]
  exact G.treeWalkCount_le_card_walk hd v ℓ

/-- In a finite `d`-regular graph, if the vertices at distance at most `ℓ / 2` from `v` induce an
acyclic subgraph, then `(G.adjMatrix ℕ ^ ℓ) v v = treeWalkCount d ℓ 0`. -/
theorem adjMatrix_pow_apply_eq_treeWalkCount_of_isAcyclic {d : ℕ} (hd : G.IsRegularOfDegree d)
    (v : V) (ℓ : ℕ) (hAcyc : (G.induce {w | G.edist v w ≤ ((ℓ / 2 : ℕ) : ℕ∞)}).IsAcyclic) :
    (G.adjMatrix ℕ ^ ℓ) v v = treeWalkCount d ℓ 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk ℓ v v]
  exact G.card_walk_eq_treeWalkCount_of_isAcyclic hd v ℓ hAcyc

end Fintype

end SimpleGraph
