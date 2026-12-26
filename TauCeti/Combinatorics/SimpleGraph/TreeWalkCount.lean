/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.ModEq
import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.LinearCombination

/-!
# Regular tree walk counts and closed walks in simple graphs

`TauCeti.treeWalkCount` counts walks in the rooted regular tree by length and final height.
The recurrence uses only the numbers of choices toward and away from the root, without
constructing a `SimpleGraph`. The count vanishes above the length and at heights of the wrong
parity, since each step changes the height by one. Parity is expressed using `Nat.ModEq`.
Counting the height profiles of closed walks by ballot numbers gives the Catalan lower bound
`C_l (d - 1)^l ≤ treeWalkCount d (2 l) 0`, which makes the closed-walk numbers grow like
`(2 √(d - 1))^(2 l)` up to a polynomial factor.

Classifying paths starting at a fixed vertex `v` in the Serre graph `G.toSerreGraph` by the length
of their free reduction (`TauCeti.SerreGraph.Path.reduce`) compares closed walks in `G` with closed
walks in the `d`-regular tree. When `G` has minimum degree at least `d`, at least
`treeWalkCount d ℓ 0` length-`ℓ` walks from `v` contract to the empty path at `v` and hence are
closed walks at `v` (Hoory–Linial–Wigderson, §5.2.2). Equality holds when `G` is `d`-regular and
the open ball `G.ball v ((ℓ / 2 : ℕ) + 1 : ℕ∞)` induces an acyclic subgraph (McKay, Lemma 2.1).

## Main results

* `TauCeti.catalan_mul_pow_le_treeWalkCount`: `C_l (d - 1)^l ≤ treeWalkCount d (2 l) 0`, for `C_l`
  the Catalan number.
* `SimpleGraph.treeWalkCount_le_card_walk`: in a locally finite graph of minimum degree at least
  `d`, at least `treeWalkCount d ℓ 0` closed walks of length `ℓ` start and end at `v`.
* `SimpleGraph.card_walk_eq_treeWalkCount_of_isAcyclic`: equality holds when `G` is `d`-regular
  and `G.ball v ((ℓ / 2 : ℕ) + 1 : ℕ∞)` induces an acyclic subgraph.
* `SimpleGraph.treeWalkCount_le_adjMatrix_pow_apply`: adjacency-matrix power reformulation
  `(treeWalkCount d ℓ 0 : α) ≤ (G.adjMatrix α ^ ℓ) v v` over any ordered semiring `α` for finite
  graphs of minimum degree at least `d`.
* `SimpleGraph.adjMatrix_pow_apply_eq_treeWalkCount_of_isAcyclic`: adjacency-matrix power equality
  `(G.adjMatrix α ^ ℓ) v v = (treeWalkCount d ℓ 0 : α)` over any semiring `α` under regularity and
  local acyclicity.

## References

* S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*, Bull. AMS 43 (2006),
  §5.2.2, pp. 484–485.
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

/-- A walk of length `n` ending at height `n` steps away from the root every time, with at least
`d - 1` choices for each step. -/
private theorem pow_le_treeWalkCount_self (d n : ℕ) : (d - 1) ^ n ≤ treeWalkCount d n n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [treeWalkCount_succ_succ, pow_succ']
    exact (Nat.mul_le_mul (by split_ifs <;> omega) ih).trans (Nat.le_add_right _ _)

/-- Ballot-number lower bounds for `treeWalkCount d n h`, with `a = d - 1` choices for every step
away from the root. A walk of length `h + 2 j` ending at height `h` takes `j` steps towards the
root, and there are `C(h + 2j, j) - C(h + 2j, j - 1)` sequences of `±1` steps from `0` to `h` that
never go below `0` (the reflection principle). This is the case of `j + 1`; for `j = 0` the ballot
number is `1` (`pow_le_treeWalkCount_self`). -/
private theorem pow_mul_ballot_le_treeWalkCount (d n : ℕ) :
    ∀ h j, h + 2 * (j + 1) = n →
      ((d - 1 : ℕ) : ℤ) ^ (j + 1 + h) * ((n.choose (j + 1) : ℤ) - n.choose j) ≤
        treeWalkCount d n h := by
  have hself (n : ℕ) : ((d - 1 : ℕ) : ℤ) ^ n ≤ treeWalkCount d n n := by
    exact_mod_cast pow_le_treeWalkCount_self d n
  set a : ℤ := ((d - 1 : ℕ) : ℤ)
  have ha : 0 ≤ a := by positivity
  -- Each step away from the root has at least `a` choices.
  have hw (h : ℕ) : a ≤ ((if h = 0 then d else d - 1 : ℕ) : ℤ) :=
    Nat.cast_le.mpr (by split_ifs <;> omega)
  have hsucc (n h : ℕ) : (treeWalkCount d (n + 1) (h + 1) : ℤ) =
      ((if h = 0 then d else d - 1 : ℕ) : ℤ) * treeWalkCount d n h + treeWalkCount d n (h + 2) := by
    rw [treeWalkCount_succ_succ, Nat.cast_add, Nat.cast_mul]
  induction n with
  | zero => exact fun h j hj => by omega
  | succ n ih =>
    intro h j hj
    rcases h with _ | h
    · -- A closed walk of length `2 j + 2` ends with a step down from height `1`.
      rw [treeWalkCount_succ_zero]
      rcases j with _ | j
      · obtain rfl : n = 1 := by omega
        simpa using hself 1
      · have hsymm : n.choose (j + 2) = n.choose (j + 1) := Nat.choose_symm_of_eq_add (by omega)
        rw [Nat.choose_succ_succ' n (j + 1), Nat.choose_succ_succ' n j, hsymm]
        push_cast
        linear_combination ih 1 j (by omega)
    · -- A last step to height `h + 1` comes from height `h` or from height `h + 2`.
      rw [hsucc]
      have hT := mul_le_mul_of_nonneg_right (hw h) (Nat.cast_nonneg (treeWalkCount d n h))
      rcases j with _ | j
      · have h₁ := mul_le_mul_of_nonneg_left (ih h 0 (by omega)) ha
        obtain rfl : n = h + 2 := by omega
        simp only [Nat.choose_one_right, Nat.choose_zero_right, zero_add] at h₁ ⊢
        push_cast [-Nat.cast_ite] at h₁ ⊢
        linear_combination h₁ + hself (h + 2) + hT
      · rw [Nat.choose_succ_succ' n (j + 1), Nat.choose_succ_succ' n j]
        push_cast [-Nat.cast_ite]
        linear_combination mul_le_mul_of_nonneg_left (ih h (j + 1) (by omega)) ha +
          ih (h + 2) j (by omega) + hT

/-- The closed-walk numbers of the `d`-regular tree are at least `C_l (d - 1)^l`, for `C_l` the
Catalan number: the height profile of a closed walk of length `2 l` is one of the `C_l` Dyck paths
of semilength `l`, and each of its `l` steps away from the root has at least `d - 1` choices
(Hoory–Linial–Wigderson, §5.2.2, p. 485). -/
theorem catalan_mul_pow_le_treeWalkCount (d l : ℕ) :
    catalan l * (d - 1) ^ l ≤ treeWalkCount d (2 * l) 0 := by
  rcases l with _ | j
  · simp
  · have hb := pow_mul_ballot_le_treeWalkCount d (2 * (j + 1)) 0 j (by omega)
    -- The ballot number `C(2j + 2, j + 1) - C(2j + 2, j)` is the Catalan number `C_(j+1)`.
    have hc : (catalan (j + 1) : ℤ) =
        ((2 * (j + 1)).choose (j + 1) : ℤ) - (2 * (j + 1)).choose j := by
      have h₁ : ((j : ℤ) + 2) * catalan (j + 1) = (2 * (j + 1)).choose (j + 1) := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom (j + 1)
      have h₂ : ((2 * (j + 1)).choose (j + 1) : ℤ) * ((j : ℤ) + 1) =
          (2 * (j + 1)).choose j * ((j : ℤ) + 2) := by
        have := Nat.choose_succ_right_eq (2 * (j + 1)) j
        rw [show 2 * (j + 1) - j = j + 2 by omega] at this
        exact_mod_cast this
      refine mul_left_cancel₀ (show (j : ℤ) + 2 ≠ 0 by positivity) ?_
      linear_combination h₁ - h₂
    rw [← hc, add_zero] at hb
    exact_mod_cast (mul_comm _ _).trans_le hb

end TauCeti

namespace SimpleGraph

open Finset TauCeti TauCeti.SerreGraph

section LocallyFinite

variable {V : Type*} (G : SimpleGraph V) [LocallyFinite G]

private def stepPath {v : V} (w : V) (p : G.toSerreGraph.Path v w) :
    {u // u ∈ G.neighborFinset w} ↪ Σ u, G.toSerreGraph.Path v u where
  toFun u := ⟨u.val, p.cons (G.toSerreGraphArrow ((G.mem_neighborFinset w u.val).1 u.property))⟩
  inj' _ _ h := Subtype.ext (congrArg Sigma.fst h)

@[simp]
private theorem stepPath_apply {v w : V} (p : G.toSerreGraph.Path v w)
    (u : {u // u ∈ G.neighborFinset w}) :
    stepPath G w p u =
      ⟨u.val, p.cons (G.toSerreGraphArrow ((G.mem_neighborFinset w u.val).1 u.property))⟩ := (rfl)

private theorem stepPath_disjoint {v : V} {x y : Σ u, G.toSerreGraph.Path v u} (hxy : x ≠ y) :
    Disjoint ((G.neighborFinset x.1).attach.map (stepPath G x.1 x.2))
      ((G.neighborFinset y.1).attach.map (stepPath G y.1 y.2)) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  obtain ⟨⟨u, hu⟩, _, rfl⟩ := mem_map.1 hzx
  obtain ⟨⟨u', hu'⟩, _, hb⟩ := mem_map.1 hzy
  rw [stepPath_apply, stepPath_apply] at hb
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 hb
  have hcons := Quiver.Path.cons.inj (eq_of_heq hp)
  exact hxy (Sigma.ext hcons.1.symm hcons.2.1.symm)

private noncomputable def pathsFrom (v : V) : ℕ → Finset (Σ u, G.toSerreGraph.Path v u)
  | 0 => {⟨v, .nil⟩}
  | ℓ + 1 =>
    open scoped Classical in
    (pathsFrom v ℓ).biUnion fun x => (G.neighborFinset x.1).attach.map (stepPath G x.1 x.2)

private theorem mem_pathsFrom {v : V} {ℓ : ℕ} {z : Σ u, G.toSerreGraph.Path v u} :
    z ∈ pathsFrom G v ℓ ↔ z.2.length = ℓ := by
  classical
  induction ℓ generalizing z with
  | zero =>
    rcases z with ⟨u, p⟩
    constructor
    · intro h
      rcases mem_singleton.1 h with ⟨⟩
      exact Quiver.Path.length_nil
    · intro h
      cases p with
      | nil => exact mem_singleton_self _
      | cons _ _ => simp at h
  | succ ℓ ih =>
    rw [pathsFrom, mem_biUnion]
    constructor
    · rintro ⟨⟨w, q⟩, hq, hmem⟩
      dsimp only at hmem
      obtain ⟨_, _, rfl⟩ := mem_map.1 hmem
      rw [stepPath_apply]
      simpa only [Quiver.Path.length_cons, Nat.add_right_cancel_iff] using ih.1 hq
    · rcases z with ⟨u, p⟩
      intro hp
      cases p with
      | nil => simp at hp
      | @cons w _ q e =>
        simp only [Quiver.Path.length_cons, Nat.add_right_cancel_iff] at hp
        refine ⟨⟨w, q⟩, ih.2 hp,
          mem_map.2 ⟨⟨u, (G.mem_neighborFinset w u).2 (G.adj_of_toSerreGraph_hom e)⟩,
            mem_attach _ _, ?_⟩⟩
        rw [stepPath_apply, G.toSerreGraphArrow_adj_of_toSerreGraph_hom]

private noncomputable def reducedPathsFrom (v : V) (ℓ h : ℕ) :
    Finset (Σ u, G.toSerreGraph.Path v u) :=
  {z ∈ pathsFrom G v ℓ | (Path.reduce G.toSerreGraph z.2).length = h}

private theorem card_reducedPathsFrom_zero (v : V) (h : ℕ) :
    #(reducedPathsFrom G v 0 h) = if h = 0 then 1 else 0 := by
  rcases h with _ | h <;> simp [reducedPathsFrom, pathsFrom, filter_singleton]

private noncomputable def stepFiber {v : V} (x : Σ u, G.toSerreGraph.Path v u) (k : ℕ) :
    Finset {u // u ∈ G.neighborFinset x.1} :=
  {a ∈ (G.neighborFinset x.1).attach |
    (Path.reduce G.toSerreGraph (stepPath G x.1 x.2 a).2).length = k}

private theorem card_reducedPathsFrom_succ (v : V) (ℓ k : ℕ) :
    #(reducedPathsFrom G v (ℓ + 1) k) =
      ∑ x ∈ pathsFrom G v ℓ, #(stepFiber G x k) := by
  classical
  rw [reducedPathsFrom, pathsFrom, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun x _ => ?_
    simp only [stepFiber, filter_map, card_map, Function.comp_def]
  · intro x _ y _ hxy
    exact (stepPath_disjoint G hxy).mono (filter_subset _ _) (filter_subset _ _)

private theorem card_stepFiber_of_reduce_eq_cons {v w y : V}
    {p : G.toSerreGraph.Path v w} {q : G.toSerreGraph.Path v y}
    {f : @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver y w}
    (hp : Path.reduce G.toSerreGraph p = q.cons f) (k : ℕ) :
    #(stepFiber G ⟨w, p⟩ k) =
      (if q.length = k then 1 else 0) +
        (if q.length + 2 = k then G.degree w - 1 else 0) := by
  classical
  have hy : y ∈ G.neighborFinset w :=
    (G.mem_neighborFinset w y).2 (G.adj_of_toSerreGraph_hom f).symm
  have hlen : ∀ a : {u // u ∈ G.neighborFinset w},
      (Path.reduce G.toSerreGraph (stepPath G w p a).2).length =
        if a.val = y then q.length else q.length + 2 := fun ⟨u, hu⟩ => by
    rw [stepPath_apply]
    dsimp only
    split_ifs with huy
    · subst huy
      have hrev : f = Quiver.reverse (G.toSerreGraphArrow ((G.mem_neighborFinset w u).1 hu)) := by
        rw [G.reverse_toSerreGraphArrow]
        exact (G.toSerreGraphArrow_adj_of_toSerreGraph_hom f).symm
      rw [Path.reduce_cons_of_reduce_eq_cons_reverse G.toSerreGraph p q _
        (hp.trans (by rw [hrev]))]
    · have hne : (G.toSerreGraphArrow ((G.mem_neighborFinset w u).1 hu)).val ≠
          G.toSerreGraph.rev f.val :=
        fun heq => huy (G.toSerreGraph.tgt_eq_src_of_val_eq_rev heq)
      rw [Path.reduce_cons_of_reduce_eq_cons_of_ne G.toSerreGraph p q f _ hp hne,
        Quiver.Path.length_cons, Quiver.Path.length_cons]
  have hcard : #(stepFiber G ⟨w, p⟩ k) =
      #{u ∈ G.neighborFinset w | (if u = y then q.length else q.length + 2) = k} := by
    have hfilt : stepFiber G ⟨w, p⟩ k =
        {a ∈ (G.neighborFinset w).attach |
          (if a.val = y then q.length else q.length + 2) = k} :=
      filter_congr fun a _ => by rw [hlen a]
    rw [hfilt, filter_attach (fun u => (if u = y then q.length else q.length + 2) = k),
      card_map, card_attach]
  have herase : {u ∈ (G.neighborFinset w).erase y |
      (if u = y then q.length else q.length + 2) = k} =
      ((G.neighborFinset w).erase y).filter fun _ => q.length + 2 = k :=
    filter_congr fun u hu => by simp [ne_of_mem_erase hu]
  rw [hcard, ← insert_erase hy, filter_insert, ite_eq_left rfl, herase, filter_const]
  split_ifs <;> first | omega | simp [card_erase_of_mem hy, card_neighborFinset_eq_degree]

private theorem card_stepFiber_of_reduce_eq_nil {v : V} {p : G.toSerreGraph.Path v v}
    (hp : Path.reduce G.toSerreGraph p = .nil) (k : ℕ) :
    #(stepFiber G ⟨v, p⟩ k) = if k = 1 then G.degree v else 0 := by
  classical
  have hfilt : stepFiber G ⟨v, p⟩ k =
      (G.neighborFinset v).attach.filter fun _ => k = 1 :=
    filter_congr fun _ _ => by
      dsimp only
      rw [stepPath_apply, Path.reduce_cons_of_reduce_eq_nil G.toSerreGraph p _ hp,
        Quiver.Path.length_toPath, eq_comm]
  rw [hfilt, filter_const]
  split_ifs <;> simp [card_attach, card_neighborFinset_eq_degree]

private theorem card_stepFiber_zero {v : V} (x : Σ u, G.toSerreGraph.Path v u) :
    #(stepFiber G x 0) = if (Path.reduce G.toSerreGraph x.2).length = 1 then 1 else 0 := by
  rcases x with ⟨w, p⟩
  rcases hp : Path.reduce G.toSerreGraph p with _ | @⟨y, _, q, f⟩
  · simp [card_stepFiber_of_reduce_eq_nil G hp 0]
  · simp [card_stepFiber_of_reduce_eq_cons G hp 0]

private theorem card_stepFiber_succ {v : V} (x : Σ u, G.toSerreGraph.Path v u) (h : ℕ) :
    #(stepFiber G x (h + 1)) =
      (if (Path.reduce G.toSerreGraph x.2).length = h then
        if h = 0 then G.degree v else G.degree x.1 - 1
      else 0) +
      (if (Path.reduce G.toSerreGraph x.2).length = h + 2 then 1 else 0) := by
  rcases x with ⟨w, p⟩
  rcases hp : Path.reduce G.toSerreGraph p with _ | @⟨y, _, q, f⟩
  · rw [card_stepFiber_of_reduce_eq_nil G hp (h + 1), Quiver.Path.length_nil]
    rcases h with _ | h <;> simp
  · rw [card_stepFiber_of_reduce_eq_cons G hp (h + 1), Quiver.Path.length_cons, add_comm]
    dsimp only
    congr 1 <;> split_ifs <;> omega

private theorem card_reducedPathsFrom_succ_zero (v : V) (ℓ : ℕ) :
    #(reducedPathsFrom G v (ℓ + 1) 0) = #(reducedPathsFrom G v ℓ 1) := by
  rw [card_reducedPathsFrom_succ]
  simp_rw [card_stepFiber_zero]
  simp [reducedPathsFrom]

private theorem card_reducedPathsFrom_succ_succ (v : V) (ℓ h : ℕ) :
    #(reducedPathsFrom G v (ℓ + 1) (h + 1)) =
      (∑ x ∈ reducedPathsFrom G v ℓ h, if h = 0 then G.degree v else G.degree x.1 - 1) +
        #(reducedPathsFrom G v ℓ (h + 2)) := by
  rw [card_reducedPathsFrom_succ]
  simp_rw [card_stepFiber_succ, sum_add_distrib]
  congr 1
  · rw [reducedPathsFrom, sum_filter]
  · simp [reducedPathsFrom]

private theorem treeWalkCount_le_card_reducedPathsFrom {d : ℕ} (hd : ∀ w, d ≤ G.degree w)
    (v : V) (ℓ h : ℕ) :
    treeWalkCount d ℓ h ≤ #(reducedPathsFrom G v ℓ h) := by
  induction ℓ generalizing h with
  | zero => simp [card_reducedPathsFrom_zero]
  | succ ℓ ih =>
    cases h with
    | zero =>
      rw [treeWalkCount_succ_zero, card_reducedPathsFrom_succ_zero]
      exact ih 1
    | succ h =>
      rw [treeWalkCount_succ_succ, card_reducedPathsFrom_succ_succ]
      refine Nat.add_le_add ?_ (ih (h + 2))
      calc (if h = 0 then d else d - 1) * treeWalkCount d ℓ h
          ≤ (if h = 0 then d else d - 1) * #(reducedPathsFrom G v ℓ h) :=
            Nat.mul_le_mul_left _ (ih h)
        _ = ∑ _x ∈ reducedPathsFrom G v ℓ h, (if h = 0 then d else d - 1) := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ reducedPathsFrom G v ℓ h,
              (if h = 0 then G.degree v else G.degree x.1 - 1) := by
            refine sum_le_sum fun x _ => ?_
            split_ifs
            · exact hd v
            · exact Nat.sub_le_sub_right (hd x.1) 1

private theorem card_reducedPathsFrom_eq_treeWalkCount {d : ℕ} (hd : G.IsRegularOfDegree d)
    (v : V) (ℓ h : ℕ) :
    #(reducedPathsFrom G v ℓ h) = treeWalkCount d ℓ h := by
  induction ℓ generalizing h with
  | zero => simp [card_reducedPathsFrom_zero]
  | succ ℓ ih =>
    cases h with
    | zero =>
      rw [card_reducedPathsFrom_succ_zero, treeWalkCount_succ_zero, ih 1]
    | succ h =>
      rw [card_reducedPathsFrom_succ_succ, treeWalkCount_succ_succ, ih (h + 2)]
      have hdeg : ∀ x ∈ reducedPathsFrom G v ℓ h,
          (if h = 0 then G.degree v else G.degree x.1 - 1) = if h = 0 then d else d - 1 := by
        intro x _
        simp [hd v, hd x.1]
      rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm, ih h]

omit [LocallyFinite G] in
private def walkToSigmaPath (v : V) : G.Walk v v ↪ Σ u, G.toSerreGraph.Path v u :=
  (Walk.serrePathEquiv G v v).toEmbedding.trans
    (Function.Embedding.sigmaMk (β := fun u => G.toSerreGraph.Path v u) v)

omit [LocallyFinite G] in
@[simp]
private theorem walkToSigmaPath_apply {v : V} (p : G.Walk v v) :
    walkToSigmaPath G v p = ⟨v, p.toSerrePath⟩ := by
  simp [walkToSigmaPath, Function.Embedding.sigmaMk]

private theorem card_walk_eq_card_map_walkToSigmaPath [DecidableEq V] (v : V) (ℓ : ℕ) :
    Fintype.card {p : G.Walk v v | p.length = ℓ} =
      #((G.finsetWalkLength ℓ v v).map (walkToSigmaPath G v)) := by
  rw [G.card_set_walk_length_eq v v ℓ, card_map]

private theorem reducedPathsFrom_zero_subset_map_finsetWalkLength [DecidableEq V]
    (v : V) (ℓ : ℕ) :
    reducedPathsFrom G v ℓ 0 ⊆ (G.finsetWalkLength ℓ v v).map (walkToSigmaPath G v) := by
  rintro ⟨u, p⟩ hz
  obtain ⟨hlen, hred⟩ := mem_filter.1 hz
  have hvu : v = u :=
    (G.serrePathToWalk (Path.reduce G.toSerreGraph p)).eq_of_length_eq_zero
      (by rw [G.length_serrePathToWalk, hred])
  subst hvu
  refine mem_map.2 ⟨G.serrePathToWalk p, (G.mem_finsetWalkLength_iff).2 ?_, ?_⟩
  · rw [G.length_serrePathToWalk]
    exact (mem_pathsFrom G).1 hlen
  · simp

/-- In a locally finite simple graph of minimum degree at least `d`, the number of closed walks
of length `ℓ` at any vertex `v` is at least `treeWalkCount d ℓ 0`. -/
theorem treeWalkCount_le_card_walk [DecidableEq V] {d : ℕ} (hd : ∀ w, d ≤ G.degree w)
    (v : V) (ℓ : ℕ) :
    treeWalkCount d ℓ 0 ≤ Fintype.card {p : G.Walk v v | p.length = ℓ} := by
  rw [card_walk_eq_card_map_walkToSigmaPath G v ℓ]
  exact (treeWalkCount_le_card_reducedPathsFrom G hd v ℓ 0).trans
    (card_le_card (reducedPathsFrom_zero_subset_map_finsetWalkLength G v ℓ))

omit [LocallyFinite G] in
private theorem length_reduce_toSerrePath_eq_zero_of_isAcyclic {v : V} {ℓ : ℕ}
    {p : G.Walk v v} (hplen : p.length = ℓ)
    (hAcyc : (G.induce (G.ball v ((ℓ / 2 : ℕ) + 1 : ℕ∞))).IsAcyclic) :
    (Path.reduce G.toSerreGraph p.toSerrePath).length = 0 := by
  let S : Set V := G.ball v ((ℓ / 2 : ℕ) + 1 : ℕ∞)
  let qWalk : G.Walk v v := G.serrePathToWalk (Path.reduce G.toSerreGraph p.toSerrePath)
  have hsub : ∀ w ∈ qWalk.support, w ∈ S := fun w hw => by
    rw [SimpleGraph.mem_ball, SimpleGraph.edist_comm, ENat.lt_natCast_add_one_iff, ← hplen]
    exact G.edist_le_half_length_of_mem_support
      ((G.support_serrePathToWalk_reduce_sublist p).subset hw)
  let q := qWalk.induce S hsub
  have hred : Path.IsReduced (G.induce S).toSerreGraph q.toSerrePath := by
    rw [Walk.isReduced_toSerrePath_induce_iff, G.toSerrePath_serrePathToWalk]
    exact Path.isReduced_reduce G.toSerreGraph p.toSerrePath
  have hq0 : q.length = 0 :=
    (Walk.isPath_iff_nil.1 ((hAcyc.isReduced_toSerrePath_iff q).1 hred)).length_eq_zero
  exact (G.length_serrePathToWalk _).symm.trans ((Walk.length_induce hsub).symm.trans hq0)

/-- In a locally finite `d`-regular graph, if `G.ball v ((ℓ / 2 : ℕ) + 1 : ℕ∞)` induces an acyclic
subgraph, then the number of closed walks of length `ℓ` at `v` equals `treeWalkCount d ℓ 0`. -/
theorem card_walk_eq_treeWalkCount_of_isAcyclic [DecidableEq V] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (v : V) (ℓ : ℕ)
    (hAcyc : (G.induce (G.ball v ((ℓ / 2 : ℕ) + 1 : ℕ∞))).IsAcyclic) :
    Fintype.card {p : G.Walk v v | p.length = ℓ} = treeWalkCount d ℓ 0 := by
  rw [card_walk_eq_card_map_walkToSigmaPath G v ℓ,
    ← card_reducedPathsFrom_eq_treeWalkCount G hd v ℓ 0]
  refine congrArg card
    (Subset.antisymm ?_ (reducedPathsFrom_zero_subset_map_finsetWalkLength G v ℓ))
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hz
  have hplen : p.length = ℓ := (G.mem_finsetWalkLength_iff).1 hp
  rw [walkToSigmaPath_apply]
  exact mem_filter.2 ⟨(mem_pathsFrom G).2 ((Walk.length_toSerrePath p).trans hplen),
    length_reduce_toSerrePath_eq_zero_of_isAcyclic G hplen hAcyc⟩

end LocallyFinite

section Fintype

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a finite simple graph of minimum degree at least `d`, the `(v, v)` entry of the `ℓ`-th
power of the adjacency matrix over an ordered semiring is at least `treeWalkCount d ℓ 0`. -/
theorem treeWalkCount_le_adjMatrix_pow_apply {α : Type*} [Semiring α] [PartialOrder α]
    [IsOrderedRing α] {d : ℕ} (hd : ∀ w, d ≤ G.degree w) (v : V) (ℓ : ℕ) :
    (treeWalkCount d ℓ 0 : α) ≤ (G.adjMatrix α ^ ℓ) v v := by
  rw [G.adjMatrix_pow_apply_eq_card_walk ℓ v v]
  exact Nat.mono_cast (G.treeWalkCount_le_card_walk hd v ℓ)

/-- In a finite `d`-regular graph, if `G.ball v ((ℓ / 2 : ℕ) + 1 : ℕ∞)` induces an acyclic
subgraph, then `(G.adjMatrix α ^ ℓ) v v = (treeWalkCount d ℓ 0 : α)` over any semiring `α`. -/
theorem adjMatrix_pow_apply_eq_treeWalkCount_of_isAcyclic {α : Type*} [Semiring α] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (v : V) (ℓ : ℕ)
    (hAcyc : (G.induce (G.ball v ((ℓ / 2 : ℕ) + 1 : ℕ∞))).IsAcyclic) :
    (G.adjMatrix α ^ ℓ) v v = (treeWalkCount d ℓ 0 : α) := by
  rw [G.adjMatrix_pow_apply_eq_card_walk ℓ v v]
  exact congrArg Nat.cast (G.card_walk_eq_treeWalkCount_of_isAcyclic hd v ℓ hAcyc)

end Fintype

end SimpleGraph
