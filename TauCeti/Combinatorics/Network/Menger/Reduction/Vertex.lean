/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Menger.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The vertex-splitting reduction for vertex Menger

This file packages the standard reduction of vertex-capacitated packings of directed `s`–`t`
paths to ordinary flows over `ℤ`. Let `c v : ℕ` be a capacity on every vertex of a finite vertex
type and put `M = ∑ v, c v + 1`. Every vertex is split into an entrance and an exit
(`TauCeti.SplitHom`); the split arrow of a vertex `v` other than `s` and `t` gets capacity `c v`,
while every original arrow and the split arrows of `s` and `t` get the large capacity `M`. The
terminals are the exit `s⁺` of `s` and the entrance `t⁻` of `t`.

Cuts and vertex separators correspond. A cut is mapped to the vertices whose split arrows leave
it and the original arrows leaving it (`TauCeti.SplitHom.cutVertices` and
`TauCeti.SplitHom.cutArrows`); its capacity is the vertex capacity of the former plus `M` times
the number of the latter. So a cut of capacity below `M` crosses no original arrow, and its
crossing split arrows form a vertex separator of exactly its capacity. Conversely, every vertex
separator gives a cut of capacity at most its weight. When there is no arrow from `s` to `t`, some
cut, and hence every minimum cut, has capacity below `M`.

Packings and flows correspond. A packing, a finite family of `s`–`t` paths in which each vertex
`v` other than `s` and `t` lies on at most `c v` members, gives a flow whose value is the number
of members, carrying on each split arrow the number of members through its vertex. Conversely,
every flow decomposes, after removing cycles, into a packing with as many members as its value, the
number of members through `v` being at most the value on the split arrow of `v`.

Together these maps carry a maximum flow and a minimum cut of the split network to a maximum
packing and a minimum vertex separator of equal size, which is the vertex-capacitated form of
Menger's theorem (`TauCeti.exists_paths_vertexSeparator_sum_eq`).

## Main definitions

* `TauCeti.vertexMengerBound c`: the large capacity `M = ∑ v, c v + 1`.
* `TauCeti.vertexMengerCapacity c s t`: the capacities of the split network.
* `TauCeti.vertexMengerNetwork c s t`: the split network with these capacities.
* `TauCeti.vertexMengerFlowOfPaths`: the flow carried by a packing.

## Main results

* `TauCeti.arrowSum_vertexMengerCapacity_eq_sum_cutVertices` and
  `TauCeti.isMixedSeparator_cutVertices_of_arrowSum_vertexMengerCapacity_lt`: a cut of capacity
  below `M` gives a vertex separator of the same weight.
* `TauCeti.IsMixedSeparator.exists_arrowSum_vertexMengerCapacity_le`: a vertex separator gives a
  cut of no greater capacity.
* `TauCeti.exists_arrowSum_vertexMengerCapacity_lt_vertexMengerBound`: without an arrow from `s` to
  `t`, some cut has capacity below `M`.
* `TauCeti.val_vertexMengerFlowOfPaths`: a packing gives a flow of its size.
* `TauCeti.Flow.exists_paths_card_eq_val_vertexMenger`: a flow gives a packing of its value.
* `TauCeti.Flow.IsMaximum.exists_isMixedSeparator_sum_eq_val`: the value of a maximum flow is the
  weight of a vertex separator.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Springer, 2000,
  Section 3.2.4 and the proof of Theorem 7.3.1.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.
-/

public section

namespace TauCeti

open Finset SplitHom

universe u v

variable {V : Type u} {Q : V → V → Type v} {c : V → ℕ} {s t : V}

/-! ### The capacities -/

section Capacity

variable [Fintype V]

variable (c) in
/-- The large capacity of the vertex-Menger reduction: one more than the total vertex capacity. -/
def vertexMengerBound : ℤ :=
  ∑ v, (c v : ℤ) + 1

variable (c) in
theorem vertexMengerBound_def : vertexMengerBound c = ∑ v, (c v : ℤ) + 1 :=
  (rfl)

/-- The total capacity of any set of vertices is smaller than the large capacity. -/
theorem sum_lt_vertexMengerBound (X : Finset V) : ∑ v ∈ X, (c v : ℤ) < vertexMengerBound c := by
  rw [vertexMengerBound_def, Int.lt_add_one_iff]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ ↦ by positivity

/-- The large capacity is positive. -/
theorem vertexMengerBound_pos : 0 < vertexMengerBound c := by
  simpa using sum_lt_vertexMengerBound (c := c) ∅

variable [DecidableEq V]

variable (c s t) in
/-- The capacities of the split arrows in the vertex-Menger reduction: the vertex capacity `c v`
for every vertex `v` other than `s` and `t`, and the large capacity for `s` and `t`. -/
def vertexMengerSplitCapacity : V → ℤ :=
  fun v ↦ if v = s ∨ v = t then vertexMengerBound c else c v

theorem vertexMengerSplitCapacity_of_ne {v : V} (hs : v ≠ s) (ht : v ≠ t) :
    vertexMengerSplitCapacity c s t v = c v := by
  simp [vertexMengerSplitCapacity, hs, ht]

theorem vertexMengerSplitCapacity_of_eq_or_eq {v : V} (hv : v = s ∨ v = t) :
    vertexMengerSplitCapacity c s t v = vertexMengerBound c := by
  simp [vertexMengerSplitCapacity, hv]

theorem vertexMengerSplitCapacity_nonneg (v : V) : 0 ≤ vertexMengerSplitCapacity c s t v := by
  by_cases hv : v = s ∨ v = t
  · rw [vertexMengerSplitCapacity_of_eq_or_eq hv]
    exact vertexMengerBound_pos.le
  · rw [not_or] at hv
    rw [vertexMengerSplitCapacity_of_ne hv.1 hv.2]
    positivity

variable (c s t) in
/-- The capacities of the vertex-Menger split network: the large capacity on every original arrow,
and `vertexMengerSplitCapacity c s t` on the split arrows. -/
def vertexMengerCapacity : Assignment (SplitHom Q) ℤ :=
  assignment (fun _ _ _ ↦ vertexMengerBound c) (vertexMengerSplitCapacity c s t)

variable (c s t) in
theorem vertexMengerCapacity_def :
    vertexMengerCapacity (Q := Q) c s t =
      assignment (fun _ _ _ ↦ vertexMengerBound c) (vertexMengerSplitCapacity c s t) :=
  (rfl)

@[simp]
theorem vertexMengerCapacity_original {v w : V} (e : Q v w) :
    vertexMengerCapacity c s t (original e) = vertexMengerBound c := by
  rw [vertexMengerCapacity_def, assignment_original]

@[simp]
theorem vertexMengerCapacity_split (v : V) :
    vertexMengerCapacity (Q := Q) c s t (split v) = vertexMengerSplitCapacity c s t v := by
  rw [vertexMengerCapacity_def, assignment_split]

/-- Every capacity of the vertex-Menger split network is nonnegative. -/
theorem vertexMengerCapacity_nonneg : 0 ≤ vertexMengerCapacity (Q := Q) c s t := by
  rw [vertexMengerCapacity_def, ← assignment_zero, assignment_le_assignment_iff]
  exact ⟨fun _ _ _ ↦ vertexMengerBound_pos.le, vertexMengerSplitCapacity_nonneg⟩

variable (Q c s t) in
/-- The integer network used by the vertex-splitting reduction of vertex Menger. The body is
exposed because the dependent arrow family occurs in the types of the projection lemmas below. -/
@[expose]
def vertexMengerNetwork : Network ℤ (V × Bool) :=
  SplitHom.network (fun _ _ _ ↦ vertexMengerBound c : Assignment Q ℤ)
    (fun _ ↦ vertexMengerBound_pos.le)
    (vertexMengerSplitCapacity c s t) vertexMengerSplitCapacity_nonneg

@[simp]
theorem vertexMengerNetwork_Hom : (vertexMengerNetwork Q c s t).Hom = SplitHom Q :=
  (rfl)

@[simp]
theorem vertexMengerNetwork_lower {x y : V × Bool} (e : (vertexMengerNetwork Q c s t).Hom x y) :
    (vertexMengerNetwork Q c s t).lower e = 0 :=
  (rfl)

@[simp]
theorem vertexMengerNetwork_upper {x y : V × Bool} (e : (vertexMengerNetwork Q c s t).Hom x y) :
    (vertexMengerNetwork Q c s t).upper e = vertexMengerCapacity c s t e :=
  (rfl)

end Capacity

/-! ### Cuts and vertex separators -/

section Cut

variable [Fintype V] [DecidableEq V] [∀ v w, Fintype (Q v w)] {S : Finset (V × Bool)}

/-- **Cuts of the vertex-Menger network.** The capacity of a vertex set of the split network
containing the exit of `s` but not the entrance of `t` is the vertex capacity of the vertices whose
split arrows leave it plus the large capacity for every original arrow leaving it. -/
theorem arrowSum_vertexMengerCapacity_compl (hs : (s, true) ∈ S) (ht : (t, false) ∉ S) :
    arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ =
      ∑ v ∈ cutVertices S, (c v : ℤ) + #(cutArrows Q S) * vertexMengerBound c := by
  rw [vertexMengerCapacity_def, arrowSum_assignment_compl_eq_weight hs ht
    (c := fun v ↦ (c v : ℤ)) fun _ ↦ vertexMengerSplitCapacity_of_ne, sum_const, nsmul_eq_mul]

/-- A cut of the vertex-Menger network of capacity below the large capacity crosses no original
arrow. -/
theorem cutArrows_eq_empty_of_arrowSum_vertexMengerCapacity_lt
    (hsmall : arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ < vertexMengerBound c) :
    cutArrows Q S = ∅ := by
  refine eq_empty_of_forall_notMem fun ⟨v, w, e⟩ h ↦ ?_
  rw [mem_cutArrows] at h
  have hle := apply_le_arrowSum (vertexMengerCapacity_nonneg (c := c) (s := s) (t := t)) h.1
    (mem_compl.2 h.2) (original e)
  rw [vertexMengerCapacity_original] at hle
  exact hsmall.not_ge hle

/-- A cut of the vertex-Menger network of capacity below the large capacity has capacity equal to
the vertex capacity of the vertices whose split arrows leave it. -/
theorem arrowSum_vertexMengerCapacity_eq_sum_cutVertices
    (hsmall : arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ < vertexMengerBound c) :
    arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ = ((∑ v ∈ cutVertices S, c v : ℕ) : ℤ) := by
  -- A split arrow leaving `S` has capacity below the large capacity, so its vertex is neither
  -- `s` nor `t`.
  have hlt {v : V} (hv : v ∈ cutVertices S) :
      vertexMengerSplitCapacity c s t v < vertexMengerBound c := by
    rw [mem_cutVertices] at hv
    have hle := apply_le_arrowSum (vertexMengerCapacity_nonneg (Q := Q) (c := c) (s := s) (t := t))
      hv.1 (mem_compl.2 hv.2) (split v)
    rw [vertexMengerCapacity_split] at hle
    exact hle.trans_lt hsmall
  rw [vertexMengerCapacity_def, arrowSum_assignment_compl,
    cutArrows_eq_empty_of_arrowSum_vertexMengerCapacity_lt hsmall, sum_empty, add_zero,
    Nat.cast_sum]
  refine sum_congr rfl fun v hv ↦ vertexMengerSplitCapacity_of_ne ?_ ?_
  · rintro rfl
    exact (hlt hv).ne (vertexMengerSplitCapacity_of_eq_or_eq (.inl rfl))
  · rintro rfl
    exact (hlt hv).ne (vertexMengerSplitCapacity_of_eq_or_eq (.inr rfl))

/-- **Cuts give vertex separators.** For distinct terminals, the vertices whose split arrows leave
a cut of the vertex-Menger network of capacity below the large capacity form a vertex separator:
they avoid `s` and `t`, and every walk from `s` to `t` visits one of them. -/
theorem isMixedSeparator_cutVertices_of_arrowSum_vertexMengerCapacity_lt (hst : s ≠ t)
    (hs : (s, true) ∈ S) (ht : (t, false) ∉ S)
    (hsmall : arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ < vertexMengerBound c) :
    IsMixedSeparator (cutVertices S) (∅ : Finset (Σ v w, Q v w)) s t := by
  rw [← cutArrows_eq_empty_of_arrowSum_vertexMengerCapacity_lt hsmall]
  exact isMixedSeparator_cutVertices_cutArrows hst hs ht

/-- **Vertex separators give cuts.** Every vertex separator `X` between `s` and `t` gives a vertex
set of the split network containing the exit of `s` but not the entrance of `t` whose capacity in
the vertex-Menger network is at most the weight `∑ v ∈ X, c v`. -/
theorem IsMixedSeparator.exists_arrowSum_vertexMengerCapacity_le {X : Finset V}
    (hX : IsMixedSeparator X (∅ : Finset (Σ v w, Q v w)) s t) :
    ∃ S : Finset (V × Bool), (s, true) ∈ S ∧ (t, false) ∉ S ∧
      arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ ≤ ((∑ v ∈ X, c v : ℕ) : ℤ) := by
  obtain ⟨S, hs, ht, hS⟩ := hX.exists_arrowSum_le (cap := fun _ _ _ ↦ vertexMengerBound c)
    (c := vertexMengerSplitCapacity c s t) (by simp) fun v _ ↦ vertexMengerSplitCapacity_nonneg v
  refine ⟨S, hs, ht, ?_⟩
  rw [vertexMengerCapacity_def]
  refine hS.trans_eq ?_
  rw [sum_empty, add_zero, Nat.cast_sum]
  refine sum_congr rfl fun v hv ↦ vertexMengerSplitCapacity_of_ne ?_ ?_
  · rintro rfl
    exact hX.source_notMem hv
  · rintro rfl
    exact hX.target_notMem hv

/-- When there is no arrow from `s` to `t`, some vertex set of the split network containing the
exit of `s` but not the entrance of `t` has capacity below the large capacity in the vertex-Menger
network: the exit of `s` together with the entrances of all vertices other than `t`, whose leaving
arrows are the split arrows of the vertices other than `s` and `t`. -/
theorem exists_arrowSum_vertexMengerCapacity_lt_vertexMengerBound (hadj : IsEmpty (Q s t)) :
    ∃ S : Finset (V × Bool), (s, true) ∈ S ∧ (t, false) ∉ S ∧
      arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ < vertexMengerBound c := by
  let S : Finset (V × Bool) := insert (s, true) (univ.filter fun x ↦ x.2 = false ∧ x.1 ≠ t)
  have hs : (s, true) ∈ S := mem_insert_self _ _
  have ht : (t, false) ∉ S := by simp [S]
  -- The only original arrows leaving `S` would run from `s` to `t`.
  have hF : cutArrows Q S = ∅ := by
    refine eq_empty_of_forall_notMem fun ⟨v, w, e⟩ h ↦ ?_
    obtain ⟨rfl, rfl⟩ : v = s ∧ w = t := by simpa [S] using h
    exact hadj.false e
  refine ⟨S, hs, ht, ?_⟩
  rw [arrowSum_vertexMengerCapacity_compl hs ht, hF, card_empty, Nat.cast_zero, zero_mul, add_zero]
  exact sum_lt_vertexMengerBound _

end Cut

/-! ### Packings and flows -/

section Packing

variable [Fintype V] [DecidableEq V] [∀ v w, Fintype (Q v w)]

/-- The unit assignment of a path brings into each vertex other than its start one unit if the path
visits it, and nothing otherwise. -/
private theorem arrowSum_walkAssignment_one_univ_singleton {p : ArrowWalk Q s t} (hp : p.IsPath)
    {v : V} (hv : v ≠ s) :
    arrowSum (walkAssignment p (1 : ℤ)) univ {v} = if v ∈ p.vertices then 1 else 0 := by
  split_ifs with h
  · exact arrowSum_walkAssignment_univ_singleton_eq_of_mem_vertices hp hv h
  · rw [arrowSum_walkAssignment_univ_singleton,
      List.count_eq_zero.2 fun h' ↦ h (List.mem_of_mem_tail h'), zero_nsmul]

variable {ι : Type*} [Fintype ι] {P : ι → ArrowWalk Q s t}

/-- The unit assignments of a family of paths bring into each vertex other than the start the
number of members visiting it. -/
private theorem arrowSum_sum_walkAssignment_one_univ_singleton (hP : ∀ i, (P i).IsPath) {v : V}
    (hv : v ≠ s) :
    arrowSum (∑ i, walkAssignment (P i) (1 : ℤ)) univ {v} = #{i | v ∈ (P i).vertices} := by
  rw [arrowSum_sum]
  simp [arrowSum_walkAssignment_one_univ_singleton (hP _) hv]

omit [DecidableEq V] in
/-- The unit assignments of a family of paths bring nothing into their common start. -/
private theorem arrowSum_sum_walkAssignment_one_univ_singleton_self (hP : ∀ i, (P i).IsPath) :
    arrowSum (∑ i, walkAssignment (P i) (1 : ℤ)) univ {s} = 0 := by
  rw [arrowSum_sum]
  simp [arrowSum_walkAssignment_univ_singleton_start_eq_zero (hP _)]

/-- The split assignment carried by a family of `s`–`t` paths: one unit on each original arrow
for every member traversing it, and on the split arrow of each vertex other than `s` and `t` the
number of members visiting it. -/
private noncomputable def pathSplitAssignment (P : ι → ArrowWalk Q s t) :
    Assignment (SplitHom Q) ℤ :=
  assignment (∑ i, walkAssignment (P i) 1) fun v ↦
    if v = s ∨ v = t then 0 else #{i | v ∈ (P i).vertices}

omit [Fintype V] [∀ v w, Fintype (Q v w)] in
/-- Every member of a family of `s`–`t` paths visits `t`. -/
private theorem card_filter_target_mem_vertices :
    #{i | t ∈ (P i).vertices} = Fintype.card ι := by
  rw [filter_true_of_mem fun i _ ↦ @Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ (P i), card_univ]

/-- The split assignment of a family of paths is conserved away from `s⁺` and `t⁻`, and its excess
at `t⁻` is the number of members. -/
private theorem excessAt_pathSplitAssignment (hst : s ≠ t) (hP : ∀ i, (P i).IsPath) :
    (∀ x : V × Bool, x ≠ (s, true) → x ≠ (t, false) → excessAt (pathSplitAssignment P) x = 0) ∧
      excessAt (pathSplitAssignment P) (t, false) = Fintype.card ι := by
  have hexcess (v : V) : excessAt (∑ i, walkAssignment (P i) (1 : ℤ)) v =
      (if v = t then (Fintype.card ι : ℤ) else 0) - if v = s then (Fintype.card ι : ℤ) else 0 := by
    rw [excessAt_sum_walkAssignment]
    split_ifs <;> simp
  have hout (v : V) : arrowSum (∑ i, walkAssignment (P i) (1 : ℤ)) {v} univ =
      arrowSum (∑ i, walkAssignment (P i) (1 : ℤ)) univ {v} -
        excessAt (∑ i, walkAssignment (P i) (1 : ℤ)) v := by
    rw [excessAt_eq_arrowSum_sub]
    abel
  refine ⟨?_, ?_⟩
  · rintro ⟨v, _ | _⟩ hs ht
    · have hvt : v ≠ t := fun h ↦ ht (h ▸ rfl)
      rw [pathSplitAssignment, excessAt_entrance, originalAssignment_assignment, assignment_split]
      by_cases hvs : v = s
      · subst hvs
        simp [arrowSum_sum_walkAssignment_one_univ_singleton_self hP]
      · simp [arrowSum_sum_walkAssignment_one_univ_singleton hP hvs, hvs, hvt]
    · have hvs : v ≠ s := fun h ↦ hs (h ▸ rfl)
      rw [pathSplitAssignment, excessAt_exit, originalAssignment_assignment, assignment_split,
        hout, hexcess, arrowSum_sum_walkAssignment_one_univ_singleton hP hvs]
      by_cases hvt : v = t
      · subst hvt
        simp [hvs]
      · simp [hvs, hvt]
  · rw [pathSplitAssignment, excessAt_entrance, originalAssignment_assignment, assignment_split,
      arrowSum_sum_walkAssignment_one_univ_singleton hP hst.symm, card_filter_target_mem_vertices]
    simp

omit [∀ v w, Fintype (Q v w)] in
/-- A packing of `s`–`t` paths has fewer members than the large capacity when there is no arrow
from `s` to `t`. -/
private theorem card_lt_vertexMengerBound (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    (hc : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) :
    (Fintype.card ι : ℤ) < vertexMengerBound c := by
  obtain ⟨hs, ht, hX⟩ := isMixedSeparator_empty_iff.1 (isMixedSeparator_filter_ne_and_ne hst hadj)
  have := card_le_sum_of_not_reachableAvoiding hc hs ht hX
  exact lt_of_le_of_lt (by exact_mod_cast this) (sum_lt_vertexMengerBound _)

omit [∀ v w, Fintype (Q v w)] in
/-- The split assignment of a packing lies between zero and the vertex-Menger capacities. -/
private theorem pathSplitAssignment_mem_Icc (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    (hP : ∀ i, (P i).IsPath) (hc : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) :
    pathSplitAssignment P ∈ Set.Icc 0 (vertexMengerCapacity c s t) := by
  rw [Set.mem_Icc, pathSplitAssignment, vertexMengerCapacity_def, ← assignment_zero,
    assignment_le_assignment_iff, assignment_le_assignment_iff]
  refine ⟨⟨fun _ _ e ↦ ?_, fun v ↦ ?_⟩, fun _ _ e ↦ ?_, fun v ↦ ?_⟩
  · simp only [Pi.zero_apply, Fintype.sum_apply]
    exact sum_nonneg fun i _ ↦ walkAssignment_nonneg (P i) (zero_le_one : (0 : ℤ) ≤ 1) _ _ e
  · simp only [Pi.zero_apply]
    split_ifs <;> positivity
  · -- Each member carries at most one unit on an arrow, and there are fewer than `M` members.
    simp only [Fintype.sum_apply]
    refine (sum_le_sum fun i _ ↦ walkAssignment_le (hP i).nodup_arrows zero_le_one e).trans ?_
    simpa using (card_lt_vertexMengerBound hst hadj hc).le
  · dsimp only
    split_ifs with hv
    · rw [vertexMengerSplitCapacity_of_eq_or_eq hv]
      exact vertexMengerBound_pos.le
    · rw [not_or] at hv
      rw [vertexMengerSplitCapacity_of_ne hv.1 hv.2]
      exact_mod_cast hc v hv.1 hv.2

/-- **Packings give flows.** For distinct terminals with no arrow from `s` to `t`, a finite family
of `s`–`t` paths in which every vertex `v` other than `s` and `t` lies on at most `c v` members
gives an `s⁺`–`t⁻` flow of the vertex-Menger network. It carries one unit on each original arrow for
every member traversing it, and on the split arrow of each vertex other than `s` and `t` the number
of members visiting it; its value is the number of members
(`TauCeti.val_vertexMengerFlowOfPaths`). -/
noncomputable def vertexMengerFlowOfPaths (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    (P : ι → ArrowWalk Q s t) (hP : ∀ i, (P i).IsPath)
    (hc : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) :
    Flow (vertexMengerCapacity (Q := Q) c s t) (s, true) (t, false) where
  toFun := pathSplitAssignment P
  mem_Icc := pathSplitAssignment_mem_Icc hst hadj hP hc
  conserve := (excessAt_pathSplitAssignment hst hP).1
  excessAt_sink_nonneg := by
    rw [(excessAt_pathSplitAssignment hst hP).2]
    positivity

/-- The flow carried by a packing: the values of its members on the original arrows, and on the
split arrow of each vertex other than `s` and `t` the number of members visiting it. -/
theorem vertexMengerFlowOfPaths_toFun (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    (hP : ∀ i, (P i).IsPath) (hc : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) :
    (vertexMengerFlowOfPaths hst hadj P hP hc).toFun =
      assignment (∑ i, walkAssignment (P i) (1 : ℤ)) fun v ↦
        if v = s ∨ v = t then 0 else (#{i | v ∈ (P i).vertices} : ℤ) :=
  (rfl)

/-- The flow carried by a packing has the values of its members on the original arrows. -/
@[simp]
theorem originalAssignment_vertexMengerFlowOfPaths (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    (hP : ∀ i, (P i).IsPath) (hc : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) :
    originalAssignment (vertexMengerFlowOfPaths hst hadj P hP hc).toFun =
      ∑ i, walkAssignment (P i) 1 := by
  rw [vertexMengerFlowOfPaths_toFun, originalAssignment_assignment]

/-- The flow carried by a packing has, on the split arrow of each vertex other than `s` and `t`,
the number of members visiting it. -/
theorem vertexMengerFlowOfPaths_apply_split (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    (hP : ∀ i, (P i).IsPath) (hc : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v)
    {v : V} (hvs : v ≠ s) (hvt : v ≠ t) :
    (vertexMengerFlowOfPaths hst hadj P hP hc).toFun (split v) = #{i | v ∈ (P i).vertices} := by
  rw [vertexMengerFlowOfPaths_toFun, assignment_split]
  simp [hvs, hvt]

/-- The flow carried by a packing has value the number of members. -/
@[simp]
theorem val_vertexMengerFlowOfPaths (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    (hP : ∀ i, (P i).IsPath) (hc : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) :
    (vertexMengerFlowOfPaths hst hadj P hP hc).val = Fintype.card ι := by
  rw [BoundedFlow.val_def]
  exact (excessAt_pathSplitAssignment hst hP).2

/-- **Flows give packings.** For distinct terminals, every `s⁺`–`t⁻` flow `g` of the vertex-Menger
network yields a family of `g.val` directed `s`–`t` paths in which the number of members visiting
a vertex `v` other than `s` and `t` is at most the value of `g` on the split arrow of `v`, and hence
at most `c v`. -/
theorem Flow.exists_paths_card_eq_val_vertexMenger
    (g : Flow (vertexMengerCapacity (Q := Q) c s t) (s, true) (t, false)) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk Q s t), (k : ℤ) = g.val ∧ (∀ i, (P i).IsPath) ∧
      ∀ v, v ≠ s → v ≠ t →
        (#{i | v ∈ (P i).vertices} : ℤ) ≤ g.toFun (split v) ∧ #{i | v ∈ (P i).vertices} ≤ c v := by
  rcases eq_or_ne s t with rfl | hst
  · -- For `s = t`, the paths of length zero at `s` visit no other vertex.
    refine ⟨g.val.toNat, fun _ ↦ .nil s, Int.toNat_of_nonneg g.val_nonneg,
      fun _ ↦ ArrowWalk.isPath_nil s, fun v hvs _ ↦ ?_⟩
    simp [ArrowWalk.vertices, hvs, g.nonneg (split v)]
  obtain ⟨k, P, hk, hP, -, hPv⟩ := g.splitProj.exists_paths_card_eq_val_card_filter_le
  refine ⟨k, P, hk.trans (Flow.val_splitProj hst g), hP, fun v hvs hvt ↦ ?_⟩
  have hin : arrowSum g.splitProj.toFun univ {v} ≤ g.toFun (split v) := by
    -- The type of `g` is that of a split flow only after unfolding `vertexMengerCapacity`, so the
    -- projection lemma is instantiated explicitly.
    rw [Flow.splitProj_toFun (cap := fun _ _ _ ↦ vertexMengerBound c)
      (φ := vertexMengerSplitCapacity c s t) g]
    exact arrowSum_originalAssignment_univ_singleton_le v le_rfl
      (g.conserve _ (by simp) (by simpa using hvt))
  have hsplit := g.le_upper (split v)
  rw [vertexMengerCapacity_split, vertexMengerSplitCapacity_of_ne hvs hvt] at hsplit
  have h := (hPv v hvs).trans hin
  exact ⟨h, by exact_mod_cast h.trans hsplit⟩

/-- **Max-flow/min-cut for the vertex-Menger network.** For distinct terminals with no arrow from
`s` to `t`, the value of a maximum `s⁺`–`t⁻` flow of the vertex-Menger network is the weight of some
vertex separator between `s` and `t`. -/
theorem Flow.IsMaximum.exists_isMixedSeparator_sum_eq_val (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    {g : Flow (vertexMengerCapacity (Q := Q) c s t) (s, true) (t, false)} (hg : g.IsMaximum) :
    ∃ X : Finset V, IsMixedSeparator X (∅ : Finset (Σ v w, Q v w)) s t ∧
      ((∑ v ∈ X, c v : ℕ) : ℤ) = g.val := by
  obtain ⟨S, hs, ht, hval⟩ := hg.exists_val_eq_arrowSum (by simp)
  obtain ⟨S', hs', ht', hS'⟩ :=
    exists_arrowSum_vertexMengerCapacity_lt_vertexMengerBound (Q := Q) (c := c) hadj
  have hsmall : arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ < vertexMengerBound c :=
    hval ▸ (g.val_le_arrowSum hs' ht').trans_lt hS'
  exact ⟨cutVertices S,
    isMixedSeparator_cutVertices_of_arrowSum_vertexMengerCapacity_lt hst hs ht hsmall,
    ((arrowSum_vertexMengerCapacity_eq_sum_cutVertices hsmall).symm.trans hval.symm)⟩

end Packing

end TauCeti
