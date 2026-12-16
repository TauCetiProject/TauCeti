/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Decomposition
public import TauCeti.Combinatorics.Network.MixedCapacity
public import TauCeti.Combinatorics.Network.VertexSplitting.Traffic

/-!
# The split-network reduction for local vertex Menger

Split every vertex into an entrance and an exit. To count only internal visits, start at the
exit of `s` and stop at the entrance of `t`. Give the original arrows and the two terminal split
arrows capacity one more than the sum of all vertex capacities. For distinct terminals with no
direct arrow, deleting all nonterminals separates them. Thus a minimum cut costs less.

The cut correspondence specializes the mixed separators of
`TauCeti.Combinatorics.Network.MixedCapacity`. For flows the relevant correspondence is between
unit copies of paths and the path part of an integral flow. Discarding cycles matters since a
circulation can contribute to traffic through a vertex without increasing the value of the flow.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Springer, 2000,
  Section 3.2.4 and the proof of Theorem 7.3.1.
-/

public section

namespace TauCeti

open Finset SplitHom

universe u v

variable {V : Type u} {Q : V → V → Type v} {s t : V}

/-! ### Weak duality -/

/-- **Weak duality for vertex-capacitated packings.** A family of `s`–`t` walks in which every
vertex `v` other than `s` and `t` lies on at most `c v` members has at most `∑ v ∈ X, c v`
members, for every set `X` of vertices avoiding `s` and `t` whose deletion leaves `t` unreachable
from `s`. -/
theorem card_le_sum_of_not_reachableAvoiding [DecidableEq V] {ι : Type*} [Fintype ι]
    {P : ι → ArrowWalk Q s t} {c : V → ℕ}
    (hP : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) {X : Finset V} (hs : s ∉ X)
    (ht : t ∉ X) (hX : ¬ReachableAvoiding Q (X : Set V) s t) :
    Fintype.card ι ≤ ∑ v ∈ X, c v := by
  have h (i : ι) : ∃ v ∈ (P i).vertices, v ∈ X := by
    by_contra! h
    exact hX (reachableAvoiding_def.2 ⟨P i, fun v hv hvX ↦ h v hv hvX⟩)
  choose g hg hgX using h
  rw [← card_univ, card_eq_sum_card_fiberwise fun i _ ↦ hgX i]
  refine sum_le_sum fun v hv ↦ (card_le_card fun i hi ↦ ?_).trans
    (hP v (ne_of_mem_of_not_mem hv hs) (ne_of_mem_of_not_mem hv ht))
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hi ▸ hg i

/-- The unit vertex capacity constraint is exactly pairwise internal disjointness. -/
theorem pairwise_internallyDisjoint_iff_card_filter_le_one [DecidableEq V] {ι : Type*}
    [Fintype ι] {P : ι → ArrowWalk Q s t} :
    (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ↔
      ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ 1 := by
  simp only [Pairwise, ArrowWalk.internallyDisjoint_def, card_le_one, mem_filter, mem_univ,
    true_and]
  grind

/-! ### Capacities -/

variable [Fintype V] {c : V → ℕ}

/-- The large capacity in the vertex Menger reduction. -/
def vertexMengerBound (c : V → ℕ) : ℤ := (∑ v, (c v : ℤ)) + 1

theorem vertexMengerBound_def (c : V → ℕ) :
    vertexMengerBound c = (∑ v, (c v : ℤ)) + 1 := (rfl)

/-- Every set of vertices weighs strictly less than the large capacity. -/
theorem sum_lt_vertexMengerBound (c : V → ℕ) (X : Finset V) :
    ∑ v ∈ X, (c v : ℤ) < vertexMengerBound c := by
  rw [vertexMengerBound_def, Int.lt_add_one_iff]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Int.natCast_nonneg _

theorem vertexMengerBound_pos (c : V → ℕ) : 0 < vertexMengerBound c := by
  simpa using sum_lt_vertexMengerBound c ∅

/-- The mixed weight is below the large capacity exactly when no arrows are selected.
This applies even before checking that the selected vertices and arrows separate the terminals. -/
theorem sum_add_sum_lt_vertexMengerBound_iff {α : Type*} (c : V → ℕ) (X : Finset V)
    (F : Finset α) :
    (∑ v ∈ X, (c v : ℤ)) + (∑ _ ∈ F, vertexMengerBound c) < vertexMengerBound c ↔ F = ∅ := by
  constructor
  · intro h
    refine eq_empty_iff_forall_notMem.2 fun a ha ↦ h.not_ge ?_
    exact (single_le_sum (f := fun _ ↦ vertexMengerBound c)
      (fun _ _ ↦ (vertexMengerBound_pos c).le) ha).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ Int.natCast_nonneg _))
  · rintro rfl
    simpa using sum_lt_vertexMengerBound c X

variable [DecidableEq V]

/-- Split capacities for local vertex Menger. Only the split arrows of nonterminals have the
prescribed vertex capacities. -/
def vertexMengerCapacity (c : V → ℕ) (s t : V) : Assignment (SplitHom Q) ℤ :=
  assignment (fun _ _ _ ↦ vertexMengerBound c)
    fun v ↦ if v = s ∨ v = t then vertexMengerBound c else c v

theorem vertexMengerCapacity_def (c : V → ℕ) (s t : V) :
    vertexMengerCapacity (Q := Q) c s t =
      assignment (fun _ _ _ ↦ vertexMengerBound c)
        (fun v ↦ if v = s ∨ v = t then vertexMengerBound c else c v) := (rfl)

@[simp]
theorem vertexMengerCapacity_original {x y : V} (e : Q x y) :
    vertexMengerCapacity c s t (original e) = vertexMengerBound c := by
  rw [vertexMengerCapacity_def, assignment_original]

@[simp]
theorem vertexMengerCapacity_split (v : V) :
    vertexMengerCapacity (Q := Q) c s t (split v) =
      if v = s ∨ v = t then vertexMengerBound c else c v := by
  rw [vertexMengerCapacity_def, assignment_split]

theorem vertexMengerCapacity_nonneg (c : V → ℕ) (s t : V) :
    0 ≤ vertexMengerCapacity (Q := Q) c s t := by
  have h := (vertexMengerBound_pos c).le
  rw [vertexMengerCapacity_def, ← assignment_zero, assignment_le_assignment_iff]
  exact ⟨fun _ _ _ ↦ h, fun v ↦ ite_nonneg h (Int.natCast_nonneg _)⟩

/-! ### Cuts and separators -/

omit [Fintype V] [DecidableEq V] in
/-- With no direct arrow between distinct terminals, deleting all nonterminals separates them. -/
theorem not_reachableAvoiding_nonterminals (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    ¬ReachableAvoiding Q {v | v ≠ s ∧ v ≠ t} s t := by
  intro h
  obtain ⟨p, hp⟩ := reachableAvoiding_def.1 h
  obtain ⟨v, hv, hvs, hvt⟩ := p.exists_mem_vertices_ne_ne hst hadj
  exact hp v hv ⟨hvs, hvt⟩

variable [∀ x y, Fintype (Q x y)] {S : Finset (V × Bool)}

/-- The capacity of a terminal cut is the weight of its cut vertices plus the large capacity
for each crossing original arrow. -/
theorem arrowSum_vertexMengerCapacity (c : V → ℕ)
    (hs : (s, true) ∈ S) (ht : (t, false) ∉ S) :
    arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ =
      (∑ v ∈ cutVertices S, (c v : ℤ)) + ∑ _ ∈ cutArrows Q S, vertexMengerBound c := by
  rw [vertexMengerCapacity_def]
  exact arrowSum_assignment_compl_eq_weight hs ht fun v hvs hvt ↦
    ite_eq_right (not_or.mpr ⟨hvs, hvt⟩)

/-- A cheap split cut gives a terminal-excluding vertex separator of exactly its capacity. -/
theorem vertexSeparator_of_arrowSum_vertexMengerCapacity_lt (hst : s ≠ t)
    (hs : (s, true) ∈ S) (ht : (t, false) ∉ S)
    (h : arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ < vertexMengerBound c) :
    s ∉ cutVertices S ∧ t ∉ cutVertices S ∧
      ¬ReachableAvoiding Q (cutVertices S : Set V) s t ∧
      arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ =
        ∑ v ∈ cutVertices S, (c v : ℤ) := by
  rw [arrowSum_vertexMengerCapacity c hs ht, sum_add_sum_lt_vertexMengerBound_iff] at h
  have hsep := isMixedSeparator_cutVertices_cutArrows (Q := Q) hst hs ht
  rw [h, isMixedSeparator_empty_iff] at hsep
  refine ⟨hsep.1, hsep.2.1, hsep.2.2, ?_⟩
  rw [arrowSum_vertexMengerCapacity c hs ht, h, sum_empty, add_zero]

/-- Every vertex separator gives a split cut of no greater capacity. -/
theorem exists_arrowSum_vertexMengerCapacity_le_of_vertexSeparator (c : V → ℕ)
    {X : Finset V} (hs : s ∉ X) (ht : t ∉ X) (hX : ¬ReachableAvoiding Q (X : Set V) s t) :
    ∃ S : Finset (V × Bool), (s, true) ∈ S ∧ (t, false) ∉ S ∧
      arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ ≤ ∑ v ∈ X, (c v : ℤ) := by
  have hsep := isMixedSeparator_empty_iff.2 ⟨hs, ht, hX⟩
  obtain ⟨S, hs', ht', hV, hF⟩ := hsep.exists_cutVertices_subset
  refine ⟨S, hs', ht', ?_⟩
  rw [arrowSum_vertexMengerCapacity c hs' ht', subset_empty.1 hF, sum_empty, add_zero]
  exact sum_le_sum_of_subset_of_nonneg hV fun _ _ _ ↦ Int.natCast_nonneg _

/-- For distinct nonadjacent terminals the split network has a cut below the large capacity. -/
theorem exists_arrowSum_vertexMengerCapacity_lt (c : V → ℕ) (hst : s ≠ t)
    (hadj : IsEmpty (Q s t)) :
    ∃ S : Finset (V × Bool), (s, true) ∈ S ∧ (t, false) ∉ S ∧
      arrowSum (vertexMengerCapacity (Q := Q) c s t) S Sᶜ < vertexMengerBound c := by
  obtain ⟨S, hs, ht, h⟩ := exists_arrowSum_vertexMengerCapacity_le_of_vertexSeparator c
    (Q := Q) (s := s) (t := t) (X := {v | v ≠ s ∧ v ≠ t}) (by simp) (by simp)
    (by simpa using not_reachableAvoiding_nonterminals hst hadj)
  exact ⟨S, hs, ht, h.trans_lt (sum_lt_vertexMengerBound c _)⟩

/-! ### Flows and packings -/

/-- Removing the cycles of an integral split flow and projecting its unit paths gives a packing
of its value. The packing recovers the path assignment on every original arrow and its usage
at each nonterminal is exactly the path assignment on that split arrow. -/
theorem PathCycleDecomposition.exists_paths_card_eq_val_vertexMenger
    {f : Flow (vertexMengerCapacity (Q := Q) c s t) (s, true) (t, false)}
    (D : PathCycleDecomposition f.toFun) (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk Q s t), (k : ℤ) = f.val ∧ (∀ i, (P i).IsPath) ∧
      originalAssignment D.pathAssignment = ∑ i, walkAssignment (P i) (1 : ℤ) ∧
      ∀ v, v ≠ s → v ≠ t →
        D.pathAssignment (split v) = (#{i | v ∈ (P i).vertices} : ℤ) ∧
        #{i | v ∈ (P i).vertices} ≤ c v := by
  obtain ⟨k, P, hk, hp, hsum⟩ := D.exists_paths_sum_walkAssignment_eq
  refine ⟨k, fun i ↦ (P i).splitProj, hk, fun i ↦ (hp i).splitProj_of_ne hst,
    ?_, fun v hvs hvt ↦ ?_⟩
  · simp only [← hsum, originalAssignment_sum, originalAssignment_walkAssignment]
  have heq : D.pathAssignment (split v) = (#{i | v ∈ (P i).splitProj.vertices} : ℤ) := by
    rw [← hsum, sum_walkAssignment_split (fun i ↦ (hp i).nodup_arrows) _ hvs hvt, nsmul_one]
  have hle := (D.pathAssignment_le _ _ (split v)).trans (f.le_upper (split v))
  rw [heq, vertexMengerCapacity_split, ite_eq_right (not_or.mpr ⟨hvs, hvt⟩)] at hle
  exact ⟨heq, Int.ofNat_le.mp hle⟩

variable {ι : Type*} [Fintype ι]

omit [∀ x y, Fintype (Q x y)] in
/-- A packing has too few members to exceed the large capacity on any single arrow. -/
theorem card_lt_vertexMengerBound (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    {P : ι → ArrowWalk Q s t} (hP : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) :
    (Fintype.card ι : ℤ) < vertexMengerBound c := by
  have h := card_le_sum_of_not_reachableAvoiding hP (X := {v | v ≠ s ∧ v ≠ t})
    (by simp) (by simp) (by simpa using not_reachableAvoiding_nonterminals hst hadj)
  refine lt_of_le_of_lt ?_ (sum_lt_vertexMengerBound c {v | v ≠ s ∧ v ≠ t})
  exact_mod_cast h

omit [∀ x y, Fintype (Q x y)] in
private theorem sum_walkAssignment_le_vertexMengerCapacity
    {L : ι → ArrowWalk (SplitHom Q) (s, true) (t, false)}
    (hL : ∀ i, (L i).arrows.Nodup) (hcard : (Fintype.card ι : ℤ) ≤ vertexMengerBound c)
    (husage : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (L i).splitProj.vertices} ≤ c v) :
    ∑ i, walkAssignment (L i) (1 : ℤ) ≤ vertexMengerCapacity c s t := by
  have hbound {x y} (e : SplitHom Q x y) :
      (∑ i, walkAssignment (L i) (1 : ℤ)) e ≤ vertexMengerBound c := by
    simp only [Fintype.sum_apply]
    exact (sum_le_sum fun i _ ↦ walkAssignment_le (hL i) (q := (1 : ℤ)) zero_le_one e).trans
      (by simpa using hcard)
  rw [vertexMengerCapacity_def, ← assignment_originalAssignment (∑ i, walkAssignment (L i) (1 : ℤ)),
    assignment_le_assignment_iff]
  refine ⟨fun x y e ↦ ?_, fun v ↦ ?_⟩
  · rw [originalAssignment_apply]
    exact hbound (original e)
  · dsimp only
    split_ifs with hv
    · exact hbound (split v)
    · obtain ⟨hvs, hvt⟩ := not_or.mp hv
      rw [sum_walkAssignment_split hL _ hvs hvt, nsmul_one]
      exact_mod_cast husage v hvs hvt

/-- Lifting a packing gives a split flow of its size, with a unit on every occurrence of an
original arrow and exactly the vertex usage on every nonterminal split arrow. -/
theorem exists_vertexMengerFlow_of_paths (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    {P : ι → ArrowWalk Q s t} (hP : ∀ i, (P i).IsPath)
    (husage : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) :
    ∃ f : Flow (vertexMengerCapacity (Q := Q) c s t) (s, true) (t, false),
      f.val = Fintype.card ι ∧
      originalAssignment f.toFun = ∑ i, walkAssignment (P i) (1 : ℤ) ∧
      ∀ v, v ≠ s → v ≠ t → f.toFun (split v) = (#{i | v ∈ (P i).vertices} : ℤ) := by
  choose L hL using fun i ↦ ((P i).existsUnique_splitProj_eq_of_ne hst).exists
  have hp (i : ι) : (L i).IsPath :=
    (ArrowWalk.isPath_splitProj_of_exit.1 (by rw [hL]; exact hP i)).1
  have hle := sum_walkAssignment_le_vertexMengerCapacity (fun i ↦ (hp i).nodup_arrows)
    (card_lt_vertexMengerBound hst hadj husage).le (by simpa only [hL] using husage)
  have hval : excessAt (∑ i, walkAssignment (L i) (1 : ℤ)) (t, false) = Fintype.card ι := by
    rw [excessAt_sum_walkAssignment]
    simp
  refine ⟨{ toFun := ∑ i, walkAssignment (L i) 1
            mem_Icc := ⟨sum_nonneg fun i _ ↦ walkAssignment_nonneg (L i) zero_le_one, hle⟩
            conserve := ?_
            excessAt_sink_nonneg := (Int.natCast_nonneg _).trans hval.ge },
    BoundedFlow.val_def _ |>.trans hval, ?_, fun v hvs hvt ↦ ?_⟩
  · intro x hs ht
    rw [excessAt_sum_walkAssignment]
    simp [hs, ht]
  · simp only [originalAssignment_sum, originalAssignment_walkAssignment, hL]
  · simpa only [hL, nsmul_one] using
      sum_walkAssignment_split (fun i ↦ (hp i).nodup_arrows) (1 : ℤ) hvs hvt

end TauCeti
