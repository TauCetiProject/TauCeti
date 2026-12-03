/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.MixedCapacity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# The cut reduction for local vertex Menger

Let `Q` be a finite arrow family on a finite vertex type, let `s` and `t` be distinct, and give
each vertex `v` a natural-number capacity `c v`. This file defines the standard large-capacity
split network used in the local vertex form of Menger's theorem. Original arrows and the split
arrows of the terminals have capacity

`M = (∑ v, c v) + 1`,

while every other split arrow at `v` has capacity `c v`.

A vertex separator gives a cut of no greater capacity. Conversely, every terminal-separating cut
of capacity below `M` crosses no original arrow, so its crossing split arrows form a vertex
separator whose weight is exactly the cut capacity. If there is no arrow from `s` to `t`, such a
cut below `M` exists. These statements are the cut/separator half of the vertex-capacitated local
Menger reduction; the flow/path-packing correspondence is separate.

## Main results

* `TauCeti.exists_vertexMengerCut_le`: a vertex separator gives a cut of no greater capacity.
* `TauCeti.vertexMengerCut_spec`: a cut below the large capacity gives a vertex separator of
  exactly the same weight.
* `TauCeti.exists_vertexMengerCut_lt_largeCapacity`: for nonadjacent distinct terminals, a cut
  below the large capacity exists.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927).
* L. R. Ford, D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.
-/

public section

namespace TauCeti

open Finset

universe u v

variable {V : Type u} {Q : V → V → Type v} {s t : V}

/-! ### Capacities -/

/-- The capacity assigned to original arrows in the local vertex-Menger reduction. It is one
larger than the total vertex capacity, so a cut below it cannot cross an original arrow. -/
def vertexMengerLargeCapacity [Fintype V] (c : V → ℕ) : ℤ :=
  ∑ v, (c v : ℤ) + 1

/-- The large capacity in the local vertex-Menger reduction is positive. -/
theorem vertexMengerLargeCapacity_pos [Fintype V] (c : V → ℕ) :
    0 < vertexMengerLargeCapacity c := by
  unfold vertexMengerLargeCapacity
  positivity

/-- Split-arrow capacities in the local vertex-Menger reduction: the large capacity at the two
terminals, and the given vertex capacity everywhere else. -/
def vertexMengerSplitCapacity [Fintype V] [DecidableEq V] (c : V → ℕ) (s t : V) : V → ℤ :=
  fun v ↦ if v = s ∨ v = t then vertexMengerLargeCapacity c else c v

@[simp]
theorem vertexMengerSplitCapacity_of_eq_or_eq [Fintype V] [DecidableEq V] (c : V → ℕ)
    {v : V} (hv : v = s ∨ v = t) :
    vertexMengerSplitCapacity c s t v = vertexMengerLargeCapacity c := by
  simp [vertexMengerSplitCapacity, hv]

theorem vertexMengerSplitCapacity_of_ne [Fintype V] [DecidableEq V] (c : V → ℕ)
    {v : V} (hvs : v ≠ s) (hvt : v ≠ t) : vertexMengerSplitCapacity c s t v = c v := by
  simp [vertexMengerSplitCapacity, hvs, hvt]

/-- Capacities on the split network for the local vertex-Menger reduction: the large capacity on
every original arrow, and `vertexMengerSplitCapacity` on the split arrows. -/
def vertexMengerCapacity [Fintype V] [DecidableEq V] (Q : V → V → Type v) (c : V → ℕ)
    (s t : V) : Assignment (SplitHom Q) ℤ :=
  SplitHom.assignment (fun _ _ _ ↦ vertexMengerLargeCapacity c)
    (vertexMengerSplitCapacity c s t)

@[simp]
theorem vertexMengerCapacity_original [Fintype V] [DecidableEq V] (c : V → ℕ)
    (s t : V) {x y : V} (e : Q x y) : vertexMengerCapacity Q c s t (SplitHom.original e) =
      vertexMengerLargeCapacity c := by
  rw [vertexMengerCapacity, SplitHom.assignment_original]

@[simp]
theorem vertexMengerCapacity_split [Fintype V] [DecidableEq V] (c : V → ℕ) (s t v : V) :
    vertexMengerCapacity Q c s t (SplitHom.split v) = vertexMengerSplitCapacity c s t v := by
  rw [vertexMengerCapacity, SplitHom.assignment_split]

/-- Every capacity in the local vertex-Menger split network is nonnegative. -/
theorem vertexMengerCapacity_nonneg [Fintype V] [DecidableEq V] (c : V → ℕ) (s t : V) :
    0 ≤ vertexMengerCapacity Q c s t := by
  rw [vertexMengerCapacity, ← SplitHom.assignment_zero,
    SplitHom.assignment_le_assignment_iff]
  refine ⟨fun _ _ _ ↦ (vertexMengerLargeCapacity_pos c).le, fun v ↦ ?_⟩
  by_cases hv : v = s ∨ v = t
  · simp [vertexMengerSplitCapacity, hv, (vertexMengerLargeCapacity_pos c).le]
  · simp [vertexMengerSplitCapacity, hv]

/-! ### Separators and small cuts -/

/-- A vertex separator gives a terminal-separating cut in the split network whose capacity is no
greater than the separator's weight. -/
theorem exists_vertexMengerCut_le [Fintype V] [DecidableEq V] [∀ v w, Fintype (Q v w)]
    (c : V → ℕ) {X : Finset V} (hs : s ∉ X) (ht : t ∉ X)
    (hX : ¬ReachableAvoiding Q (X : Set V) s t) :
    ∃ S : Finset (V × Bool), (s, true) ∈ S ∧ (t, false) ∉ S ∧
      arrowSum (vertexMengerCapacity Q c s t) S Sᶜ ≤ ∑ v ∈ X, (c v : ℤ) := by
  have hsep : IsMixedSeparator X (∅ : Finset (Σ v w, Q v w)) s t :=
    isMixedSeparator_empty_iff.2 ⟨hs, ht, hX⟩
  obtain ⟨S, hSs, hSt, hS⟩ := hsep.exists_arrowSum_le
    (cap := fun _ _ _ ↦ vertexMengerLargeCapacity c)
    (c := vertexMengerSplitCapacity c s t) (fun _ h ↦ by simp at h)
    (fun v _ ↦ by
      by_cases hv : v = s ∨ v = t
      · simp [vertexMengerSplitCapacity, hv, (vertexMengerLargeCapacity_pos c).le]
      · simp [vertexMengerSplitCapacity, hv])
  refine ⟨S, hSs, hSt, ?_⟩
  rw [sum_empty, add_zero] at hS
  calc
    _ ≤ ∑ v ∈ X, vertexMengerSplitCapacity c s t v := hS
    _ = ∑ v ∈ X, (c v : ℤ) := by
      apply sum_congr rfl
      intro v hv
      exact vertexMengerSplitCapacity_of_ne c
        (ne_of_mem_of_not_mem hv hs) (ne_of_mem_of_not_mem hv ht)

/-- A cut below the large capacity crosses no original arrow. -/
theorem cutArrows_eq_empty_of_vertexMengerCut_lt [Fintype V] [DecidableEq V]
    [∀ v w, Fintype (Q v w)] (c : V → ℕ) {S : Finset (V × Bool)}
    (hsmall : arrowSum (vertexMengerCapacity Q c s t) S Sᶜ < vertexMengerLargeCapacity c) :
    SplitHom.cutArrows Q S = ∅ := by
  ext a
  constructor
  · intro ha
    have ha' := (SplitHom.mem_cutArrows (Q := Q) (S := S)).1 ha
    have hle := apply_le_arrowSum (S := S) (T := Sᶜ)
      (vertexMengerCapacity_nonneg (Q := Q) c s t) ha'.1
      (by simpa using ha'.2) (SplitHom.original a.2.2)
    rw [vertexMengerCapacity_original] at hle
    exact (not_lt_of_ge hle hsmall).elim
  · simp

/-- **Small cuts give vertex separators.** A terminal-separating cut below the large capacity has
no crossing original arrow. Its crossing split arrows therefore give a vertex separator, and the
cut capacity is exactly the separator's weight. -/
theorem vertexMengerCut_spec [Fintype V] [DecidableEq V] [∀ v w, Fintype (Q v w)]
    (c : V → ℕ) (hst : s ≠ t) {S : Finset (V × Bool)} (hs : (s, true) ∈ S)
    (ht : (t, false) ∉ S)
    (hsmall : arrowSum (vertexMengerCapacity Q c s t) S Sᶜ < vertexMengerLargeCapacity c) :
    s ∉ SplitHom.cutVertices S ∧ t ∉ SplitHom.cutVertices S ∧
      ¬ReachableAvoiding Q (SplitHom.cutVertices S : Set V) s t ∧
      arrowSum (vertexMengerCapacity Q c s t) S Sᶜ =
        ∑ v ∈ SplitHom.cutVertices S, (c v : ℤ) := by
  have hF : SplitHom.cutArrows Q S = ∅ :=
    cutArrows_eq_empty_of_vertexMengerCut_lt c hsmall
  have hsep := SplitHom.isMixedSeparator_cutVertices_cutArrows (Q := Q) hst hs ht
  rw [hF] at hsep
  obtain ⟨hXs, hXt, hX⟩ := isMixedSeparator_empty_iff.1 hsep
  refine ⟨hXs, hXt, hX, ?_⟩
  rw [vertexMengerCapacity,
    SplitHom.arrowSum_assignment_compl_eq_weight hs ht
      (fun v hvs hvt ↦ vertexMengerSplitCapacity_of_ne c hvs hvt), hF, sum_empty, add_zero]

/-- For distinct terminals with no arrow from the source to the sink, the local vertex-Menger
split network has a terminal-separating cut below the large capacity. -/
theorem exists_vertexMengerCut_lt_largeCapacity [Fintype V] [DecidableEq V]
    [∀ v w, Fintype (Q v w)] (c : V → ℕ) (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    ∃ S : Finset (V × Bool), (s, true) ∈ S ∧ (t, false) ∉ S ∧
      arrowSum (vertexMengerCapacity Q c s t) S Sᶜ < vertexMengerLargeCapacity c := by
  let X : Finset V := {v | v ≠ s ∧ v ≠ t}
  have hs : s ∉ X := by simp [X]
  have ht : t ∉ X := by simp [X]
  have hX : ¬ReachableAvoiding Q (X : Set V) s t := by
    intro h
    obtain ⟨p, hp⟩ := reachableAvoiding_def.1 h
    obtain ⟨v, hv, hvs, hvt⟩ := p.exists_mem_vertices_ne_ne hst hadj
    exact hp v hv (by simp [X, hvs, hvt])
  obtain ⟨S, hSs, hSt, hS⟩ := exists_vertexMengerCut_le c hs ht hX
  refine ⟨S, hSs, hSt, hS.trans_lt ?_⟩
  calc
    ∑ v ∈ X, (c v : ℤ) ≤ ∑ v, (c v : ℤ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ ↦ by positivity
    _ < vertexMengerLargeCapacity c := by
      rw [vertexMengerLargeCapacity]
      omega

end TauCeti
