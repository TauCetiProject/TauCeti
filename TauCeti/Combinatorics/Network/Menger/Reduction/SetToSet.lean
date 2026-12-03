/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.AuxiliaryTerminals.VertexSplitting
import TauCeti.Combinatorics.Network.MixedCapacity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# The cut reduction for vertex-capacitated set-to-set Menger

Let `Q` be a finite arrow family on a finite vertex type, let `A` and `B` be sets of vertices,
and give each vertex `v` a natural-number capacity `c v`. This file defines the standard network
obtained by splitting every vertex and adjoining a fresh source and sink. Original arrows and
both kinds of auxiliary-terminal arrow have capacity

`M = (∑ v, c v) + 1`,

while the split arrow at `v` has capacity `c v`.

Every set separating `A` from `B` gives a source-to-sink cut of no greater capacity. Conversely,
every cut of capacity below `M` crosses only split arrows; the corresponding original vertices
separate `A` from `B`, and their total weight is the cut capacity. This is the cut/separator half
of the vertex-capacitated set-to-set Menger reduction. The packing/flow correspondence is separate.

## Main results

* `TauCeti.exists_setVertexMengerCut_le`: a vertex separator gives a cut of no greater capacity.
* `TauCeti.setVertexMengerCut_spec`: a cut below the large capacity gives a separator of exactly
  the same weight.
* `TauCeti.exists_setVertexMengerCut_lt_largeCapacity`: a cut below the large capacity always
  exists.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927).
* L. R. Ford, D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.
-/

public section

namespace TauCeti

open Finset Sum

universe u v

variable {V : Type u} {Q : V → V → Type v} {A B : Finset V}

/-! ### Capacities -/

/-- The capacity assigned to original and auxiliary-terminal arrows in the vertex-capacitated
set-to-set Menger reduction. It is one larger than the total vertex capacity. -/
def setVertexMengerLargeCapacity [Fintype V] (c : V → ℕ) : ℤ :=
  ∑ v, (c v : ℤ) + 1

/-- The large capacity in the vertex-capacitated set-to-set Menger reduction is positive. -/
theorem setVertexMengerLargeCapacity_pos [Fintype V] (c : V → ℕ) :
    0 < setVertexMengerLargeCapacity c := by
  unfold setVertexMengerLargeCapacity
  positivity

/-- Capacities on the split network with auxiliary terminals used for vertex-capacitated
set-to-set Menger: `c v` on the split arrow of `v`, and the large capacity on every other arrow. -/
def setVertexMengerCapacity [Fintype V] (Q : V → V → Type v) (c : V → ℕ)
    (A B : Finset V) : Assignment (SplitAuxTerminalHom Q A B) ℤ :=
  SplitAuxTerminalHom.capacity (fun _ _ _ ↦ setVertexMengerLargeCapacity c)
    (fun v ↦ c v) (fun _ ↦ setVertexMengerLargeCapacity c)
    (fun _ ↦ setVertexMengerLargeCapacity c)

@[simp]
theorem setVertexMengerCapacity_original [Fintype V] (c : V → ℕ) (A B : Finset V)
    {x y : V} (e : Q x y) :
    setVertexMengerCapacity Q c A B
        (AuxTerminalHom.original (SplitHom.original e)) = setVertexMengerLargeCapacity c := by
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.capacity_original]

@[simp]
theorem setVertexMengerCapacity_split [Fintype V] (c : V → ℕ) (A B : Finset V) (x : V) :
    setVertexMengerCapacity Q c A B
        (AuxTerminalHom.original (SplitHom.split x)) = c x := by
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.capacity_split]

@[simp]
theorem setVertexMengerCapacity_source [Fintype V] (c : V → ℕ) (B : Finset V)
    {x : V × Bool} (hx : x ∈ SplitAuxTerminalHom.entrances A) :
    setVertexMengerCapacity Q c A B (AuxTerminalHom.source hx) =
      setVertexMengerLargeCapacity c := by
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.capacity_source]

@[simp]
theorem setVertexMengerCapacity_sink [Fintype V] (c : V → ℕ) (A : Finset V)
    {x : V × Bool} (hx : x ∈ SplitAuxTerminalHom.exits B) :
    setVertexMengerCapacity Q c A B (AuxTerminalHom.sink hx) =
      setVertexMengerLargeCapacity c := by
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.capacity_sink]

/-- Every capacity in the vertex-capacitated set-to-set Menger network is nonnegative. -/
theorem setVertexMengerCapacity_nonneg [Fintype V] (c : V → ℕ) (A B : Finset V) :
    0 ≤ setVertexMengerCapacity Q c A B := by
  apply SplitAuxTerminalHom.capacity_nonneg
  · exact fun _ _ _ ↦ (setVertexMengerLargeCapacity_pos c).le
  · exact fun _ ↦ by positivity
  · exact fun _ _ ↦ (setVertexMengerLargeCapacity_pos c).le
  · exact fun _ _ ↦ (setVertexMengerLargeCapacity_pos c).le

/-! ### Separators give cuts -/

/-- The split-vertex source side associated to a separator contains all source entrances, contains
no sink exits, and crosses only split arrows belonging to the separator. -/
private theorem exists_splitSourceSide_of_setSeparator [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] {X : Finset V}
    (hX : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableAvoiding Q (X : Set V) a b) :
    ∃ T : Finset (V × Bool), SplitAuxTerminalHom.entrances A ⊆ T ∧
      Disjoint (SplitAuxTerminalHom.exits B) T ∧ SplitHom.cutVertices T ⊆ X ∧
      SplitHom.cutArrows Q T = ∅ := by
  classical
  let R (v : V) : Prop := ∃ a ∈ A, ReachableAvoiding Q (X : Set V) a v
  let T : Finset (V × Bool) :=
    {x | x.2 = true ∧ R x.1 ∨
      x.2 = false ∧ (x.1 ∈ A ∨ ∃ u, R u ∧ Nonempty (Q u x.1))}
  have hT_true (x : V) : (x, true) ∈ T ↔ R x := by simp [T]
  have hT_false (x : V) :
      (x, false) ∈ T ↔ x ∈ A ∨ ∃ u, R u ∧ Nonempty (Q u x) := by
    simp [T]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, b⟩ hx
    rw [SplitAuxTerminalHom.mem_entrances] at hx
    dsimp only at hx ⊢
    cases hx.2
    rw [hT_false]
    exact Or.inl hx.1
  · rw [disjoint_left]
    rintro ⟨x, b⟩ hxB hxT
    rw [SplitAuxTerminalHom.mem_exits] at hxB
    dsimp only at hxB hxT ⊢
    cases hxB.2
    rw [hT_true] at hxT
    obtain ⟨a, ha, hab⟩ := hxT
    exact hX a ha x hxB.1 hab
  · intro x hx
    rw [SplitHom.mem_cutVertices, hT_false, hT_true] at hx
    by_contra hxX
    apply hx.2
    rcases hx.1 with hxA | ⟨u, hu, e⟩
    · exact ⟨x, hxA, ReachableAvoiding.refl hxX⟩
    · obtain ⟨a, ha, hua⟩ := hu
      exact ⟨a, ha, hua.tail e.some hxX⟩
  · ext a
    constructor
    · intro ha
      rw [SplitHom.mem_cutArrows, hT_true, hT_false] at ha
      exact (ha.2 (Or.inr ⟨a.1, ha.1, ⟨a.2.2⟩⟩)).elim
    · simp

/-- A vertex separator between `A` and `B` gives a source-to-sink cut in the split auxiliary
network whose capacity is no greater than the separator's weight. -/
theorem exists_setVertexMengerCut_le [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] (c : V → ℕ) {X : Finset V}
    (hX : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableAvoiding Q (X : Set V) a b) :
    ∃ S : Finset ((V × Bool) ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (setVertexMengerCapacity Q c A B) S Sᶜ ≤ ∑ v ∈ X, (c v : ℤ) := by
  classical
  obtain ⟨T, hentrances, hexits, hcut, harrows⟩ :=
    exists_splitSourceSide_of_setSeparator (Q := Q) hX
  let S : Finset ((V × Bool) ⊕ Bool) := insert (inr false) (T.map Function.Embedding.inl)
  have hsource : inr false ∈ S := by simp [S]
  have hsink : inr true ∉ S := by simp [S]
  refine ⟨S, hsource, hsink, ?_⟩
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.arrowSum_capacity
    (fun _ _ _ ↦ setVertexMengerLargeCapacity c) (fun v ↦ (c v : ℤ))
    (fun _ ↦ setVertexMengerLargeCapacity c) (fun _ ↦ setVertexMengerLargeCapacity c)
    hsource hsink]
  have htoLeft : S.toLeft = T := by ext x; simp [S]
  rw [htoLeft, sdiff_eq_empty_iff_subset.2 hentrances,
    Finset.disjoint_iff_inter_eq_empty.1 hexits, harrows]
  simp only [sum_empty, zero_add, add_zero]
  exact sum_le_sum_of_subset_of_nonneg hcut fun v _ _ ↦ by positivity

/-! ### Small cuts give separators -/

/-- A small source-to-sink cut contains every entrance attached to the fresh source. -/
private theorem entrances_subset_toLeft_of_setVertexMengerCut_lt [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] (c : V → ℕ) {S : Finset ((V × Bool) ⊕ Bool)}
    (hsource : inr false ∈ S)
    (hsmall : arrowSum (setVertexMengerCapacity Q c A B) S Sᶜ <
      setVertexMengerLargeCapacity c) :
    SplitAuxTerminalHom.entrances A ⊆ S.toLeft := by
  intro x hx
  by_contra hxS
  have hxS' : inl x ∈ Sᶜ := by
    rw [mem_compl]
    intro hx'
    exact hxS (mem_toLeft.2 hx')
  have hle := apply_le_arrowSum (S := S) (T := Sᶜ)
    (setVertexMengerCapacity_nonneg (Q := Q) c A B) hsource hxS' (AuxTerminalHom.source hx)
  rw [setVertexMengerCapacity_source] at hle
  exact (not_lt_of_ge hle hsmall).elim

/-- A small source-to-sink cut contains no exit attached to the fresh sink. -/
private theorem disjoint_exits_toLeft_of_setVertexMengerCut_lt [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] (c : V → ℕ) {S : Finset ((V × Bool) ⊕ Bool)}
    (hsink : inr true ∉ S)
    (hsmall : arrowSum (setVertexMengerCapacity Q c A B) S Sᶜ <
      setVertexMengerLargeCapacity c) :
    Disjoint (SplitAuxTerminalHom.exits B) S.toLeft := by
  rw [disjoint_left]
  intro x hx hxS
  have hle := apply_le_arrowSum (S := S) (T := Sᶜ)
    (setVertexMengerCapacity_nonneg (Q := Q) c A B) (by simpa using hxS) (by simpa)
      (AuxTerminalHom.sink hx)
  rw [setVertexMengerCapacity_sink] at hle
  exact (not_lt_of_ge hle hsmall).elim

/-- A small source-to-sink cut crosses no original arrow. -/
private theorem cutArrows_eq_empty_of_setVertexMengerCut_lt [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] (c : V → ℕ) {S : Finset ((V × Bool) ⊕ Bool)}
    (hsmall : arrowSum (setVertexMengerCapacity Q c A B) S Sᶜ <
      setVertexMengerLargeCapacity c) :
    SplitHom.cutArrows Q S.toLeft = ∅ := by
  ext a
  constructor
  · intro ha
    rw [SplitHom.mem_cutArrows] at ha
    have hle := apply_le_arrowSum (S := S) (T := Sᶜ)
      (setVertexMengerCapacity_nonneg (Q := Q) c A B) (by simpa using ha.1)
        (by simpa using ha.2) (AuxTerminalHom.original (SplitHom.original a.2.2))
    rw [setVertexMengerCapacity_original] at hle
    exact (not_lt_of_ge hle hsmall).elim
  · simp

/-- **Small cuts give vertex separators.** A source-to-sink cut below the large capacity crosses
only split arrows. The vertices of those arrows separate `A` from `B`, and their total capacity is
exactly the capacity of the cut. -/
theorem setVertexMengerCut_spec [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
    (c : V → ℕ) {S : Finset ((V × Bool) ⊕ Bool)} (hsource : inr false ∈ S)
    (hsink : inr true ∉ S)
    (hsmall : arrowSum (setVertexMengerCapacity Q c A B) S Sᶜ <
      setVertexMengerLargeCapacity c) :
    (∀ a ∈ A, ∀ b ∈ B,
      ¬ReachableAvoiding Q (SplitHom.cutVertices S.toLeft : Set V) a b) ∧
      arrowSum (setVertexMengerCapacity Q c A B) S Sᶜ =
        ∑ v ∈ SplitHom.cutVertices S.toLeft, (c v : ℤ) := by
  have hentrances := entrances_subset_toLeft_of_setVertexMengerCut_lt c hsource hsmall
  have hexits := disjoint_exits_toLeft_of_setVertexMengerCut_lt c hsink hsmall
  have harrows := cutArrows_eq_empty_of_setVertexMengerCut_lt c hsmall
  constructor
  · intro a ha b hb hab
    have haEntrance : (a, false) ∈ S.toLeft :=
      hentrances (by simpa using ha)
    have hbExit : (b, true) ∉ S.toLeft := by
      exact fun h ↦ (disjoint_left.1 hexits (by simpa using hb)) h
    have haX : a ∉ SplitHom.cutVertices S.toLeft := hab.source_notMem
    have hbX : b ∉ SplitHom.cutVertices S.toLeft := hab.target_notMem
    have haExit : (a, true) ∈ S.toLeft := by
      by_contra h
      exact haX ((SplitHom.mem_cutVertices S.toLeft).2 ⟨haEntrance, h⟩)
    have hbEntrance : (b, false) ∉ S.toLeft := by
      intro h
      exact hbX ((SplitHom.mem_cutVertices S.toLeft).2 ⟨h, hbExit⟩)
    by_cases hab' : a = b
    · subst b
      exact hbExit haExit
    · have hsep := SplitHom.isMixedSeparator_cutVertices_cutArrows (Q := Q) hab'
          haExit hbEntrance
      rw [harrows] at hsep
      exact (isMixedSeparator_empty_iff.1 hsep).2.2 hab
  · rw [setVertexMengerCapacity, SplitAuxTerminalHom.arrowSum_capacity
      (fun _ _ _ ↦ setVertexMengerLargeCapacity c) (fun v ↦ (c v : ℤ))
      (fun _ ↦ setVertexMengerLargeCapacity c) (fun _ ↦ setVertexMengerLargeCapacity c)
      hsource hsink]
    rw [sdiff_eq_empty_iff_subset.2 hentrances,
      Finset.disjoint_iff_inter_eq_empty.1 hexits, harrows]
    simp

/-- The vertex-capacitated set-to-set Menger network always has a source-to-sink cut below its
large capacity. -/
theorem exists_setVertexMengerCut_lt_largeCapacity [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] (c : V → ℕ) (A B : Finset V) :
    ∃ S : Finset ((V × Bool) ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (setVertexMengerCapacity Q c A B) S Sᶜ < setVertexMengerLargeCapacity c := by
  have hX : ∀ a ∈ A, ∀ b ∈ B,
      ¬ReachableAvoiding Q ((Finset.univ : Finset V) : Set V) a b := by
    intro a _ b _ h
    exact h.source_notMem (by simp)
  obtain ⟨S, hsource, hsink, hS⟩ :=
    exists_setVertexMengerCut_le (Q := Q) c (X := Finset.univ) hX
  refine ⟨S, hsource, hsink, hS.trans_lt ?_⟩
  rw [setVertexMengerLargeCapacity]
  simp

end TauCeti
