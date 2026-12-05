/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import TauCeti.Combinatorics.Network.AuxiliaryTerminals.VertexSplitting
public import TauCeti.Combinatorics.Network.MixedCapacity

/-!
# The auxiliary-network reduction for vertex-capacitated set-to-set Menger

This file packages the capacity and cut parts of the standard max-flow reduction for the
vertex-capacitated set-to-set form of Menger's theorem. Every vertex is split into an entrance and
an exit, and auxiliary source and sink vertices are attached to the selected terminal sets. The
split arrow of `v` has capacity `c v`; every original and auxiliary arrow has capacity one more
than the sum of all vertex capacities.

A cut below this large capacity therefore crosses only split arrows. Its crossing vertices form a
separator between the terminal sets, and the cut capacity is exactly the separator's weight.
Conversely, this file constructs a cut no larger than any given separator. In particular, cutting
all split arrows supplies a cut below the large capacity, so every minimum cut has the required
form. Zero-length paths arising from an overlap of the terminal sets are handled without a
disjointness assumption: the common terminal's split arrow must be cut.

## References

* L. R. Ford, D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.
-/

public section

namespace TauCeti

open Finset Sum

universe u v

variable {V : Type u} {Q : V → V → Type v}

/-- The capacity assigned to original and auxiliary arrows in the vertex-capacitated set-to-set
Menger reduction: one more than the total vertex capacity. -/
def setVertexMengerLargeCapacity [Fintype V] (c : V → ℕ) : ℤ :=
  (∑ v, c v) + 1

/-- The large capacity is positive. -/
theorem setVertexMengerLargeCapacity_pos [Fintype V] (c : V → ℕ) :
    0 < setVertexMengerLargeCapacity c := by
  have h : 0 ≤ ∑ v, (c v : ℤ) := sum_nonneg fun _ _ ↦ by omega
  rw [setVertexMengerLargeCapacity, Nat.cast_sum]
  omega

/-- The total vertex capacity is strictly smaller than the large capacity. -/
theorem sum_lt_setVertexMengerLargeCapacity [Fintype V] (c : V → ℕ) :
    (∑ v, (c v : ℤ)) < setVertexMengerLargeCapacity c := by
  simp [setVertexMengerLargeCapacity]

/-- The capacities in the vertex-capacitated set-to-set Menger network. Split arrows carry the
given vertex capacities; original arrows and arrows incident to the fresh terminals carry the
large capacity. -/
def setVertexMengerCapacity [Fintype V] (c : V → ℕ) (A B : Finset V) :
    Assignment (SplitAuxTerminalHom Q A B) ℤ :=
  SplitAuxTerminalHom.capacity
    (fun _ _ _ ↦ setVertexMengerLargeCapacity c) (fun x ↦ c x)
    (fun _ ↦ setVertexMengerLargeCapacity c) fun _ ↦ setVertexMengerLargeCapacity c

/-- Every capacity in the vertex-capacitated set-to-set Menger network is nonnegative. -/
theorem setVertexMengerCapacity_nonneg [Fintype V] (c : V → ℕ) (A B : Finset V) :
    0 ≤ setVertexMengerCapacity (Q := Q) c A B :=
  SplitAuxTerminalHom.capacity_nonneg (fun _ _ _ ↦ setVertexMengerLargeCapacity_pos c |>.le)
    (fun _ ↦ by simp) (fun _ _ ↦ setVertexMengerLargeCapacity_pos c |>.le)
    fun _ _ ↦ setVertexMengerLargeCapacity_pos c |>.le

@[simp]
theorem setVertexMengerCapacity_original [Fintype V] (c : V → ℕ) {A B : Finset V}
    {x y : V} (e : Q x y) :
    setVertexMengerCapacity c A B (AuxTerminalHom.original (SplitHom.original e)) =
      setVertexMengerLargeCapacity c := by
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.capacity_original]

@[simp]
theorem setVertexMengerCapacity_split [Fintype V] (c : V → ℕ) {A B : Finset V} (x : V) :
    setVertexMengerCapacity (Q := Q) c A B
        (AuxTerminalHom.original (SplitHom.split x)) = c x := by
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.capacity_split]

@[simp]
theorem setVertexMengerCapacity_source [Fintype V] (c : V → ℕ) {A B : Finset V}
    {x : V × Bool} (hx : x ∈ SplitAuxTerminalHom.entrances A) :
    setVertexMengerCapacity (Q := Q) c A B (AuxTerminalHom.source hx) =
      setVertexMengerLargeCapacity c := by
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.capacity_source]

@[simp]
theorem setVertexMengerCapacity_sink [Fintype V] (c : V → ℕ) {A B : Finset V}
    {x : V × Bool} (hx : x ∈ SplitAuxTerminalHom.exits B) :
    setVertexMengerCapacity (Q := Q) c A B (AuxTerminalHom.sink hx) =
      setVertexMengerLargeCapacity c := by
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.capacity_sink]

/-- The integer network used by the vertex-capacitated set-to-set Menger reduction. -/
@[expose] noncomputable def setVertexMengerNetwork [Fintype V] (c : V → ℕ)
    (A B : Finset V) : Network ℤ ((V × Bool) ⊕ Bool) :=
  Network.ofCapacity (SplitAuxTerminalHom Q A B) (setVertexMengerCapacity c A B)
    fun {_ _} e ↦ setVertexMengerCapacity_nonneg c A B _ _ e

@[simp]
theorem setVertexMengerNetwork_Hom [Fintype V] (c : V → ℕ) (A B : Finset V) :
    (setVertexMengerNetwork (Q := Q) c A B).Hom = SplitAuxTerminalHom Q A B :=
  rfl

@[simp]
theorem setVertexMengerNetwork_lower [Fintype V] (c : V → ℕ) (A B : Finset V)
    {x y : (V × Bool) ⊕ Bool} (e : (setVertexMengerNetwork (Q := Q) c A B).Hom x y) :
    (setVertexMengerNetwork (Q := Q) c A B).lower e = 0 :=
  rfl

@[simp]
theorem setVertexMengerNetwork_upper [Fintype V] (c : V → ℕ) (A B : Finset V)
    {x y : (V × Bool) ⊕ Bool} (e : (setVertexMengerNetwork (Q := Q) c A B).Hom x y) :
    (setVertexMengerNetwork (Q := Q) c A B).upper e = setVertexMengerCapacity c A B e :=
  rfl

/-- The original vertices whose split arrows cross a cut of the combined network. -/
def setVertexMengerCutVertices [Fintype V] [DecidableEq V]
    (S : Finset ((V × Bool) ⊕ Bool)) : Finset V :=
  SplitHom.cutVertices S.toLeft

@[simp]
theorem mem_setVertexMengerCutVertices [Fintype V] [DecidableEq V]
    {S : Finset ((V × Bool) ⊕ Bool)} {x : V} :
    x ∈ setVertexMengerCutVertices S ↔ inl (x, false) ∈ S ∧ inl (x, true) ∉ S := by
  simp [setVertexMengerCutVertices, SplitHom.mem_cutVertices]

/-- A cut below the large capacity contains all selected entrances, excludes all selected exits,
and crosses no original arrow. -/
theorem structure_of_arrowSum_setVertexMengerCapacity_lt
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {c : V → ℕ} {A B : Finset V}
    {S : Finset ((V × Bool) ⊕ Bool)} (hsource : inr false ∈ S) (hsink : inr true ∉ S)
    (hsmall : arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ <
      setVertexMengerLargeCapacity c) :
    SplitAuxTerminalHom.entrances A ⊆ S.toLeft ∧
      Disjoint (SplitAuxTerminalHom.exits B) S.toLeft ∧
      SplitHom.cutArrows Q S.toLeft = ∅ := by
  have hnonneg := setVertexMengerCapacity_nonneg (Q := Q) c A B
  refine ⟨fun x hx ↦ ?_, disjoint_left.2 fun x hxB hxS ↦ ?_, ?_⟩
  · by_contra hxS
    have hle := apply_le_arrowSum hnonneg hsource
      (mem_compl.2 (by simpa using hxS)) (AuxTerminalHom.source hx)
    rw [setVertexMengerCapacity_source] at hle
    exact (not_lt_of_ge hle) hsmall
  · have hle := apply_le_arrowSum hnonneg (by simpa using hxS)
      (mem_compl.2 hsink) (AuxTerminalHom.sink hxB)
    rw [setVertexMengerCapacity_sink] at hle
    exact (not_lt_of_ge hle) hsmall
  · apply eq_empty_iff_forall_notMem.2
    rintro ⟨x, y, e⟩ he
    have hle := apply_le_arrowSum hnonneg
      (by simpa using (SplitHom.mem_cutArrows Q S.toLeft).1 he |>.1)
      (mem_compl.2 (by simpa using (SplitHom.mem_cutArrows Q S.toLeft).1 he |>.2))
      (AuxTerminalHom.original (SplitHom.original e))
    rw [setVertexMengerCapacity_original] at hle
    exact (not_lt_of_ge hle) hsmall

/-- The capacity of a small cut is exactly the weight of its crossing vertex set. -/
theorem arrowSum_setVertexMengerCapacity_eq_sum_cutVertices
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {c : V → ℕ} {A B : Finset V}
    {S : Finset ((V × Bool) ⊕ Bool)} (hsource : inr false ∈ S) (hsink : inr true ∉ S)
    (hsmall : arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ <
      setVertexMengerLargeCapacity c) :
    arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ =
      ∑ x ∈ setVertexMengerCutVertices S, (c x : ℤ) := by
  obtain ⟨hA, hB, hQ⟩ :=
    structure_of_arrowSum_setVertexMengerCapacity_lt hsource hsink hsmall
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.arrowSum_capacity _ _ _ _ hsource hsink,
    sdiff_eq_empty_iff_subset.mpr hA, disjoint_iff_inter_eq_empty.mp hB, hQ]
  simp [setVertexMengerCutVertices]

/-- The crossing vertices of a small cut separate every selected source from every selected
sink. This includes common terminals: their split arrow necessarily crosses the cut. -/
theorem not_reachableAvoiding_setVertexMengerCutVertices
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {c : V → ℕ} {A B : Finset V}
    {S : Finset ((V × Bool) ⊕ Bool)} (hsource : inr false ∈ S) (hsink : inr true ∉ S)
    (hsmall : arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ <
      setVertexMengerLargeCapacity c) (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ B) :
    ¬ReachableAvoiding Q (setVertexMengerCutVertices S : Set V) a b := by
  obtain ⟨hA, hB, hQ⟩ :=
    structure_of_arrowSum_setVertexMengerCapacity_lt hsource hsink hsmall
  intro hab
  have haEntrance : (a, false) ∈ S.toLeft := hA (by simpa using ha)
  have hbExit : (b, true) ∉ S.toLeft := fun h ↦
    (disjoint_left.1 hB (by simpa using hb)) h
  have haExit : (a, true) ∈ S.toLeft := by
    by_contra h
    exact hab.source_notMem ((SplitHom.mem_cutVertices S.toLeft).2 ⟨haEntrance, h⟩)
  have hbEntrance : (b, false) ∉ S.toLeft := by
    intro h
    exact hab.target_notMem ((SplitHom.mem_cutVertices S.toLeft).2 ⟨h, hbExit⟩)
  have habne : a ≠ b := by
    rintro rfl
    exact hbExit haExit
  have hsep := SplitHom.isMixedSeparator_cutVertices_cutArrows
    (Q := Q) habne haExit hbEntrance
  rw [hQ, isMixedSeparator_empty_iff] at hsep
  exact hsep.2.2 hab

private theorem cutArrows_eq_empty_of_reachable_side
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A X R : Finset V}
    {T : Finset (V × Bool)}
    (hR : ∀ v, v ∈ R ↔ ∃ a ∈ A, ReachableAvoiding Q (X : Set V) a v)
    (hT : ∀ x, x ∈ T ↔
      x.2 = false ∧ (x.1 ∈ X ∨ x.1 ∈ R) ∨ x.2 = true ∧ x.1 ∈ R) :
    SplitHom.cutArrows Q T = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  rintro ⟨v, w, e⟩ he
  obtain ⟨hv, hw⟩ := (SplitHom.mem_cutArrows Q T).1 he
  have hvR : v ∈ R := by simpa using (hT (v, true)).1 hv
  have hw' : ¬(w ∈ X ∨ w ∈ R) := by simpa using mt (hT (w, false)).2 hw
  obtain ⟨a, ha, hav⟩ := (hR v).1 hvR
  have hwR : w ∈ R := (hR w).2
    ⟨a, ha, hav.tail e (by simpa using (not_or.mp hw').1)⟩
  exact (not_or.mp hw').2 hwR

/-- Every vertex separator between the terminal sets gives an auxiliary source-to-sink cut whose
capacity is at most the separator's weight. The source side consists of vertices reachable from
`A` while avoiding the separator; for a separator vertex only its entrance is included. -/
theorem exists_arrowSum_setVertexMengerCapacity_le_sum_of_separator
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {c : V → ℕ} {A B : Finset V}
    (X : Finset V)
    (hX : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableAvoiding Q (X : Set V) a b) :
    ∃ S : Finset ((V × Bool) ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ ≤
        ∑ x ∈ X, (c x : ℤ) := by
  classical
  let R : Finset V := {v | ∃ a ∈ A, ReachableAvoiding Q (X : Set V) a v}
  let T : Finset (V × Bool) :=
    {x | x.2 = false ∧ (x.1 ∈ X ∨ x.1 ∈ R) ∨ x.2 = true ∧ x.1 ∈ R}
  let S : Finset ((V × Bool) ⊕ Bool) := T.map Function.Embedding.inl ∪ {inr false}
  have hleft : S.toLeft = T := by ext x; simp [S]
  have hA : SplitAuxTerminalHom.entrances A ⊆ T := by
    intro x hx
    have hxA := (SplitAuxTerminalHom.mem_entrances.mp hx).1
    have hxfalse := (SplitAuxTerminalHom.mem_entrances.mp hx).2
    simp only [T, mem_filter, mem_univ, true_and]
    left
    refine ⟨hxfalse, ?_⟩
    by_cases hxX : x.1 ∈ X
    · exact Or.inl hxX
    · exact Or.inr (by
        simp only [R, mem_filter, mem_univ, true_and]
        exact ⟨x.1, hxA, ReachableAvoiding.refl (by simpa using hxX)⟩)
  have hB : Disjoint (SplitAuxTerminalHom.exits B) T := by
    rw [disjoint_left]
    intro x hxB hxT
    have hxtrue := (SplitAuxTerminalHom.mem_exits.mp hxB).2
    have hxB' := (SplitAuxTerminalHom.mem_exits.mp hxB).1
    simp only [T, mem_filter, mem_univ, true_and, hxtrue, Bool.true_eq_false, false_and,
      false_or] at hxT
    have hxT' : ∃ a ∈ A, ReachableAvoiding Q (X : Set V) a x.1 := by
      simpa [R] using hxT
    obtain ⟨a, ha, hax⟩ := hxT'
    exact hX a ha x.1 hxB' hax
  have hcutVertices : SplitHom.cutVertices T ⊆ X := by
    intro x hx
    obtain ⟨hxEntrance, hxExit⟩ := (SplitHom.mem_cutVertices T).1 hx
    simp only [T, mem_filter, mem_univ, true_and, Bool.false_eq_true, false_and, or_false]
      at hxEntrance
    have hxExit' : x ∉ R := by simpa [T] using hxExit
    exact hxEntrance.resolve_right hxExit'
  have hcutArrows : SplitHom.cutArrows Q T = ∅ :=
    cutArrows_eq_empty_of_reachable_side (Q := Q) (A := A) (X := X) (R := R) (T := T)
      (fun v ↦ by simp [R]) fun x ↦ by simp [T]
  refine ⟨S, by simp [S], by simp [S], ?_⟩
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.arrowSum_capacity _ _ _ _ (by simp [S])
    (by simp [S]), hleft, sdiff_eq_empty_iff_subset.mpr hA,
    disjoint_iff_inter_eq_empty.mp hB, hcutArrows]
  simp only [sum_empty, add_zero, zero_add]
  exact sum_le_sum_of_subset_of_nonneg hcutVertices fun x _ _ ↦ by omega

/-- Cutting every split arrow gives a source-to-sink cut whose capacity is the total vertex
capacity, hence is below the large capacity. -/
theorem exists_arrowSum_setVertexMengerCapacity_lt_large
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] (c : V → ℕ) (A B : Finset V) :
    ∃ S : Finset ((V × Bool) ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ <
        setVertexMengerLargeCapacity c := by
  let R : Finset (V × Bool) := univ.filter fun x ↦ x.2 = false
  let S : Finset ((V × Bool) ⊕ Bool) := R.map Function.Embedding.inl ∪ {inr false}
  have hleft : S.toLeft = R := by
    ext x
    simp [S]
  refine ⟨S, by simp [S], by simp [S], ?_⟩
  rw [setVertexMengerCapacity, SplitAuxTerminalHom.arrowSum_capacity _ _ _ _ (by simp [S])
    (by simp [S]), hleft]
  have hentrances : SplitAuxTerminalHom.entrances A \ R = ∅ := by
    apply sdiff_eq_empty_iff_subset.2
    intro x hx
    simp [R, (SplitAuxTerminalHom.mem_entrances.mp hx).2]
  have hexits : SplitAuxTerminalHom.exits B ∩ R = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    rw [disjoint_left]
    intro x hxB hxR
    have hxtrue := (SplitAuxTerminalHom.mem_exits.mp hxB).2
    have hxfalse : x.2 = false := by simpa [R] using hxR
    exact Bool.false_ne_true (hxfalse.symm.trans hxtrue)
  have hvertices : SplitHom.cutVertices R = univ := by
    ext x
    simp [R, SplitHom.mem_cutVertices]
  have harrows : SplitHom.cutArrows Q R = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro ⟨x, y, e⟩ he
    have := (SplitHom.mem_cutArrows Q R).1 he
    simpa [R] using this.1
  rw [hentrances, hexits, hvertices, harrows]
  simpa using sum_lt_setVertexMengerLargeCapacity c

end TauCeti
