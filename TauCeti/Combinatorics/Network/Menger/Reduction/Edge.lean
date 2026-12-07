/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import TauCeti.Combinatorics.Network.Menger.Edge

/-!
# The auxiliary-network reduction for edge Menger

This file packages the standard reduction of edge-disjoint paths between two disjoint vertex sets
to a single-source, single-sink network.  A fresh source is joined to every source
terminal and every sink terminal is joined to a fresh sink.  Original arrows have capacity one,
while each new arrow has capacity one more than the total number of original arrows.

Unit-capacity set flows correspond to flows of this auxiliary network without changing their
value.  A finite arrow-disjoint path family gives such a flow whose value is its cardinality, and
every integral auxiliary flow decomposes into that many arrow-disjoint paths between the terminal
sets.

Consequently, every auxiliary cut smaller than the large capacity contains all source terminals
and excludes all sink terminals.  Its original crossing arrows form a separator of exactly the
same cardinality.  Conversely, every finite arrow separator gives an admissible original cut, and
hence an auxiliary cut, with capacity at most the size of the separator.  Together with the flow
correspondence, these maps are the certificates used by the max-flow reduction of the set-to-set
edge form of Menger's theorem.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Springer, 2000,
  Section 3.2.4.
-/

public section

namespace TauCeti

open Finset Sum

universe u v

variable {V : Type u} {Q : V → V → Type v}

/-- The capacity of every auxiliary terminal arrow in the edge-Menger reduction: one more than
the total number of original arrows. -/
def edgeMengerTerminalCapacity [Fintype V] [∀ x y, Fintype (Q x y)] : ℤ :=
  Fintype.card (Σ x y, Q x y) + 1

/-- The terminal capacity is one more than the total number of original arrows. -/
theorem edgeMengerTerminalCapacity_def [Fintype V] [∀ x y, Fintype (Q x y)] :
    edgeMengerTerminalCapacity (Q := Q) = Fintype.card (Σ x y, Q x y) + 1 :=
  (rfl)

/-- The capacities in the edge-Menger auxiliary network: one on every original arrow and
`edgeMengerTerminalCapacity` on every arrow incident to a fresh terminal. -/
def edgeMengerCapacity [Fintype V] [∀ x y, Fintype (Q x y)] (A B : Finset V) :
    Assignment (AuxTerminalHom Q A B) ℤ :=
  auxTerminalCapacity (1 : Assignment Q ℤ) (fun _ ↦ edgeMengerTerminalCapacity (Q := Q))
    fun _ ↦ edgeMengerTerminalCapacity (Q := Q)

/-- The edge-Menger capacity is the auxiliary-terminal extension of unit original capacities. -/
theorem edgeMengerCapacity_def [Fintype V] [∀ x y, Fintype (Q x y)] (A B : Finset V) :
    edgeMengerCapacity (Q := Q) A B =
      auxTerminalCapacity (1 : Assignment Q ℤ) (fun _ ↦ edgeMengerTerminalCapacity (Q := Q))
        fun _ ↦ edgeMengerTerminalCapacity (Q := Q) :=
  (rfl)

/-- Restricting the edge-Menger capacity to original arrows gives unit capacity. -/
@[simp]
theorem auxTerminalRestrict_edgeMengerCapacity [Fintype V] [∀ x y, Fintype (Q x y)]
    (A B : Finset V) : auxTerminalRestrict (edgeMengerCapacity (Q := Q) A B) = 1 := by
  rw [edgeMengerCapacity_def, auxTerminalRestrict_auxTerminalCapacity]

/-- The large terminal capacity is positive. -/
theorem edgeMengerTerminalCapacity_pos [Fintype V] [∀ x y, Fintype (Q x y)] :
    0 < edgeMengerTerminalCapacity (Q := Q) := by
  rw [edgeMengerTerminalCapacity_def]
  omega

/-- Every capacity in the edge-Menger auxiliary network is nonnegative. -/
theorem edgeMengerCapacity_nonneg [Fintype V] [∀ x y, Fintype (Q x y)]
    (A B : Finset V) : 0 ≤ edgeMengerCapacity (Q := Q) A B :=
  auxTerminalCapacity_nonneg (fun _ _ _ ↦ by simp)
    (fun _ _ ↦ edgeMengerTerminalCapacity_pos.le)
    fun _ _ ↦ edgeMengerTerminalCapacity_pos.le

@[simp]
theorem edgeMengerCapacity_original [Fintype V] [∀ x y, Fintype (Q x y)]
    {A B : Finset V} {x y : V} (e : Q x y) :
    edgeMengerCapacity A B (AuxTerminalHom.original e) = 1 := by
  rw [edgeMengerCapacity_def, auxTerminalCapacity_original]
  simp

@[simp]
theorem edgeMengerCapacity_source [Fintype V] [∀ x y, Fintype (Q x y)]
    {A B : Finset V} {a : V} (ha : a ∈ A) :
    edgeMengerCapacity (Q := Q) A B (AuxTerminalHom.source ha) =
      edgeMengerTerminalCapacity (Q := Q) := by
  rw [edgeMengerCapacity_def, auxTerminalCapacity_source]

@[simp]
theorem edgeMengerCapacity_sink [Fintype V] [∀ x y, Fintype (Q x y)]
    {A B : Finset V} {b : V} (hb : b ∈ B) :
    edgeMengerCapacity (Q := Q) A B (AuxTerminalHom.sink hb) =
      edgeMengerTerminalCapacity (Q := Q) := by
  rw [edgeMengerCapacity_def, auxTerminalCapacity_sink]

/-- The integer network used by the auxiliary-terminal reduction of edge Menger. -/
@[expose] noncomputable def edgeMengerNetwork [Fintype V] [∀ x y, Fintype (Q x y)]
    (A B : Finset V) : Network ℤ (V ⊕ Bool) :=
  Network.ofCapacity (AuxTerminalHom Q A B) (edgeMengerCapacity A B)
    fun {_ _} e ↦ edgeMengerCapacity_nonneg A B _ _ e

@[simp]
theorem edgeMengerNetwork_Hom [Fintype V] [∀ x y, Fintype (Q x y)]
    (A B : Finset V) : (edgeMengerNetwork (Q := Q) A B).Hom = AuxTerminalHom Q A B :=
  rfl

@[simp]
theorem edgeMengerNetwork_lower [Fintype V] [∀ x y, Fintype (Q x y)]
    (A B : Finset V) {x y : V ⊕ Bool} (e : (edgeMengerNetwork (Q := Q) A B).Hom x y) :
    (edgeMengerNetwork (Q := Q) A B).lower e = 0 :=
  rfl

@[simp]
theorem edgeMengerNetwork_upper [Fintype V] [∀ x y, Fintype (Q x y)]
    (A B : Finset V) {x y : V ⊕ Bool} (e : (edgeMengerNetwork (Q := Q) A B).Hom x y) :
    (edgeMengerNetwork (Q := Q) A B).upper e = edgeMengerCapacity A B e :=
  rfl

/-- The number of unit-capacity arrows from any vertex set to any other is smaller than the
large terminal capacity. -/
theorem arrowSum_one_lt_edgeMengerTerminalCapacity
    [Fintype V] [∀ x y, Fintype (Q x y)] (S T : Finset V) :
    arrowSum (1 : Assignment Q ℤ) S T < edgeMengerTerminalCapacity (Q := Q) := by
  classical
  calc
    arrowSum (1 : Assignment Q ℤ) S T ≤ arrowSum 1 univ T :=
      arrowSum_mono_left (fun _ _ _ ↦ by simp) (subset_univ _) _
    _ ≤ arrowSum 1 univ univ :=
      arrowSum_mono_right (fun _ _ _ ↦ by simp) _ (subset_univ _)
    _ < edgeMengerTerminalCapacity (Q := Q) := by
      rw [arrowSum_one, edgeMengerTerminalCapacity_def]
      simp

/-- The total unit capacity of the arrows leaving one vertex is smaller than the large terminal
capacity. -/
theorem sum_out_one_lt_edgeMengerTerminalCapacity
    [Fintype V] [∀ x y, Fintype (Q x y)] (a : V) :
    ∑ w, ∑ _e : Q a w, (1 : ℤ) < edgeMengerTerminalCapacity (Q := Q) := by
  classical
  calc
    ∑ w, ∑ _e : Q a w, (1 : ℤ) = arrowSum (1 : Assignment Q ℤ) {a} univ := by
      rw [arrowSum_def, sum_singleton]
      simp
    _ < edgeMengerTerminalCapacity (Q := Q) :=
      arrowSum_one_lt_edgeMengerTerminalCapacity {a} univ

/-- The total unit capacity of the arrows entering one vertex is smaller than the large terminal
capacity. -/
theorem sum_in_one_lt_edgeMengerTerminalCapacity
    [Fintype V] [∀ x y, Fintype (Q x y)] (b : V) :
    ∑ v, ∑ _e : Q v b, (1 : ℤ) < edgeMengerTerminalCapacity (Q := Q) := by
  classical
  calc
    ∑ v, ∑ _e : Q v b, (1 : ℤ) = arrowSum (1 : Assignment Q ℤ) univ {b} := by
      rw [arrowSum_def]
      simp
    _ < edgeMengerTerminalCapacity (Q := Q) :=
      arrowSum_one_lt_edgeMengerTerminalCapacity univ {b}

/-- The canonical auxiliary capacities for a unit-capacity set flow fit below the uniform large
terminal capacities of the edge-Menger network. -/
theorem setFlowCapacity_one_le_edgeMengerCapacity
    [Fintype V] [∀ x y, Fintype (Q x y)] (A B : Finset V) :
    setFlowCapacity (1 : Assignment Q ℤ) A B ≤ edgeMengerCapacity A B := by
  classical
  refine AuxTerminalHom.forall_iff.2
    ⟨fun _ _ e ↦ by simp, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [setFlowCapacity_source, edgeMengerCapacity_source]
    exact (sum_out_one_lt_edgeMengerTerminalCapacity a).le
  · rw [setFlowCapacity_sink, edgeMengerCapacity_sink]
    exact (sum_in_one_lt_edgeMengerTerminalCapacity b).le

/-- Send a unit-capacity flow between two vertex sets to the edge-Menger auxiliary network. -/
def SetFlow.toEdgeMengerFlow
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (f : SetFlow (1 : Assignment Q ℤ) A B) :
    Flow (edgeMengerCapacity (Q := Q) A B) (inr false) (inr true) :=
  f.toAuxFlow.mono (setFlowCapacity_one_le_edgeMengerCapacity A B)

@[simp]
theorem SetFlow.toEdgeMengerFlow_toFun
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (f : SetFlow (1 : Assignment Q ℤ) A B) :
    f.toEdgeMengerFlow.toFun =
      auxTerminalCapacity f.toFun (fun a ↦ -excessAt f.toFun a) fun b ↦ excessAt f.toFun b :=
  by rw [SetFlow.toEdgeMengerFlow, Flow.mono_toFun, SetFlow.toAuxFlow_toFun]

/-- Sending a unit-capacity set flow to the edge-Menger auxiliary network preserves its value. -/
@[simp]
theorem SetFlow.val_toEdgeMengerFlow
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (f : SetFlow (1 : Assignment Q ℤ) A B) : f.toEdgeMengerFlow.val = f.val := by
  rw [SetFlow.toEdgeMengerFlow, Flow.val_mono, SetFlow.val_toAuxFlow]

/-- Unit-capacity flows between disjoint vertex sets correspond to flows of the edge-Menger
auxiliary network. -/
noncomputable def edgeMengerFlowEquiv
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (hAB : Disjoint A B) :
    SetFlow (1 : Assignment Q ℤ) A B ≃
      Flow (edgeMengerCapacity (Q := Q) A B) (inr false) (inr true) :=
  SetFlow.auxFlowEquiv hAB (setFlowCapacity_one_le_edgeMengerCapacity A B)
    fun _ _ e ↦ (edgeMengerCapacity_original e).le

@[simp]
theorem edgeMengerFlowEquiv_apply
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (hAB : Disjoint A B) (f : SetFlow (1 : Assignment Q ℤ) A B) :
    edgeMengerFlowEquiv hAB f = f.toEdgeMengerFlow := by
  rw [edgeMengerFlowEquiv, SetFlow.auxFlowEquiv_apply, SetFlow.toEdgeMengerFlow]

@[simp]
theorem edgeMengerFlowEquiv_symm_apply
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (hAB : Disjoint A B)
    (g : Flow (edgeMengerCapacity (Q := Q) A B) (inr false) (inr true)) :
    (edgeMengerFlowEquiv hAB).symm g =
      g.toSetFlow (fun _ _ e ↦ (edgeMengerCapacity_original e).le) hAB := by
  rw [edgeMengerFlowEquiv, SetFlow.auxFlowEquiv_symm_apply]

/-- The unit set flow carried by a finite family of pairwise arrow-disjoint, arrow-nodup walks
between disjoint terminal sets. -/
noncomputable def edgeMengerSetFlowOfPaths
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V} {k : ℕ}
    {a b : Fin k → V} (P : ∀ i, ArrowWalk Q (a i) (b i)) (hAB : Disjoint A B)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hnodup : ∀ i, (P i).arrows.Nodup)
    (hdisj : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    SetFlow (1 : Assignment Q ℤ) A B where
  toFun := ∑ i, walkAssignment (P i) 1
  mem_Icc := ⟨
    fun x y e ↦ by
      simp only [Pi.zero_apply, Fintype.sum_apply]
      exact sum_nonneg fun i _ ↦
        (walkAssignment_nonneg (P i) (q := (1 : ℤ)) zero_le_one) x y e,
    sum_walkAssignment_le_of_pairwise_disjoint P hnodup hdisj zero_le_one⟩
  conserve v hA hB := by
    rw [excessAt_sum_walkAssignment]
    apply sum_eq_zero
    intro i
    have hva : v ≠ a i := fun h ↦ hA (h ▸ ha i)
    have hvb : v ≠ b i := fun h ↦ hB (h ▸ hb i)
    simp [hva, hvb]
  excessAt_nonpos v hv := by
    rw [excessAt_sum_walkAssignment]
    apply sum_nonpos
    intro i _
    have hvb : v ≠ b i := fun h ↦
      disjoint_left.1 hAB hv (h ▸ hb i)
    simp only [hvb, ite_false, zero_sub, neg_nonpos]
    split_ifs <;> omega
  excessAt_nonneg v hv := by
    rw [excessAt_sum_walkAssignment]
    apply sum_nonneg
    intro i _
    have hva : v ≠ a i := fun h ↦
      disjoint_left.1 hAB (h ▸ ha i) hv
    simp only [hva, ite_false, sub_zero]
    split_ifs <;> omega

/-- The assignment underlying the set flow from an arrow-disjoint, arrow-nodup walk family. -/
@[simp]
theorem edgeMengerSetFlowOfPaths_toFun
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V} {k : ℕ}
    {a b : Fin k → V} (P : ∀ i, ArrowWalk Q (a i) (b i)) (hAB : Disjoint A B)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hnodup : ∀ i, (P i).arrows.Nodup)
    (hdisj : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    (edgeMengerSetFlowOfPaths P hAB ha hb hnodup hdisj).toFun =
      ∑ i, walkAssignment (P i) (1 : ℤ) :=
  (rfl)

/-- The set flow carried by an arrow-disjoint, arrow-nodup walk family has value equal to the
number of walks. -/
@[simp]
theorem val_edgeMengerSetFlowOfPaths
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V} {k : ℕ}
    {a b : Fin k → V} (P : ∀ i, ArrowWalk Q (a i) (b i)) (hAB : Disjoint A B)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hnodup : ∀ i, (P i).arrows.Nodup)
    (hdisj : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    (edgeMengerSetFlowOfPaths P hAB ha hb hnodup hdisj).val = k := by
  rw [SetFlow.val_def, edgeMengerSetFlowOfPaths_toFun]
  calc
    ∑ v ∈ B, excessAt (∑ i, walkAssignment (P i) (1 : ℤ)) v =
        ∑ i, ∑ v ∈ B, ((if v = b i then 1 else 0) - if v = a i then 1 else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [excessAt_sum_walkAssignment]
    _ = ∑ _i : Fin k, (1 : ℤ) := by
      apply sum_congr rfl
      intro i _
      simp [hb i, disjoint_left.1 hAB (ha i)]
    _ = k := by simp

/-- A finite family of pairwise arrow-disjoint, arrow-nodup walks gives an edge-Menger auxiliary
flow whose value is the number of walks. -/
noncomputable def edgeMengerFlowOfPaths
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V} {k : ℕ}
    {a b : Fin k → V} (P : ∀ i, ArrowWalk Q (a i) (b i)) (hAB : Disjoint A B)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hnodup : ∀ i, (P i).arrows.Nodup)
    (hdisj : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    Flow (edgeMengerCapacity (Q := Q) A B) (inr false) (inr true) :=
  (edgeMengerSetFlowOfPaths P hAB ha hb hnodup hdisj).toEdgeMengerFlow

@[simp]
theorem val_edgeMengerFlowOfPaths
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V} {k : ℕ}
    {a b : Fin k → V} (P : ∀ i, ArrowWalk Q (a i) (b i)) (hAB : Disjoint A B)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hnodup : ∀ i, (P i).arrows.Nodup)
    (hdisj : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    (edgeMengerFlowOfPaths P hAB ha hb hnodup hdisj).val = k := by
  rw [edgeMengerFlowOfPaths, SetFlow.val_toEdgeMengerFlow,
    val_edgeMengerSetFlowOfPaths]

/-- Every integral flow of the edge-Menger auxiliary network yields equally many pairwise
arrow-disjoint original paths between the terminal sets.  The paths are trimmed so that their
internal vertices avoid both terminal sets. -/
theorem Flow.exists_paths_card_eq_val_edgeMenger
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (g : Flow (edgeMengerCapacity (Q := Q) A B) (inr false) (inr true))
    (hAB : Disjoint A B) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, ArrowWalk Q (a i) (b i)), (k : ℤ) = g.val ∧
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  let f := (edgeMengerFlowEquiv hAB).symm g
  obtain ⟨k, a, b, P, hk, ha, hb, hP, hint, -, hdisj⟩ :=
    f.exists_paths_card_eq_val fun _ _ e ↦ f.le_cap e
  have hval : f.val = g.val := by
    simpa only [f, edgeMengerFlowEquiv_symm_apply] using
      g.val_toSetFlow hAB (fun _ _ e ↦ (edgeMengerCapacity_original e).le)
  exact ⟨k, a, b, P, hk.trans hval, ha, hb, hP, hint, hdisj⟩

/-- The original arrows crossing an auxiliary source side. -/
def edgeMengerCutArrows [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
    (S : Finset (V ⊕ Bool)) : Finset (Σ x y, Q x y) :=
  {e | e.1 ∈ S.toLeft ∧ e.2.1 ∉ S.toLeft}

@[simp]
theorem mem_edgeMengerCutArrows [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
    {S : Finset (V ⊕ Bool)} {e : Σ x y, Q x y} :
    e ∈ edgeMengerCutArrows S ↔ e.1 ∈ S.toLeft ∧ e.2.1 ∉ S.toLeft := by
  simp [edgeMengerCutArrows]

/-- A source-to-sink cut smaller than the large terminal capacity contains every source terminal
and excludes every sink terminal. -/
theorem isAdmissible_toLeft_of_arrowSum_edgeMengerCapacity_lt
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    {S : Finset (V ⊕ Bool)} (hsource : inr false ∈ S) (hsink : inr true ∉ S)
    (hsmall : arrowSum (edgeMengerCapacity (Q := Q) A B) S Sᶜ <
      edgeMengerTerminalCapacity (Q := Q)) : TerminalCut.IsAdmissible A B S.toLeft := by
  refine TerminalCut.isAdmissible_iff.2 ⟨fun a ha ↦ ?_, disjoint_left.2 fun b hbS hbB ↦ ?_⟩
  · by_contra haS
    have hle := apply_le_arrowSum (edgeMengerCapacity_nonneg (Q := Q) A B) hsource
      (mem_compl.2 (by simpa using haS)) (AuxTerminalHom.source ha)
    rw [edgeMengerCapacity_source] at hle
    exact (not_lt_of_ge hle) hsmall
  · have hle := apply_le_arrowSum (edgeMengerCapacity_nonneg (Q := Q) A B)
      (by simpa using hbS)
      (mem_compl.2 hsink) (AuxTerminalHom.sink hbB)
    rw [edgeMengerCapacity_sink] at hle
    exact (not_lt_of_ge hle) hsmall

/-- A small auxiliary cut has capacity equal to the number of original arrows crossing it. -/
theorem arrowSum_edgeMengerCapacity_eq_card_edgeMengerCutArrows
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    {S : Finset (V ⊕ Bool)} (hsource : inr false ∈ S) (hsink : inr true ∉ S)
    (hsmall : arrowSum (edgeMengerCapacity (Q := Q) A B) S Sᶜ <
      edgeMengerTerminalCapacity (Q := Q)) :
    arrowSum (edgeMengerCapacity (Q := Q) A B) S Sᶜ =
      #(edgeMengerCutArrows (Q := Q) S) := by
  have hS := isAdmissible_toLeft_of_arrowSum_edgeMengerCapacity_lt hsource hsink hsmall
  rw [edgeMengerCapacity_def, arrowSum_auxTerminalCapacity _ _ _ hsource hsink,
    sdiff_eq_empty_iff_subset.mpr hS.subset,
    disjoint_iff_inter_eq_empty.mp hS.disjoint.symm]
  simp only [sum_empty, add_zero, zero_add, arrowSum_one, edgeMengerCutArrows,
    mem_compl]

/-- The original crossing arrows of a small auxiliary cut separate its sink terminals from its
source terminals. -/
theorem not_reachableWithout_edgeMengerCutArrows
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    {S : Finset (V ⊕ Bool)} (hsource : inr false ∈ S) (hsink : inr true ∉ S)
    (hsmall : arrowSum (edgeMengerCapacity (Q := Q) A B) S Sᶜ <
      edgeMengerTerminalCapacity (Q := Q)) (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ B) :
    ¬ReachableWithout (edgeMengerCutArrows (Q := Q) S : Set (Σ x y, Q x y)) a b := by
  have hS := isAdmissible_toLeft_of_arrowSum_edgeMengerCapacity_lt hsource hsink hsmall
  exact hS.not_reachableWithout_of_cut_subset
    (fun _ _ _ hv hw ↦ (mem_edgeMengerCutArrows (Q := Q)).2 ⟨hv, hw⟩) a ha b hb

/-- Every finite arrow separator gives an auxiliary source-to-sink cut whose capacity is at most
the size of the separator. -/
theorem exists_arrowSum_edgeMengerCapacity_le_card_of_separator
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (F : Finset (Σ x y, Q x y))
    (hF : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableWithout (F : Set (Σ x y, Q x y)) a b) :
    ∃ S : Finset (V ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (edgeMengerCapacity (Q := Q) A B) S Sᶜ ≤ (#F : ℤ) := by
  obtain ⟨R, hR, hcap⟩ := exists_isAdmissible_arrowSum_one_le_card_of_separator F hF
  refine ⟨R.disjSum {false}, by simp, by simp, ?_⟩
  rw [edgeMengerCapacity_def, hR.arrowSum_auxTerminalCapacity]
  exact hcap

/-- For disjoint terminal sets, some auxiliary cut is smaller than the large terminal capacity.
Thus a minimum cut cannot use an auxiliary terminal arrow. -/
theorem exists_arrowSum_edgeMengerCapacity_lt_edgeMengerTerminalCapacity
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (hAB : Disjoint A B) :
    ∃ S : Finset (V ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (edgeMengerCapacity (Q := Q) A B) S Sᶜ <
        edgeMengerTerminalCapacity (Q := Q) := by
  obtain ⟨S, hsource, hsink, hcap⟩ :=
    exists_arrowSum_edgeMengerCapacity_le_card_of_separator
      (A := A) (B := B) (univ : Finset (Σ x y, Q x y)) (by
        intro a ha b hb hab
        obtain ⟨p, hp⟩ := reachableWithout_def.1 hab
        have habne : a ≠ b := fun h ↦ disjoint_left.1 hAB ha (h ▸ hb)
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (p.arrows_ne_nil habne)
        exact hp e he (mem_univ e))
  refine ⟨S, hsource, hsink, hcap.trans_lt ?_⟩
  rw [edgeMengerTerminalCapacity_def]
  simp

end TauCeti
