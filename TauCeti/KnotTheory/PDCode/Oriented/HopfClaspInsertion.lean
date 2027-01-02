/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.ChangeCrossing
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Linking
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Two.Circles
public import TauCeti.KnotTheory.PDCode.Oriented.HopfLink

/-!
# Signed Hopf-clasp insertion

An ordinary oriented clasp insertion is a cancelling second-Reidemeister pair. Switching its
first new crossing or its second gives two corrected signed candidates. Each candidate has two
crossings with one common sign, and the two common signs are opposite.

The positive and negative variants choose the insertion parameter from the actual directions of
the cut arcs only after these sign equations have been proved. They change both ordered
over-linking sums directly, without invoking planar linking symmetry. The full formula retains
self-crossings and unrelated component pairs.

References: G. Torres, *Four Manifold Topology*, Definitions 3.31–3.32 and 3.36, p. 14;
M. Goussarov, M. Polyak and O. Viro, *Finite type invariants of classical and virtual knots*,
Topology 39 (2000), §1.7.
-/

public section

noncomputable section

namespace TauCeti.OrientedPDCode

open Finset PDCode

variable {n : ℕ}

/-! ### Relabelling extensions -/

/-- Extend a relabelling of old half-edges by fixing the eight half-edges of the inserted clasp. -/
def claspHalfRelabel {m : ℕ} (half : Fin (4 * n) ≃ Fin (4 * m)) :
    Fin (4 * (n + 2)) ≃ Fin (4 * (m + 2)) :=
  (halfEdgeSuccEquiv (n + 1)).symm.trans
    ((Equiv.sumCongr
      ((halfEdgeSuccEquiv n).symm.trans
        ((Equiv.sumCongr half (Equiv.refl (Fin 4))).trans (halfEdgeSuccEquiv m)))
      (Equiv.refl (Fin 4))).trans (halfEdgeSuccEquiv (m + 1)))

/-- Extend a relabelling of old crossings by fixing the two inserted crossings. -/
def claspCrossRelabel {m : ℕ} (cross : Fin n ≃ Fin m) : Fin (n + 2) ≃ Fin (m + 2) :=
  (finSumFinEquiv : Fin n ⊕ Fin 2 ≃ Fin (n + 2)).symm.trans
    ((Equiv.sumCongr cross (Equiv.refl (Fin 2))).trans
      (finSumFinEquiv : Fin m ⊕ Fin 2 ≃ Fin (m + 2)))

@[simp] theorem claspHalfRelabel_old {m : ℕ} (half : Fin (4 * n) ≃ Fin (4 * m))
    (x : Fin (4 * n)) :
    claspHalfRelabel half
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))) =
      halfEdgeSuccEquiv (m + 1) (.inl (halfEdgeSuccEquiv m (.inl (half x)))) := by
  simp [claspHalfRelabel]

@[simp] theorem claspHalfRelabel_first {m : ℕ} (half : Fin (4 * n) ≃ Fin (4 * m))
    (s : Fin 4) :
    claspHalfRelabel half
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s)))) =
      halfEdgeSuccEquiv (m + 1) (.inl (halfEdgeSuccEquiv m (.inr s))) := by
  simp [claspHalfRelabel]

@[simp] theorem claspHalfRelabel_second {m : ℕ} (half : Fin (4 * n) ≃ Fin (4 * m))
    (s : Fin 4) :
    claspHalfRelabel half (halfEdgeSuccEquiv (n + 1) (.inr s)) =
      halfEdgeSuccEquiv (m + 1) (.inr s) := by
  simp [claspHalfRelabel]

@[simp] theorem claspHalfRelabel_symm_old {m : ℕ} (half : Fin (4 * n) ≃ Fin (4 * m))
    (x : Fin (4 * n)) :
    (claspHalfRelabel half).symm
        (halfEdgeSuccEquiv (m + 1) (.inl (halfEdgeSuccEquiv m (.inl (half x))))) =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x))) := by
  apply (claspHalfRelabel half).injective
  simp

@[simp] theorem claspHalfRelabel_symm_first {m : ℕ}
    (half : Fin (4 * n) ≃ Fin (4 * m)) (s : Fin 4) :
    (claspHalfRelabel half).symm
        (halfEdgeSuccEquiv (m + 1) (.inl (halfEdgeSuccEquiv m (.inr s)))) =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s))) := by
  apply (claspHalfRelabel half).injective
  simp

@[simp] theorem claspHalfRelabel_symm_second {m : ℕ}
    (half : Fin (4 * n) ≃ Fin (4 * m)) (s : Fin 4) :
    (claspHalfRelabel half).symm (halfEdgeSuccEquiv (m + 1) (.inr s)) =
      halfEdgeSuccEquiv (n + 1) (.inr s) := by
  apply (claspHalfRelabel half).injective
  simp

@[simp] theorem claspCrossRelabel_old {m : ℕ} (cross : Fin n ≃ Fin m) (i : Fin n) :
    claspCrossRelabel cross i.castSucc.castSucc = (cross i).castSucc.castSucc := by
  change claspCrossRelabel cross (Fin.castAdd 2 i) = Fin.castAdd 2 (cross i)
  simp [claspCrossRelabel]

@[simp] theorem claspCrossRelabel_first {m : ℕ} (cross : Fin n ≃ Fin m) :
    claspCrossRelabel cross (Fin.last n).castSucc = (Fin.last m).castSucc := by
  change claspCrossRelabel cross (Fin.natAdd n (0 : Fin 2)) = Fin.natAdd m (0 : Fin 2)
  simp [claspCrossRelabel]

@[simp] theorem claspCrossRelabel_second {m : ℕ} (cross : Fin n ≃ Fin m) :
    claspCrossRelabel cross (Fin.last (n + 1)) = Fin.last (m + 1) := by
  change claspCrossRelabel cross (Fin.natAdd n (1 : Fin 2)) = Fin.natAdd m (1 : Fin 2)
  simp [claspCrossRelabel]

@[simp] theorem claspCrossRelabel_symm_old {m : ℕ} (cross : Fin n ≃ Fin m) (i : Fin n) :
    (claspCrossRelabel cross).symm (cross i).castSucc.castSucc = i.castSucc.castSucc := by
  apply (claspCrossRelabel cross).injective
  simp

@[simp] theorem claspCrossRelabel_symm_first {m : ℕ} (cross : Fin n ≃ Fin m) :
    (claspCrossRelabel cross).symm (Fin.last m).castSucc = (Fin.last n).castSucc := by
  apply (claspCrossRelabel cross).injective
  simp

@[simp] theorem claspCrossRelabel_symm_second {m : ℕ} (cross : Fin n ≃ Fin m) :
    (claspCrossRelabel cross).symm (Fin.last (m + 1)) = Fin.last (n + 1) := by
  apply (claspCrossRelabel cross).injective
  simp

@[simp] theorem claspHalfRelabel_crossingSlot {m : ℕ}
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hslot : ∀ i s, half (crossingSlotEquiv n (i, s)) =
      crossingSlotEquiv m (cross i, s))
    (i : Fin (n + 2)) (s : Fin 4) :
    claspHalfRelabel half (crossingSlotEquiv (n + 2) (i, s)) =
      crossingSlotEquiv (m + 2) (claspCrossRelabel cross i, s) := by
  induction i using Fin.lastCases with
  | last => simp [crossingSlotEquiv_succ_last]
  | cast i =>
      induction i using Fin.lastCases with
      | last => simp [crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last]
      | cast i => simp [crossingSlotEquiv_succ_castSucc, hslot]

@[simp] theorem claspHalfRelabel_symm_crossingSlot {m : ℕ}
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hslot : ∀ i s, half (crossingSlotEquiv n (i, s)) =
      crossingSlotEquiv m (cross i, s))
    (i : Fin (n + 2)) (s : Fin 4) :
    (claspHalfRelabel half).symm
        (crossingSlotEquiv (m + 2) (claspCrossRelabel cross i, s)) =
      crossingSlotEquiv (n + 2) (i, s) := by
  apply (claspHalfRelabel half).injective
  rw [Equiv.apply_symm_apply]
  exact (claspHalfRelabel_crossingSlot half cross hslot i s).symm

@[simp] theorem crossingBlockClaspRelabel_symm_old {m : ℕ} (cross : Fin n ≃ Fin m)
    (i : Fin n) (s : Fin 4) :
    crossingBlockEquiv (claspCrossRelabel cross).symm
        (halfEdgeSuccEquiv (m + 1)
          (.inl (halfEdgeSuccEquiv m (.inl (crossingSlotEquiv m (cross i, s)))))) =
      halfEdgeSuccEquiv (n + 1)
        (.inl (halfEdgeSuccEquiv n (.inl (crossingSlotEquiv n (i, s))))) := by
  rw [← crossingSlotEquiv_succ_castSucc (cross i) s,
    ← crossingSlotEquiv_succ_castSucc (cross i).castSucc s,
    ← crossingSlotEquiv_succ_castSucc i s,
    ← crossingSlotEquiv_succ_castSucc i.castSucc s]
  rw [crossingBlockEquiv_apply_crossingSlotEquiv]
  simp

@[simp] theorem crossingBlockClaspRelabel_symm_first {m : ℕ} (cross : Fin n ≃ Fin m)
    (s : Fin 4) :
    crossingBlockEquiv (claspCrossRelabel cross).symm
        (halfEdgeSuccEquiv (m + 1) (.inl (halfEdgeSuccEquiv m (.inr s)))) =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s))) := by
  rw [← crossingSlotEquiv_succ_last (n := m) s,
    ← crossingSlotEquiv_succ_castSucc (Fin.last m) s,
    ← crossingSlotEquiv_succ_last (n := n) s,
    ← crossingSlotEquiv_succ_castSucc (Fin.last n) s]
  rw [crossingBlockEquiv_apply_crossingSlotEquiv]
  simp

@[simp] theorem crossingBlockClaspRelabel_symm_second {m : ℕ} (cross : Fin n ≃ Fin m)
    (s : Fin 4) :
    crossingBlockEquiv (claspCrossRelabel cross).symm (halfEdgeSuccEquiv (m + 1) (.inr s)) =
      halfEdgeSuccEquiv (n + 1) (.inr s) := by
  rw [← crossingSlotEquiv_succ_last (n := m + 1) s,
    ← crossingSlotEquiv_succ_last (n := n + 1) s]
  rw [crossingBlockEquiv_apply_crossingSlotEquiv]
  simp

/-- Relabelling transports the condition that the second cut is not the mate of the first. -/
theorem relabel_edgePair_ne {m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (p q : Fin (4 * n)) (hqe : q ≠ D.edgePair.val p) :
    half q ≠ (D.relabel half cross).edgePair.val (half p) := by
  intro h
  apply hqe
  simpa using congrArg half.symm h

private theorem relabel_insertClasp_edgePair {m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    ((D.insertClasp p q b hqp hqe).relabel
      (claspHalfRelabel half) (claspCrossRelabel cross)).edgePair =
      ((D.relabel half cross).insertClasp (half p) (half q) b (half.injective.ne hqp)
        (relabel_edgePair_ne D half cross p q hqe)).edgePair := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨x, rfl⟩ := (halfEdgeSuccEquiv (m + 1)).surjective x
  rcases x with x | s
  · obtain ⟨x, rfl⟩ := (halfEdgeSuccEquiv m).surjective x
    rcases x with x | s
    · obtain ⟨x, rfl⟩ := half.surjective x
      by_cases hxp : x = p
      · subst x; simp
      by_cases hxe : x = D.edgePair.val p
      · subst x
        calc
          _ = halfEdgeSuccEquiv (m + 1) (.inr 3) := by simp
          _ = _ := by
            convert ((D.relabel half cross).insertClasp_edgePair_inl_inl_apply_self
              (half p) (half q) b (half.injective.ne hqp)
              (relabel_edgePair_ne D half cross p q hqe)).symm using 1
            simp
      by_cases hxq : x = q
      · subst x; simp
      by_cases hxe' : x = D.edgePair.val q
      · subst x
        calc
          _ = halfEdgeSuccEquiv (m + 1) (.inr 2) := by simp
          _ = _ := by
            convert ((D.relabel half cross).insertClasp_edgePair_inl_inl_apply_right
              (half p) (half q) b (half.injective.ne hqp)
              (relabel_edgePair_ne D half cross p q hqe)).symm using 1
            simp
      · simp [hxp, hxe, hxq, hxe']
    · fin_cases s <;> simp
  · fin_cases s <;> simp

private theorem relabel_insertClasp_toPDCode {m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    ((D.insertClasp p q b hqp hqe).relabel
      (claspHalfRelabel half) (claspCrossRelabel cross)).toPDCode =
      ((D.relabel half cross).insertClasp (half p) (half q) b (half.injective.ne hqp)
        (relabel_edgePair_ne D half cross p q hqe)).toPDCode := by
  apply PDCode.ext
  · apply Equiv.ext
    intro x
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv (m + 2)).surjective x
    rw [← crossing_apply, ← crossing_apply]
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
            obtain ⟨i, rfl⟩ := cross.surjective i
            simp
  · exact relabel_insertClasp_edgePair D half cross p q b hqp hqe
  · simp
  · funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
            obtain ⟨i, rfl⟩ := cross.surjective i
            simp

private theorem relabel_insertClasp_orientation {m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    ((D.insertClasp p q b hqp hqe).relabel
      (claspHalfRelabel half) (claspCrossRelabel cross)).orientation =
      ((D.relabel half cross).insertClasp (half p) (half q) b (half.injective.ne hqp)
        (relabel_edgePair_ne D half cross p q hqe)).orientation := by
  funext x
  obtain ⟨x, rfl⟩ := (halfEdgeSuccEquiv (m + 1)).surjective x
  rcases x with x | s
  · obtain ⟨x, rfl⟩ := (halfEdgeSuccEquiv m).surjective x
    rcases x with x | s
    · obtain ⟨x, rfl⟩ := half.surjective x
      simp
    · fin_cases s <;> simp
  · fin_cases s <;> simp

/-- Clasp insertion is natural under simultaneous relabelling of old half-edges and crossings,
with the two new crossings and their eight half-edges fixed. -/
theorem relabel_insertClasp {m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    (D.insertClasp p q b hqp hqe).relabel (claspHalfRelabel half) (claspCrossRelabel cross) =
      (D.relabel half cross).insertClasp (half p) (half q) b (half.injective.ne hqp)
        (relabel_edgePair_ne D half cross p q hqe) := by
  apply OrientedPDCode.ext
  · exact relabel_insertClasp_toPDCode D half cross p q b hqp hqe
  · exact relabel_insertClasp_orientation D half cross p q b hqp hqe
  · simp

section Candidates

variable (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

/-- Insert the cancelling clasp and switch its first new crossing. -/
def switchFirstClasp : OrientedPDCode (n + 2) :=
  (D.insertClasp p q b hqp hqe).changeCrossing (Fin.last n).castSucc

/-- Insert the cancelling clasp and switch its second new crossing. -/
def switchSecondClasp : OrientedPDCode (n + 2) :=
  (D.insertClasp p q b hqp hqe).changeCrossing (Fin.last (n + 1))

/-- Component transport through insertion and the first crossing switch. -/
def switchFirstClaspComponentEquiv : D.Component ≃ (D.switchFirstClasp p q b hqp hqe).Component :=
  (D.insertClaspComponentEquiv p q b hqp hqe).trans
    ((D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv (Fin.last n).castSucc)

/-- Component transport through insertion and the second crossing switch. -/
def switchSecondClaspComponentEquiv :
    D.Component ≃ (D.switchSecondClasp p q b hqp hqe).Component :=
  (D.insertClaspComponentEquiv p q b hqp hqe).trans
    ((D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv (Fin.last (n + 1)))

/-- The first-switch transport carries every old half-edge label to its included label. -/
@[simp] theorem switchFirstClaspComponentEquiv_inl_halfEdge (x : Fin (4 * n)) :
    D.switchFirstClaspComponentEquiv p q b hqp hqe
        (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl ((D.switchFirstClasp p q b hqp hqe).crossingComponentOfHalfEdge
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x))))) := by
  change (D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv
      (Fin.last n).castSucc
      (D.insertClaspComponentEquiv p q b hqp hqe
        (.inl (D.crossingComponentOfHalfEdge x))) = _
  rw [D.insertClaspComponentEquiv_inl_halfEdge,
    (D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv_inl_crossingComponentOfHalfEdge]
  rfl

/-- The second-switch transport carries every old half-edge label to its included label. -/
@[simp] theorem switchSecondClaspComponentEquiv_inl_halfEdge (x : Fin (4 * n)) :
    D.switchSecondClaspComponentEquiv p q b hqp hqe
        (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl ((D.switchSecondClasp p q b hqp hqe).crossingComponentOfHalfEdge
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x))))) := by
  change (D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv
      (Fin.last (n + 1))
      (D.insertClaspComponentEquiv p q b hqp hqe
        (.inl (D.crossingComponentOfHalfEdge x))) = _
  rw [D.insertClaspComponentEquiv_inl_halfEdge,
    (D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv_inl_crossingComponentOfHalfEdge]
  rfl

/-- The first-switch transport fixes every crossing-free component label. -/
@[simp] theorem switchFirstClaspComponentEquiv_inr
    (i : Fin D.crossinglessComponentCount) :
    D.switchFirstClaspComponentEquiv p q b hqp hqe (.inr i) =
      .inr (Fin.cast (by simp [switchFirstClasp]) i) := by
  change (D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv
      (Fin.last n).castSucc (D.insertClaspComponentEquiv p q b hqp hqe (.inr i)) = _
  rw [D.insertClaspComponentEquiv_inr,
    (D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv_inr]
  rfl

/-- The second-switch transport fixes every crossing-free component label. -/
@[simp] theorem switchSecondClaspComponentEquiv_inr
    (i : Fin D.crossinglessComponentCount) :
    D.switchSecondClaspComponentEquiv p q b hqp hqe (.inr i) =
      .inr (Fin.cast (by simp [switchSecondClasp]) i) := by
  change (D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv
      (Fin.last (n + 1)) (D.insertClaspComponentEquiv p q b hqp hqe (.inr i)) = _
  rw [D.insertClaspComponentEquiv_inr,
    (D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv_inr]
  rfl

/-- The first candidate negates the sign of the insertion's first new crossing. -/
@[simp] theorem crossingSign_switchFirstClasp_castSucc_last :
    (D.switchFirstClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc =
      -(D.insertClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc := by
  simp [switchFirstClasp]

/-- The first candidate has the same sign at both new crossings. -/
@[simp] theorem crossingSign_switchFirstClasp_last :
    (D.switchFirstClasp p q b hqp hqe).crossingSign (Fin.last (n + 1)) =
      -(D.insertClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc := by
  rw [switchFirstClasp,
    (D.insertClasp p q b hqp hqe).crossingSign_changeCrossing_of_ne]
  · simp
  · exact (Fin.castSucc_ne_last (Fin.last n)).symm

/-- The second candidate retains the first new crossing's sign there. -/
@[simp] theorem crossingSign_switchSecondClasp_castSucc_last :
    (D.switchSecondClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc =
      (D.insertClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc := by
  simp [switchSecondClasp]

/-- The second candidate has the same sign at both new crossings. -/
@[simp] theorem crossingSign_switchSecondClasp_last :
    (D.switchSecondClasp p q b hqp hqe).crossingSign (Fin.last (n + 1)) =
      (D.insertClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc := by
  simp [switchSecondClasp]

/-- The common signs of the two corrected candidates are opposite. -/
theorem crossingSign_switchFirstClasp_eq_neg_switchSecondClasp :
    (D.switchFirstClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc =
      -(D.switchSecondClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc := by
  simp

private theorem switchSecondClasp_not_overPair :
    (D.switchSecondClasp p q (!b) hqp hqe).overPair =
      (D.switchFirstClasp p q b hqp hqe).overPair := by
  funext i
  change ((D.insertClasp p q (!b) hqp hqe).changeCrossing
      (Fin.last (n + 1))).overPair i =
    ((D.insertClasp p q b hqp hqe).changeCrossing (Fin.last n).castSucc).overPair i
  simp only [toPDCode_changeCrossing, toPDCode_insertClasp]
  induction i using Fin.lastCases with
  | last =>
      calc
        _ = !(D.toPDCode.insertClasp p q (!b) hqp hqe).overPair
            (Fin.last (n + 1)) := by
          simpa only [toPDCode_changeCrossing, toPDCode_insertClasp] using
            PDCode.changeCrossing_overPair_self
              (D.toPDCode.insertClasp p q (!b) hqp hqe) (Fin.last (n + 1))
        _ = (D.toPDCode.insertClasp p q b hqp hqe).overPair
            (Fin.last (n + 1)) := by simp
        _ = _ := by
          symm
          simpa only [toPDCode_changeCrossing, toPDCode_insertClasp] using
            PDCode.changeCrossing_overPair_of_ne
              (D.toPDCode.insertClasp p q b hqp hqe) (Fin.last n).castSucc
              (Fin.castSucc_ne_last (Fin.last n)).symm
  | cast i =>
      induction i using Fin.lastCases with
      | last =>
          calc
            _ = (D.toPDCode.insertClasp p q (!b) hqp hqe).overPair
                (Fin.last n).castSucc := by
              simpa only [toPDCode_changeCrossing, toPDCode_insertClasp] using
                PDCode.changeCrossing_overPair_of_ne
                  (D.toPDCode.insertClasp p q (!b) hqp hqe) (Fin.last (n + 1))
                  (Fin.castSucc_ne_last (Fin.last n))
            _ = !(D.toPDCode.insertClasp p q b hqp hqe).overPair
                (Fin.last n).castSucc := by simp
            _ = _ := by
              symm
              simpa only [toPDCode_changeCrossing, toPDCode_insertClasp] using
                PDCode.changeCrossing_overPair_self
                  (D.toPDCode.insertClasp p q b hqp hqe) (Fin.last n).castSucc
      | cast i => simp

private theorem switchSecondClasp_not_toPDCode :
    (D.switchSecondClasp p q (!b) hqp hqe).toPDCode =
      (D.switchFirstClasp p q b hqp hqe).toPDCode := by
  apply PDCode.ext
  · apply Equiv.ext
    intro x
    obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv (n + 2)).surjective x
    induction i using Fin.lastCases with
    | last => simp [switchSecondClasp, switchFirstClasp]
    | cast i => induction i using Fin.lastCases <;>
        simp [switchSecondClasp, switchFirstClasp]
  · apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨x, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective x
    rcases x with x | slot
    · obtain ⟨x, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
      rcases x with x | slot
      · by_cases hxp : x = p
        · subst x; simp [switchSecondClasp, switchFirstClasp]
        by_cases hxe : x = D.edgePair.val p
        · subst x; simp [switchSecondClasp, switchFirstClasp]
        by_cases hxq : x = q
        · subst x; simp [switchSecondClasp, switchFirstClasp]
        by_cases hxe' : x = D.edgePair.val q
        · subst x; simp [switchSecondClasp, switchFirstClasp]
        · simp [switchSecondClasp, switchFirstClasp, hxp, hxe, hxq, hxe']
      · fin_cases slot <;> simp [switchSecondClasp, switchFirstClasp]
    · fin_cases slot <;> simp [switchSecondClasp, switchFirstClasp]
  · simp [switchSecondClasp, switchFirstClasp]
  · exact D.switchSecondClasp_not_overPair p q b hqp hqe

private theorem switchSecondClasp_not_orientation :
    (D.switchSecondClasp p q (!b) hqp hqe).orientation =
      (D.switchFirstClasp p q b hqp hqe).orientation := by
  funext x
  obtain ⟨x, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective x
  rcases x with x | slot
  · obtain ⟨x, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
    rcases x with x | slot <;> simp [switchSecondClasp, switchFirstClasp]
  · simp [switchSecondClasp, switchFirstClasp]

/-- Complementing which strand passes over and switching the other new crossing gives the same
signed clasp. -/
theorem switchSecondClasp_not :
    D.switchSecondClasp p q (!b) hqp hqe = D.switchFirstClasp p q b hqp hqe := by
  apply OrientedPDCode.ext
  · exact D.switchSecondClasp_not_toPDCode p q b hqp hqe
  · exact D.switchSecondClasp_not_orientation p q b hqp hqe
  · simp [switchSecondClasp, switchFirstClasp]

open Classical in
/-- Complete ordered-linking formula for the first corrected candidate, including self-crossings
and unrelated pairs. -/
theorem overLinkingNumber_switchFirstClasp (a c : D.Component) :
    (D.switchFirstClasp p q b hqp hqe).overLinkingNumber
        (D.switchFirstClaspComponentEquiv p q b hqp hqe a)
        (D.switchFirstClaspComponentEquiv p q b hqp hqe c) =
      D.overLinkingNumber a c +
        (if (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = c then
          -(D.insertClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc else 0) +
        (if (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = c then
          -(D.insertClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc else 0) := by
  change ((D.insertClasp p q b hqp hqe).changeCrossing (Fin.last n).castSucc).overLinkingNumber
      ((D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv (Fin.last n).castSucc
        (D.insertClaspComponentEquiv p q b hqp hqe a))
      ((D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv (Fin.last n).castSucc
        (D.insertClaspComponentEquiv p q b hqp hqe c)) = _
  rw [
    (D.insertClasp p q b hqp hqe).overLinkingNumber_changeCrossing,
    D.overLinkingNumber_insertClasp]
  cases b <;>
    simp only [overComponent_insertClasp_castSucc_last,
      underComponent_insertClasp_castSucc_last, Equiv.apply_eq_iff_eq,
      Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> ring

open Classical in
/-- Complete ordered-linking formula for the second corrected candidate. -/
theorem overLinkingNumber_switchSecondClasp (a c : D.Component) :
    (D.switchSecondClasp p q b hqp hqe).overLinkingNumber
        (D.switchSecondClaspComponentEquiv p q b hqp hqe a)
        (D.switchSecondClaspComponentEquiv p q b hqp hqe c) =
      D.overLinkingNumber a c +
        (if (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = c then
          (D.insertClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc else 0) +
        (if (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = c then
          (D.insertClasp p q b hqp hqe).crossingSign (Fin.last n).castSucc else 0) := by
  change ((D.insertClasp p q b hqp hqe).changeCrossing (Fin.last (n + 1))).overLinkingNumber
      ((D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv (Fin.last (n + 1))
        (D.insertClaspComponentEquiv p q b hqp hqe a))
      ((D.insertClasp p q b hqp hqe).changeCrossingComponentEquiv (Fin.last (n + 1))
        (D.insertClaspComponentEquiv p q b hqp hqe c)) = _
  rw [
    (D.insertClasp p q b hqp hqe).overLinkingNumber_changeCrossing,
    D.overLinkingNumber_insertClasp]
  cases b <;>
    simp only [overComponent_insertClasp_last, underComponent_insertClasp_last,
      crossingSign_insertClasp_last, Equiv.apply_eq_iff_eq,
      Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> ring

end Candidates

/-! ### Positive and negative signed clasps -/

section Signed

variable (D : OrientedPDCode n) (p q : Fin (4 * n)) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

/-- The insertion parameter determined by the actual orientations of the two cut arcs. -/
def hopfClaspOverPair : Bool := D.orientation p ^^ D.orientation q

/-- Positive Hopf-clasp insertion, defined from the proved-positive second-switch candidate. -/
def positiveHopfClasp : OrientedPDCode (n + 2) :=
  D.switchSecondClasp p q (D.hopfClaspOverPair p q) hqp hqe

/-- Negative Hopf-clasp insertion, defined from the proved-negative first-switch candidate. -/
def negativeHopfClasp : OrientedPDCode (n + 2) :=
  D.switchFirstClasp p q (D.hopfClaspOverPair p q) hqp hqe

/-- Component transport through the positive Hopf-clasp insertion. -/
def positiveHopfClaspComponentEquiv : D.Component ≃ (D.positiveHopfClasp p q hqp hqe).Component :=
  D.switchSecondClaspComponentEquiv p q (D.hopfClaspOverPair p q) hqp hqe

/-- Component transport through the negative Hopf-clasp insertion. -/
def negativeHopfClaspComponentEquiv : D.Component ≃ (D.negativeHopfClasp p q hqp hqe).Component :=
  D.switchFirstClaspComponentEquiv p q (D.hopfClaspOverPair p q) hqp hqe

/-- The first new crossing of the positive Hopf clasp is positive. -/
@[simp] theorem crossingSign_positiveHopfClasp_castSucc_last :
    (D.positiveHopfClasp p q hqp hqe).crossingSign (Fin.last n).castSucc = 1 := by
  simp [positiveHopfClasp, hopfClaspOverPair]

/-- The second new crossing of the positive Hopf clasp is positive. -/
@[simp] theorem crossingSign_positiveHopfClasp_last :
    (D.positiveHopfClasp p q hqp hqe).crossingSign (Fin.last (n + 1)) = 1 := by
  simp [positiveHopfClasp, hopfClaspOverPair]

/-- The first new crossing of the negative Hopf clasp is negative. -/
@[simp] theorem crossingSign_negativeHopfClasp_castSucc_last :
    (D.negativeHopfClasp p q hqp hqe).crossingSign (Fin.last n).castSucc = -1 := by
  simp [negativeHopfClasp, hopfClaspOverPair]

/-- The second new crossing of the negative Hopf clasp is negative. -/
@[simp] theorem crossingSign_negativeHopfClasp_last :
    (D.negativeHopfClasp p q hqp hqe).crossingSign (Fin.last (n + 1)) = -1 := by
  simp [negativeHopfClasp, hopfClaspOverPair]

/-- Reflection exchanges the positive and negative signed Hopf clasps. -/
@[simp] theorem mirror_positiveHopfClasp :
    (D.positiveHopfClasp p q hqp hqe).mirror =
      D.mirror.negativeHopfClasp p q hqp (by rwa [mirror_toPDCode, mirror_edgePair]) := by
  rw [positiveHopfClasp, switchSecondClasp, mirror_changeCrossing, mirror_insertClasp]
  change D.mirror.switchSecondClasp p q (!D.hopfClaspOverPair p q) hqp _ =
    D.mirror.switchFirstClasp p q (D.mirror.hopfClaspOverPair p q) hqp _
  rw [show D.mirror.hopfClaspOverPair p q = D.hopfClaspOverPair p q by
    simp [hopfClaspOverPair]]
  exact D.mirror.switchSecondClasp_not p q (D.hopfClaspOverPair p q) hqp _

/-- Reflection exchanges the negative and positive signed Hopf clasps. -/
@[simp] theorem mirror_negativeHopfClasp :
    (D.negativeHopfClasp p q hqp hqe).mirror =
      D.mirror.positiveHopfClasp p q hqp (by rwa [mirror_toPDCode, mirror_edgePair]) := by
  rw [negativeHopfClasp, switchFirstClasp, mirror_changeCrossing, mirror_insertClasp]
  change D.mirror.switchFirstClasp p q (!D.hopfClaspOverPair p q) hqp _ =
    D.mirror.switchSecondClasp p q (D.mirror.hopfClaspOverPair p q) hqp _
  rw [show D.mirror.hopfClaspOverPair p q = D.hopfClaspOverPair p q by
    simp [hopfClaspOverPair]]
  symm
  simpa using D.mirror.switchSecondClasp_not p q (!D.hopfClaspOverPair p q) hqp _

/-- Reversing all component directions preserves the positive signed Hopf clasp. -/
@[simp] theorem reverse_positiveHopfClasp :
    (D.positiveHopfClasp p q hqp hqe).reverse =
      D.reverse.positiveHopfClasp p q hqp (by rwa [reverse_toPDCode]) := by
  simp [positiveHopfClasp, switchSecondClasp, hopfClaspOverPair]

/-- Reversing all component directions preserves the negative signed Hopf clasp. -/
@[simp] theorem reverse_negativeHopfClasp :
    (D.negativeHopfClasp p q hqp hqe).reverse =
      D.reverse.negativeHopfClasp p q hqp (by rwa [reverse_toPDCode]) := by
  simp [negativeHopfClasp, switchFirstClasp, hopfClaspOverPair]

/-- Relabelling the old diagram and then inserting a positive signed clasp agrees with extending
the relabelling over an already inserted clasp. -/
theorem relabel_positiveHopfClasp {m : ℕ}
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.positiveHopfClasp p q hqp hqe).relabel
        (claspHalfRelabel half) (claspCrossRelabel cross) =
      (D.relabel half cross).positiveHopfClasp (half p) (half q)
        (half.injective.ne hqp)
        (by
          intro h
          apply hqe
          simpa using congrArg half.symm h) := by
  rw [positiveHopfClasp, switchSecondClasp, relabel_changeCrossing,
    claspCrossRelabel_second, relabel_insertClasp]
  change (D.relabel half cross).switchSecondClasp (half p) (half q)
      (D.hopfClaspOverPair p q) _ _ = _
  rw [positiveHopfClasp, show (D.relabel half cross).hopfClaspOverPair (half p) (half q) =
    D.hopfClaspOverPair p q by simp [hopfClaspOverPair]]

/-- Relabelling the old diagram and then inserting a negative signed clasp agrees with extending
the relabelling over an already inserted clasp. -/
theorem relabel_negativeHopfClasp {m : ℕ}
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.negativeHopfClasp p q hqp hqe).relabel
        (claspHalfRelabel half) (claspCrossRelabel cross) =
      (D.relabel half cross).negativeHopfClasp (half p) (half q)
        (half.injective.ne hqp)
        (by
          intro h
          apply hqe
          simpa using congrArg half.symm h) := by
  rw [negativeHopfClasp, switchFirstClasp, relabel_changeCrossing,
    claspCrossRelabel_first, relabel_insertClasp]
  change (D.relabel half cross).switchFirstClasp (half p) (half q)
      (D.hopfClaspOverPair p q) _ _ = _
  rw [negativeHopfClasp, show (D.relabel half cross).hopfClaspOverPair (half p) (half q) =
    D.hopfClaspOverPair p q by simp [hopfClaspOverPair]]

open Classical in
/-- Complete positive signed-clasp update. No distinct-component assumption is made. -/
theorem overLinkingNumber_positiveHopfClasp (a c : D.Component) :
    (D.positiveHopfClasp p q hqp hqe).overLinkingNumber
        (D.positiveHopfClaspComponentEquiv p q hqp hqe a)
        (D.positiveHopfClaspComponentEquiv p q hqp hqe c) =
      D.overLinkingNumber a c +
        (if (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = c then 1 else 0) +
        (if (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = c then 1 else 0) := by
  change (D.switchSecondClasp p q (D.hopfClaspOverPair p q) hqp hqe).overLinkingNumber
      (D.switchSecondClaspComponentEquiv p q (D.hopfClaspOverPair p q) hqp hqe a)
      (D.switchSecondClaspComponentEquiv p q (D.hopfClaspOverPair p q) hqp hqe c) = _
  simpa [hopfClaspOverPair] using
    D.overLinkingNumber_switchSecondClasp p q (D.hopfClaspOverPair p q) hqp hqe a c

open Classical in
/-- Complete negative signed-clasp update. No distinct-component assumption is made. -/
theorem overLinkingNumber_negativeHopfClasp (a c : D.Component) :
    (D.negativeHopfClasp p q hqp hqe).overLinkingNumber
        (D.negativeHopfClaspComponentEquiv p q hqp hqe a)
        (D.negativeHopfClaspComponentEquiv p q hqp hqe c) =
      D.overLinkingNumber a c +
        (if (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = c then -1 else 0) +
        (if (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = c then -1 else 0) := by
  change (D.switchFirstClasp p q (D.hopfClaspOverPair p q) hqp hqe).overLinkingNumber
      (D.switchFirstClaspComponentEquiv p q (D.hopfClaspOverPair p q) hqp hqe a)
      (D.switchFirstClaspComponentEquiv p q (D.hopfClaspOverPair p q) hqp hqe c) = _
  simpa [hopfClaspOverPair] using
    D.overLinkingNumber_switchFirstClasp p q (D.hopfClaspOverPair p q) hqp hqe a c

open Classical in
/-- For two distinct selected components, the positive clasp raises the `p`-over-`q` ordered sum
by exactly one. -/
theorem overLinkingNumber_positiveHopfClasp_pq
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) ≠
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.positiveHopfClasp p q hqp hqe).overLinkingNumber
        (D.positiveHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p)))
        (D.positiveHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge q))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge p))
          (.inl (D.crossingComponentOfHalfEdge q)) + 1 := by
  rw [D.overLinkingNumber_positiveHopfClasp]
  simp [hpq, hpq.symm]

open Classical in
/-- For two distinct selected components, the positive clasp also raises the reverse ordered sum
by exactly one. -/
theorem overLinkingNumber_positiveHopfClasp_qp
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) ≠
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.positiveHopfClasp p q hqp hqe).overLinkingNumber
        (D.positiveHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge q)))
        (D.positiveHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge q))
          (.inl (D.crossingComponentOfHalfEdge p)) + 1 := by
  rw [D.overLinkingNumber_positiveHopfClasp]
  simp [hpq, hpq.symm]

open Classical in
/-- The negative clasp lowers the `p`-over-`q` ordered sum by exactly one. -/
theorem overLinkingNumber_negativeHopfClasp_pq
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) ≠
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.negativeHopfClasp p q hqp hqe).overLinkingNumber
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p)))
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge q))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge p))
          (.inl (D.crossingComponentOfHalfEdge q)) - 1 := by
  rw [D.overLinkingNumber_negativeHopfClasp]
  simp [hpq, hpq.symm]
  ring

open Classical in
/-- The negative clasp also lowers the reverse ordered sum by exactly one. -/
theorem overLinkingNumber_negativeHopfClasp_qp
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) ≠
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.negativeHopfClasp p q hqp hqe).overLinkingNumber
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge q)))
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge q))
          (.inl (D.crossingComponentOfHalfEdge p)) - 1 := by
  rw [D.overLinkingNumber_negativeHopfClasp]
  simp [hpq, hpq.symm]
  ring

open Classical in
/-- If both cut arcs lie on the same component, the positive clasp contributes both positive
crossings to that component's ordered self-sum. -/
theorem overLinkingNumber_positiveHopfClasp_self
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) =
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.positiveHopfClasp p q hqp hqe).overLinkingNumber
        (D.positiveHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p)))
        (D.positiveHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge p))
          (.inl (D.crossingComponentOfHalfEdge p)) + 2 := by
  rw [D.overLinkingNumber_positiveHopfClasp]
  simp [hpq]
  ring

open Classical in
/-- If both cut arcs lie on the same component, the negative clasp contributes both negative
crossings to that component's ordered self-sum. -/
theorem overLinkingNumber_negativeHopfClasp_self
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) =
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.negativeHopfClasp p q hqp hqe).overLinkingNumber
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p)))
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge p))
          (.inl (D.crossingComponentOfHalfEdge p)) - 2 := by
  rw [D.overLinkingNumber_negativeHopfClasp]
  simp [hpq]
  ring

open Classical in
/-- Every ordered pair other than the two selected orders is unchanged by the positive clasp. -/
theorem overLinkingNumber_positiveHopfClasp_of_unrelated (a c : D.Component)
    (hpq : ¬((.inl (D.crossingComponentOfHalfEdge p) : D.Component) = a ∧
      (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = c))
    (hqp' : ¬((.inl (D.crossingComponentOfHalfEdge q) : D.Component) = a ∧
      (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = c)) :
    (D.positiveHopfClasp p q hqp hqe).overLinkingNumber
        (D.positiveHopfClaspComponentEquiv p q hqp hqe a)
        (D.positiveHopfClaspComponentEquiv p q hqp hqe c) =
      D.overLinkingNumber a c := by
  rw [D.overLinkingNumber_positiveHopfClasp]
  simp [hpq, hqp']

open Classical in
/-- Every ordered pair other than the two selected orders is unchanged by the negative clasp. -/
theorem overLinkingNumber_negativeHopfClasp_of_unrelated (a c : D.Component)
    (hpq : ¬((.inl (D.crossingComponentOfHalfEdge p) : D.Component) = a ∧
      (.inl (D.crossingComponentOfHalfEdge q) : D.Component) = c))
    (hqp' : ¬((.inl (D.crossingComponentOfHalfEdge q) : D.Component) = a ∧
      (.inl (D.crossingComponentOfHalfEdge p) : D.Component) = c)) :
    (D.negativeHopfClasp p q hqp hqe).overLinkingNumber
        (D.negativeHopfClaspComponentEquiv p q hqp hqe a)
        (D.negativeHopfClaspComponentEquiv p q hqp hqe c) =
      D.overLinkingNumber a c := by
  rw [D.overLinkingNumber_negativeHopfClasp]
  simp [hpq, hqp']

/-- The positive variant has exactly the landed insertion's face-orbit planarity criterion. -/
@[simp] theorem isPlanar_positiveHopfClasp_iff :
    (D.positiveHopfClasp p q hqp hqe).IsPlanar ↔ D.IsPlanar ∧
      (D.face (D.edgePair.val p) = D.face q ∨
        q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) := by
  simp [positiveHopfClasp, switchSecondClasp]

/-- The negative variant has exactly the landed insertion's face-orbit planarity criterion. -/
@[simp] theorem isPlanar_negativeHopfClasp_iff :
    (D.negativeHopfClasp p q hqp hqe).IsPlanar ↔ D.IsPlanar ∧
      (D.face (D.edgePair.val p) = D.face q ∨
        q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) := by
  simp [negativeHopfClasp, switchFirstClasp]

end Signed

/-! ### The zero-crossing two-circle boundary -/

section TwoCircleBoundary

/-- The positive signed clasp obtained by closing the two cut arcs into two circles. -/
def positiveTwoCircleHopfClasp (o₁ o₂ : Bool) : OrientedPDCode 2 :=
  (twoCircleClasp o₁ o₂ (o₁ ^^ o₂)).changeCrossing 1

/-- The negative signed clasp obtained by closing the two cut arcs into two circles. -/
def negativeTwoCircleHopfClasp (o₁ o₂ : Bool) : OrientedPDCode 2 :=
  (twoCircleClasp o₁ o₂ (o₁ ^^ o₂)).changeCrossing 0

/-- The orientation-selected closed clasp starts with a positive first crossing. -/
private theorem crossingSign_twoCircleClasp_xor_zero (o₁ o₂ : Bool) :
    (twoCircleClasp o₁ o₂ (o₁ ^^ o₂)).crossingSign 0 = 1 := by
  cases o₁ <;> cases o₂
  all_goals
    rw [crossingSign_eq_one_iff]
    simp only [crossing_apply, Nat.reduceMul, toPDCode_twoCircleClasp,
      PDCode.twoCircleClasp_halfEdge, Equiv.Perm.one_apply,
      PDCode.twoCircleClasp_overPair]
    rw [orientation_twoCircleClasp, orientation_twoCircleClasp]
    decide

/-- Both crossings of the closed positive boundary are positive. -/
@[simp] theorem crossingSign_positiveTwoCircleHopfClasp (o₁ o₂ : Bool) (i : Fin 2) :
    (positiveTwoCircleHopfClasp o₁ o₂).crossingSign i = 1 := by
  fin_cases i
  · change ((twoCircleClasp o₁ o₂ (o₁ ^^ o₂)).changeCrossing 1).crossingSign 0 = 1
    rw [crossingSign_changeCrossing_of_ne
        (twoCircleClasp o₁ o₂ (o₁ ^^ o₂)) 1 (by decide : (0 : Fin 2) ≠ 1),
      crossingSign_twoCircleClasp_xor_zero]
  · change ((twoCircleClasp o₁ o₂ (o₁ ^^ o₂)).changeCrossing 1).crossingSign 1 = 1
    rw [crossingSign_changeCrossing_self,
      crossingSign_twoCircleClasp_one, crossingSign_twoCircleClasp_xor_zero]
    norm_num

/-- Both crossings of the closed negative boundary are negative. -/
@[simp] theorem crossingSign_negativeTwoCircleHopfClasp (o₁ o₂ : Bool) (i : Fin 2) :
    (negativeTwoCircleHopfClasp o₁ o₂).crossingSign i = -1 := by
  fin_cases i
  · change ((twoCircleClasp o₁ o₂ (o₁ ^^ o₂)).changeCrossing 0).crossingSign 0 = -1
    rw [crossingSign_changeCrossing_self,
      crossingSign_twoCircleClasp_xor_zero]
  · change ((twoCircleClasp o₁ o₂ (o₁ ^^ o₂)).changeCrossing 0).crossingSign 1 = -1
    rw [crossingSign_changeCrossing_of_ne
        (twoCircleClasp o₁ o₂ (o₁ ^^ o₂)) 0 (by decide : (1 : Fin 2) ≠ 0),
      crossingSign_twoCircleClasp_one, crossingSign_twoCircleClasp_xor_zero]

/-- The closed positive boundary and the standard positive Hopf-link code have the same crossing
sign at every crossing. -/
theorem crossingSign_positiveTwoCircleHopfClasp_eq_positiveHopfLinkPDCode
    (o₁ o₂ : Bool) (i : Fin 2) :
    (positiveTwoCircleHopfClasp o₁ o₂).crossingSign i =
      positiveHopfLinkPDCode.crossingSign i := by
  simp

/-- The closed positive boundary has the same writhe as the standard positive Hopf-link code. -/
theorem positiveTwoCircleHopfClasp_compare_positiveHopfLinkPDCode (o₁ o₂ : Bool) :
    (positiveTwoCircleHopfClasp o₁ o₂).writhe = positiveHopfLinkPDCode.writhe := by
  simp [writhe_def]

end TwoCircleBoundary

end TauCeti.OrientedPDCode
