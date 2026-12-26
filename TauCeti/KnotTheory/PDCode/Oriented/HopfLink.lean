/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Oriented.Linking

/-!
# Over-linking numbers of the Hopf link and of the virtual Hopf link

This file evaluates `OrientedPDCode.overLinkingNumber` on two explicit two-component codes.

The positive Hopf link `positiveHopfLinkPDCode` is the standard diagram of two round circles,
both oriented counterclockwise, meeting in two positive crossings. The first component passes over
the second at one crossing and under it at the other, so both over-linking numbers are `1`, the
linking number `+1` of the positive Hopf link.

The virtual Hopf link `virtualHopfLinkPDCode` has a single crossing whose two arcs join opposite
slots, as in the non-planar code of `TauCeti.PDCode.exists_not_isPlanar`. Its two components meet
only at that crossing, so one component passes over the other and never under it: the
over-linking numbers are `1` and `0`. This is the phenomenon noted by Goussarov, Polyak and Viro:
for codes that are not planar the two over-linking numbers `lk_{1/2}` and `lk_{2/1}` are
independent.

## Main definitions

* `TauCeti.positiveHopfLinkPDCode`: a two-crossing code of the positive Hopf link.
* `TauCeti.virtualHopfLinkPDCode`: the one-crossing virtual Hopf link.

## Main results

* `TauCeti.overLinkingNumber_positiveHopfLinkPDCode`,
  `TauCeti.overLinkingNumber_positiveHopfLinkPDCode_swap`: both over-linking numbers of the
  two components of the positive Hopf link are `1`.
* `TauCeti.overLinkingNumber_virtualHopfLinkPDCode`,
  `TauCeti.overLinkingNumber_virtualHopfLinkPDCode_swap`: the over-linking numbers of the two
  components of the virtual Hopf link are `1` and `0`.

## References

* M. Goussarov, M. Polyak and O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045–1068, Section 1.7.
-/

public section

namespace TauCeti

open Equiv OrientedPDCode PDCode

/-! ### The positive Hopf link -/

/-- The four arcs of the positive Hopf link, on crossing-slot pairs. The first component runs
through the slots `0` and `2` of both crossings and the second through the slots `1` and `3`. -/
def positiveHopfLinkArcPair : PerfectMatching (Fin 2 × Fin 4) :=
  PerfectMatching.mk
    (swap (0, 2) (1, 0) * swap (1, 2) (0, 0) * swap (0, 3) (1, 3) * swap (1, 1) (0, 1))
    (by decide) (by decide)

/-- The arc partner prescribed by `positiveHopfLinkArcPair`. -/
@[simp] theorem positiveHopfLinkArcPair_val (p : Fin 2 × Fin 4) :
    positiveHopfLinkArcPair.val p =
      ((swap (0, 2) (1, 0) * swap (1, 2) (0, 0) * swap (0, 3) (1, 3) *
        swap (1, 1) (0, 1)) : Equiv.Perm (Fin 2 × Fin 4)) p := by
  rw [positiveHopfLinkArcPair, PerfectMatching.val_mk]

/-- The crossing slots of the positive Hopf link at which the strands leave the crossing. -/
def positiveHopfLinkOutgoing (p : Fin 2 × Fin 4) : Bool :=
  decide (p = (0, 2) ∨ p = (0, 3) ∨ p = (1, 1) ∨ p = (1, 2))

/-- The defining equation for the outgoing crossing slots of the positive Hopf link. -/
@[simp] theorem positiveHopfLinkOutgoing_apply (p : Fin 2 × Fin 4) :
    positiveHopfLinkOutgoing p =
      decide (p = (0, 2) ∨ p = (0, 3) ∨ p = (1, 1) ∨ p = (1, 2)) :=
  (rfl)

private theorem positiveHopfLinkOutgoing_arcPair (p : Fin 2 × Fin 4) :
    positiveHopfLinkOutgoing (positiveHopfLinkArcPair.val p) = !positiveHopfLinkOutgoing p := by
  rw [positiveHopfLinkArcPair, PerfectMatching.val_mk]
  revert p
  decide

/-- A two-crossing oriented PD-code of the positive Hopf link: two round circles, both oriented
counterclockwise and overlapping in a lens, with the first circle over at the upper crossing `0`
and the second circle over at the lower crossing `1`. Both crossings are positive. -/
def positiveHopfLinkPDCode : OrientedPDCode 2 where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv 2) positiveHopfLinkArcPair
  crossinglessComponentCount := 0
  overPair := ![false, true]
  orientation h := positiveHopfLinkOutgoing ((crossingSlotEquiv 2).symm h)
  orientation_edgePair h := by
    obtain ⟨p, rfl⟩ := (crossingSlotEquiv 2).surjective h
    rw [PerfectMatching.congr_val_apply_apply, symm_apply_apply, symm_apply_apply]
    exact positiveHopfLinkOutgoing_arcPair p
  orientation_oppositeCrossingSlot i slot := by
    simp only [Perm.one_apply, symm_apply_apply, oppositeCrossingSlot_apply]
    revert i slot
    decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- The positive Hopf link code has no crossing-free components. -/
@[simp] theorem positiveHopfLinkPDCode_crossinglessComponentCount :
    positiveHopfLinkPDCode.crossinglessComponentCount = 0 := (rfl)

/-- The positive Hopf link code has no crossing-free component orientations. -/
@[simp] theorem positiveHopfLinkPDCode_crossinglessComponents :
    positiveHopfLinkPDCode.crossinglessComponents = 0 := (rfl)

/-- The half-edges of the positive Hopf link code are numbered by their crossing slots. -/
theorem positiveHopfLinkPDCode_crossing (i : Fin 2) (slot : Fin 4) :
    positiveHopfLinkPDCode.crossing i slot = crossingSlotEquiv 2 (i, slot) := by
  rw [crossing_apply]
  exact Perm.one_apply _

/-- The arc partner of a crossing slot is the partner prescribed by `positiveHopfLinkArcPair`. -/
theorem positiveHopfLinkPDCode_edgePair_apply (p : Fin 2 × Fin 4) :
    positiveHopfLinkPDCode.edgePair.val (crossingSlotEquiv 2 p) =
      crossingSlotEquiv 2 (positiveHopfLinkArcPair.val p) :=
  PerfectMatching.congr_val_apply_apply _ _ _

/-- A half-edge of the positive Hopf link code is outgoing exactly at the slots recorded by
`positiveHopfLinkOutgoing`. -/
theorem positiveHopfLinkPDCode_orientation_apply (p : Fin 2 × Fin 4) :
    positiveHopfLinkPDCode.orientation (crossingSlotEquiv 2 p) = positiveHopfLinkOutgoing p :=
  congrArg positiveHopfLinkOutgoing ((crossingSlotEquiv 2).symm_apply_apply p)

/-- The over-strand choices of the positive Hopf link code. -/
@[simp]
theorem positiveHopfLinkPDCode_overPair : positiveHopfLinkPDCode.overPair = ![false, true] :=
  (rfl)

/-- Both crossings of the positive Hopf link are positive. -/
@[simp]
theorem positiveHopfLinkPDCode_crossingSign (i : Fin 2) :
    positiveHopfLinkPDCode.crossingSign i = 1 := by
  rw [crossingSign_eq_one_iff, positiveHopfLinkPDCode_crossing, positiveHopfLinkPDCode_crossing,
    positiveHopfLinkPDCode_orientation_apply, positiveHopfLinkPDCode_orientation_apply,
    positiveHopfLinkPDCode_overPair]
  revert i
  decide

/-- The parity of the crossing slot of a half-edge of a code with `n` crossings. -/
private def slotParity {n : ℕ} (h : Fin (4 * n)) : Bool :=
  decide (((crossingSlotEquiv n).symm h).2.val % 2 = 0)

private theorem slotParity_crossingSlotEquiv {n : ℕ} (p : Fin n × Fin 4) :
    slotParity (crossingSlotEquiv n p) = decide (p.2.val % 2 = 0) := by
  rw [slotParity, symm_apply_apply]

/-- Passing straight through a crossing of a code whose half-edges are numbered by their slots
keeps the slot parity. -/
private theorem slotParity_crossingTurn {n : ℕ} (D : OrientedPDCode n)
    (hD : ∀ i slot, D.crossing i slot = crossingSlotEquiv n (i, slot)) (h : Fin (4 * n)) :
    slotParity (D.crossingTurn h) = slotParity h := by
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv n).surjective h
  have hturn := D.crossingTurn_crossing i slot
  rw [← crossing_apply, hD, hD] at hturn
  rw [hturn, slotParity_crossingSlotEquiv, slotParity_crossingSlotEquiv,
    oppositeCrossingSlot_apply]
  exact (by decide : ∀ s : Fin 4, decide ((s + 2).val % 2 = 0) = decide (s.val % 2 = 0)) slot

private theorem slotParity_positiveHopfLinkPDCode_edgePair (h : Fin (4 * 2)) :
    slotParity (positiveHopfLinkPDCode.edgePair.val h) = slotParity h := by
  obtain ⟨p, rfl⟩ := (crossingSlotEquiv 2).surjective h
  rw [positiveHopfLinkPDCode_edgePair_apply, slotParity_crossingSlotEquiv,
    slotParity_crossingSlotEquiv, positiveHopfLinkArcPair, PerfectMatching.val_mk]
  revert p
  decide

private theorem overComponent_ne_underComponent_of_slotParity {n : ℕ}
    (D : OrientedPDCode n)
    (hD : ∀ i slot, D.crossing i slot = crossingSlotEquiv n (i, slot))
    (hedge : ∀ h, slotParity (D.edgePair.val h) = slotParity h) (i : Fin n) :
    D.overComponent i ≠ D.underComponent i := by
  -- Slot parity descends to components because both crossing turns and arcs preserve it.
  rw [overComponent_def, underComponent_def, hD, hD]
  intro h
  have h' := congrArg (D.liftCrossingComponent slotParity
    (slotParity_crossingTurn D hD) hedge) (Sum.inl_injective h)
  rw [liftCrossingComponent_crossingComponentOfHalfEdge,
    liftCrossingComponent_crossingComponentOfHalfEdge, slotParity_crossingSlotEquiv,
    slotParity_crossingSlotEquiv] at h'
  cases hpair : D.overPair i <;> simp [hpair] at h'

/-- The two strands at the upper crossing of the positive Hopf link belong to different
components. -/
theorem positiveHopfLinkPDCode_overComponent_zero_ne :
    positiveHopfLinkPDCode.overComponent 0 ≠ positiveHopfLinkPDCode.underComponent 0 :=
  overComponent_ne_underComponent_of_slotParity positiveHopfLinkPDCode
    positiveHopfLinkPDCode_crossing slotParity_positiveHopfLinkPDCode_edgePair 0

/-- The over-strand at the lower crossing of the positive Hopf link is the under-strand at the
upper one: they are joined by an arc. -/
theorem positiveHopfLinkPDCode_overComponent_one :
    positiveHopfLinkPDCode.overComponent 1 = positiveHopfLinkPDCode.underComponent 0 := by
  have h : crossingSlotEquiv 2 (1, 1) =
      positiveHopfLinkPDCode.edgePair.val (crossingSlotEquiv 2 (0, 1)) := by
    rw [positiveHopfLinkPDCode_edgePair_apply, positiveHopfLinkArcPair, PerfectMatching.val_mk,
      EmbeddingLike.apply_eq_iff_eq]
    decide
  rw [overComponent_def, underComponent_def, positiveHopfLinkPDCode_crossing,
    positiveHopfLinkPDCode_crossing, positiveHopfLinkPDCode_overPair]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
  rw [h, crossingComponentOfHalfEdge_edgePair]

/-- The under-strand at the lower crossing of the positive Hopf link is the over-strand at the
upper one: they are joined by an arc after passing straight through the upper crossing. -/
theorem positiveHopfLinkPDCode_underComponent_one :
    positiveHopfLinkPDCode.underComponent 1 = positiveHopfLinkPDCode.overComponent 0 := by
  have h : crossingSlotEquiv 2 (1, 0) = positiveHopfLinkPDCode.edgePair.val
      (positiveHopfLinkPDCode.crossingTurn (crossingSlotEquiv 2 (0, 0))) := by
    have hturn := positiveHopfLinkPDCode.crossingTurn_crossing 0 0
    rw [← crossing_apply, positiveHopfLinkPDCode_crossing, positiveHopfLinkPDCode_crossing]
      at hturn
    rw [hturn, positiveHopfLinkPDCode_edgePair_apply, oppositeCrossingSlot_apply,
      positiveHopfLinkArcPair, PerfectMatching.val_mk, EmbeddingLike.apply_eq_iff_eq]
    decide
  rw [overComponent_def, underComponent_def, positiveHopfLinkPDCode_crossing,
    positiveHopfLinkPDCode_crossing, positiveHopfLinkPDCode_overPair]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
  rw [h, crossingComponentOfHalfEdge_edgePair, crossingComponentOfHalfEdge_crossingTurn]

/-- **The positive Hopf link has over-linking number `1`**: the component of the over-strand at
the upper crossing passes over the other component exactly there, positively. -/
theorem overLinkingNumber_positiveHopfLinkPDCode :
    positiveHopfLinkPDCode.overLinkingNumber (positiveHopfLinkPDCode.overComponent 0)
      (positiveHopfLinkPDCode.underComponent 0) = 1 := by
  classical
  rw [overLinkingNumber_def, Finset.sum_filter, Fin.sum_univ_two]
  simp [positiveHopfLinkPDCode_overComponent_one, positiveHopfLinkPDCode_underComponent_one,
    positiveHopfLinkPDCode_overComponent_zero_ne.symm, positiveHopfLinkPDCode_crossingSign]

/-- In the positive Hopf link the second component passes over the first exactly at the lower
crossing, positively, so here the over-linking numbers in both orders are `1`. -/
theorem overLinkingNumber_positiveHopfLinkPDCode_swap :
    positiveHopfLinkPDCode.overLinkingNumber (positiveHopfLinkPDCode.underComponent 0)
      (positiveHopfLinkPDCode.overComponent 0) = 1 := by
  classical
  rw [overLinkingNumber_def, Finset.sum_filter, Fin.sum_univ_two]
  simp [positiveHopfLinkPDCode_overComponent_one, positiveHopfLinkPDCode_underComponent_one,
    positiveHopfLinkPDCode_overComponent_zero_ne, positiveHopfLinkPDCode_crossingSign]

/-! ### The virtual Hopf link -/

/-- The two arcs of the virtual Hopf link, each joining a pair of opposite slots. -/
def virtualHopfLinkArcPair : PerfectMatching (Fin 1 × Fin 4) :=
  PerfectMatching.mk (swap (0, 0) (0, 2) * swap (0, 1) (0, 3)) (by decide) (by decide)

/-- The arc partner prescribed by `virtualHopfLinkArcPair`. -/
@[simp] theorem virtualHopfLinkArcPair_val (p : Fin 1 × Fin 4) :
    virtualHopfLinkArcPair.val p =
      ((swap (0, 0) (0, 2) * swap (0, 1) (0, 3)) : Equiv.Perm (Fin 1 × Fin 4)) p := by
  rw [virtualHopfLinkArcPair, PerfectMatching.val_mk]

/-- The crossing slots of the virtual Hopf link at which the strands leave the crossing. -/
def virtualHopfLinkOutgoing (p : Fin 1 × Fin 4) : Bool :=
  decide (p.2 = 1 ∨ p.2 = 2)

/-- The defining equation for the outgoing crossing slots of the virtual Hopf link. -/
@[simp] theorem virtualHopfLinkOutgoing_apply (p : Fin 1 × Fin 4) :
    virtualHopfLinkOutgoing p = decide (p.2 = 1 ∨ p.2 = 2) := (rfl)

private theorem virtualHopfLinkOutgoing_arcPair (p : Fin 1 × Fin 4) :
    virtualHopfLinkOutgoing (virtualHopfLinkArcPair.val p) = !virtualHopfLinkOutgoing p := by
  rw [virtualHopfLinkArcPair, PerfectMatching.val_mk]
  revert p
  decide

/-- The virtual Hopf link: one crossing whose two arcs join opposite slots, so that its two
strands close up into two circles meeting only there. The strand through slots `1` and `3` is
over and the crossing is positive. -/
def virtualHopfLinkPDCode : OrientedPDCode 1 where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv 1) virtualHopfLinkArcPair
  crossinglessComponentCount := 0
  overPair _ := true
  orientation h := virtualHopfLinkOutgoing ((crossingSlotEquiv 1).symm h)
  orientation_edgePair h := by
    obtain ⟨p, rfl⟩ := (crossingSlotEquiv 1).surjective h
    rw [PerfectMatching.congr_val_apply_apply, symm_apply_apply, symm_apply_apply]
    exact virtualHopfLinkOutgoing_arcPair p
  orientation_oppositeCrossingSlot i slot := by
    simp only [Perm.one_apply, symm_apply_apply, oppositeCrossingSlot_apply]
    revert i slot
    decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- The virtual Hopf link code has no crossing-free components. -/
@[simp] theorem virtualHopfLinkPDCode_crossinglessComponentCount :
    virtualHopfLinkPDCode.crossinglessComponentCount = 0 := (rfl)

/-- The virtual Hopf link code has no crossing-free component orientations. -/
@[simp] theorem virtualHopfLinkPDCode_crossinglessComponents :
    virtualHopfLinkPDCode.crossinglessComponents = 0 := (rfl)

/-- The half-edges of the virtual Hopf link code are numbered by their crossing slots. -/
theorem virtualHopfLinkPDCode_crossing (i : Fin 1) (slot : Fin 4) :
    virtualHopfLinkPDCode.crossing i slot = crossingSlotEquiv 1 (i, slot) := by
  rw [crossing_apply]
  exact Perm.one_apply _

/-- The arc partner of a crossing slot is the partner prescribed by `virtualHopfLinkArcPair`. -/
theorem virtualHopfLinkPDCode_edgePair_apply (p : Fin 1 × Fin 4) :
    virtualHopfLinkPDCode.edgePair.val (crossingSlotEquiv 1 p) =
      crossingSlotEquiv 1 (virtualHopfLinkArcPair.val p) :=
  PerfectMatching.congr_val_apply_apply _ _ _

/-- A half-edge of the virtual Hopf link code is outgoing exactly at the slots recorded by
`virtualHopfLinkOutgoing`. -/
theorem virtualHopfLinkPDCode_orientation_apply (p : Fin 1 × Fin 4) :
    virtualHopfLinkPDCode.orientation (crossingSlotEquiv 1 p) = virtualHopfLinkOutgoing p :=
  congrArg virtualHopfLinkOutgoing ((crossingSlotEquiv 1).symm_apply_apply p)

/-- The strand through slots `1` and `3` is over at the crossing of the virtual Hopf link. -/
@[simp]
theorem virtualHopfLinkPDCode_overPair (i : Fin 1) : virtualHopfLinkPDCode.overPair i = true :=
  (rfl)

/-- The crossing of the virtual Hopf link is positive. -/
@[simp]
theorem virtualHopfLinkPDCode_crossingSign (i : Fin 1) :
    virtualHopfLinkPDCode.crossingSign i = 1 := by
  rw [crossingSign_eq_one_iff, virtualHopfLinkPDCode_crossing, virtualHopfLinkPDCode_crossing,
    virtualHopfLinkPDCode_orientation_apply, virtualHopfLinkPDCode_orientation_apply,
    virtualHopfLinkPDCode_overPair]
  revert i
  decide

private theorem slotParity_virtualHopfLinkPDCode_edgePair (h : Fin (4 * 1)) :
    slotParity (virtualHopfLinkPDCode.edgePair.val h) = slotParity h := by
  obtain ⟨p, rfl⟩ := (crossingSlotEquiv 1).surjective h
  rw [virtualHopfLinkPDCode_edgePair_apply, slotParity_crossingSlotEquiv,
    slotParity_crossingSlotEquiv, virtualHopfLinkArcPair, PerfectMatching.val_mk]
  revert p
  decide

/-- The two strands at the crossing of the virtual Hopf link belong to different components. -/
theorem virtualHopfLinkPDCode_overComponent_ne :
    virtualHopfLinkPDCode.overComponent 0 ≠ virtualHopfLinkPDCode.underComponent 0 :=
  overComponent_ne_underComponent_of_slotParity virtualHopfLinkPDCode
    virtualHopfLinkPDCode_crossing slotParity_virtualHopfLinkPDCode_edgePair 0

/-- The over-strand component of the virtual Hopf link has over-linking number `1` with the
other component. -/
theorem overLinkingNumber_virtualHopfLinkPDCode :
    virtualHopfLinkPDCode.overLinkingNumber (virtualHopfLinkPDCode.overComponent 0)
      (virtualHopfLinkPDCode.underComponent 0) = 1 := by
  classical
  rw [overLinkingNumber_def, Finset.sum_filter, Fin.sum_univ_one]
  simp [virtualHopfLinkPDCode_crossingSign]

/-- **The over-linking number of a non-planar code can depend on the order of the components**:
in the virtual Hopf link the under-strand component never passes over the other one, so its
over-linking number with it is `0`, while `overLinkingNumber_virtualHopfLinkPDCode` gives `1` in
the other order. -/
theorem overLinkingNumber_virtualHopfLinkPDCode_swap :
    virtualHopfLinkPDCode.overLinkingNumber (virtualHopfLinkPDCode.underComponent 0)
      (virtualHopfLinkPDCode.overComponent 0) = 0 := by
  classical
  rw [overLinkingNumber_def, Finset.sum_filter, Fin.sum_univ_one]
  simp [virtualHopfLinkPDCode_overComponent_ne.symm]

end TauCeti
