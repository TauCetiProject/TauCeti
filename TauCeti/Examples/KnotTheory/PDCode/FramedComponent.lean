/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Circle
public import TauCeti.KnotTheory.PDCode.Oriented.FramedComponent

/-!
# Examples: framing coefficients of PD-code components

These examples check both summands of the component carrier. A zero-crossing unlink has two
distinct labels carrying the same orientation-framing pair, while the one-crossing positive kink
checks the Seifert-relative coefficient and its signs under mirroring and orientation reversal.
-/

public section

namespace TauCeti.Examples.FramedComponent

open TauCeti

noncomputable section

/-- A zero-crossing framed unlink built directly from its multiset of orientation-framing pairs. -/
def framedUnlink (framings : Multiset (Bool × ℤ)) : FramedOrientedPDCode 0 where
  toOrientedPDCode := OrientedPDCode.unlink (framings.map Prod.fst)
  framing := fun h ↦ h.elim0
  framing_edgePair h := h.elim0
  framing_oppositeCrossingSlot i := i.elim0
  crossinglessFramings := framings
  map_fst_crossinglessFramings :=
    (OrientedPDCode.crossinglessComponents_unlink (framings.map Prod.fst)).symm

/-- The number of crossing-free components is the number of supplied framing pairs. -/
@[simp]
theorem crossinglessComponentCount_framedUnlink (framings : Multiset (Bool × ℤ)) :
    (framedUnlink framings).crossinglessComponentCount = framings.card := by
  change (OrientedPDCode.unlink (framings.map Prod.fst)).crossinglessComponentCount = framings.card
  rw [← (OrientedPDCode.unlink (framings.map Prod.fst)).card_crossinglessComponents]
  simp

/-- Two distinct crossing-free circles carrying the same orientation and coefficient. -/
def repeatedPairUnlink : FramedOrientedPDCode 0 :=
  framedUnlink {(true, 7), (true, 7)}

/-- The two repeated entries are labelled separately without choosing an order between values. -/
def repeatedPairLabeling : repeatedPairUnlink.FramedCrossinglessLabeling :=
  ⟨Function.const _ (true, 7), by
    rw [Multiset.map_const]
    change Multiset.replicate _ (true, 7) = {(true, 7), (true, 7)}
    rw [show (Finset.univ : Finset
      (Fin repeatedPairUnlink.crossinglessComponentCount)).val.card = 2 by
        simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin]
        change (framedUnlink {(true, 7), (true, 7)}).crossinglessComponentCount = 2
        simp]
    rfl⟩

/-- Both numerical labels evaluate to the repeated framing coefficient. -/
example (i : Fin repeatedPairUnlink.crossinglessComponentCount) :
    repeatedPairUnlink.componentFraming repeatedPairLabeling (.inr i) = 7 := by
  rw [FramedOrientedPDCode.componentFraming_inr]
  rfl

/-- Multiplicity is retained even though the two orientation-framing values coincide. -/
example : Function.occCount repeatedPairLabeling.val (true, 7) = 2 := by
  rw [FramedOrientedPDCode.FramedCrossinglessLabeling.occCount_val]
  simp [repeatedPairUnlink, framedUnlink]

/-- The positive one-crossing kink with constant Seifert-relative framing coefficient `3`. -/
def framedPositiveKink : FramedOrientedPDCode 1 where
  toOrientedPDCode := OrientedPDCode.positiveKink
  framing := fun _ ↦ 3
  framing_edgePair _ := rfl
  framing_oppositeCrossingSlot _ _ := rfl
  crossinglessFramings := 0
  map_fst_crossinglessFramings := by simp

/-- The kink has no crossing-free circle, so its unique labelling contains no extra choice. -/
def framedPositiveKinkLabeling : framedPositiveKink.FramedCrossinglessLabeling :=
  Classical.choice inferInstance

/-- On the crossing-bearing unknot, the component coefficient is the chosen integer `3`. -/
example (h : Fin 4) :
    framedPositiveKink.componentFraming framedPositiveKinkLabeling
        (.inl (framedPositiveKink.toOrientedPDCode.crossingComponentOfHalfEdge h)) = 3 := by
  rw [FramedOrientedPDCode.componentFraming_inl_crossingComponentOfHalfEdge]
  rfl

/-- Mirroring negates the kink's Seifert-relative coefficient. -/
example (h : Fin 4) :
    framedPositiveKink.mirror.componentFraming framedPositiveKinkLabeling.mirror
        (framedPositiveKink.mirrorComponentEquiv
          (.inl (framedPositiveKink.toOrientedPDCode.crossingComponentOfHalfEdge h))) = -3 := by
  rw [FramedOrientedPDCode.componentFraming_mirror,
    FramedOrientedPDCode.componentFraming_inl_crossingComponentOfHalfEdge]
  rfl

/-- Reversing the kink's orientation preserves its Seifert-relative coefficient. -/
example (h : Fin 4) :
    framedPositiveKink.reverse.componentFraming framedPositiveKinkLabeling.reverse
        (framedPositiveKink.reverseComponentEquiv
          (.inl (framedPositiveKink.toOrientedPDCode.crossingComponentOfHalfEdge h))) = 3 := by
  rw [FramedOrientedPDCode.componentFraming_reverse,
    FramedOrientedPDCode.componentFraming_inl_crossingComponentOfHalfEdge]
  rfl

end

end TauCeti.Examples.FramedComponent
