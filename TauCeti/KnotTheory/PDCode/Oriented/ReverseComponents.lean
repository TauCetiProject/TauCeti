/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Oriented.Component
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Planar

/-!
# Reversing chosen components of an oriented PD-code

`TauCeti.OrientedPDCode.reverse` reverses the orientation of every component at once. This file
reverses only the crossing-bearing components selected by a predicate
`S : D.CrossingComponent → Bool` (`TauCeti.OrientedPDCode.reverseComponents`), keeping the
underlying unoriented code and the orientations of the other components. The crossing-free
circles keep their orientations as well: they meet no crossing, so their orientations affect no
crossing sign.

At a crossing whose two strands are both reversed, or both kept, the sign does not change. At a
crossing where exactly one of the two strands is reversed, which is a crossing between a selected
and an unselected component, the sign changes
(`TauCeti.OrientedPDCode.crossingSign_reverseComponents`). The writhe therefore drops by twice the
sum of the signs of these crossings (`TauCeti.OrientedPDCode.writhe_reverseComponents`).

For a planar code this gives a parity statement in the spirit of the Jordan curve theorem.
Two oriented codes on the same planar code have the same number of negative crossings modulo `2`
(`TauCeti.OrientedPDCode.negativeCrossingCount_mod_two_congr_toPDCode`). Together with the
positive/negative crossing-count formulas, this says that any two orientations of the same
planar PD-code have writhes congruent modulo `4`
(`TauCeti.OrientedPDCode.four_dvd_writhe_sub_of_toPDCode_eq`). In particular, reversal changes the
writhe by a multiple of `4` (`TauCeti.OrientedPDCode.four_dvd_writhe_reverseComponents_sub`). The
writhe formula then makes the signed mixed-crossing count even
(`TauCeti.OrientedPDCode.even_sum_crossingSign_apply_crossingComponentOfHalfEdge_ne`). As every
sign is `1` or `-1`, Mathlib's finite-sum parity lemma makes the number of mixed crossings even as
well (`TauCeti.OrientedPDCode.even_card_apply_crossingComponentOfHalfEdge_ne`). Selecting a single
component, it crosses the rest of the diagram an even number of times.

Without planarity both statements fail. In the one-crossing code whose two arcs join opposite
slots, two circles meeting in a single crossing, one component crosses the other exactly once
(`TauCeti.OrientedPDCode.exists_not_even_card_apply_crossingComponentOfHalfEdge_ne`). PD-codes
need not be planar, so they include such virtual links in the sense of Goussarov, Polyak and
Viro.

## Main definitions

* `TauCeti.OrientedPDCode.reverseComponents`: reverse the selected crossing-bearing components.
* `TauCeti.OrientedPDCode.reverseComponentsCrossingComponentEquiv`: transport crossing-bearing
  components through reversal.
* `TauCeti.OrientedPDCode.reverseComponentsComponentEquiv`: transport all labelled components
  through reversal.

## Main results

* `TauCeti.OrientedPDCode.crossingSign_reverseComponents`: a crossing changes sign exactly when
  one of its two strands is reversed.
* `TauCeti.OrientedPDCode.writhe_reverseComponents`: the resulting change of the writhe.
* `TauCeti.OrientedPDCode.reverseComponents_reverseComponents`: successive selectors compose by
  pointwise exclusive-or; reversing the same components twice is the identity.
* `TauCeti.OrientedPDCode.sum_crossingSign_reverseComponents_apply_crossingComponentOfHalfEdge_ne`:
  reversal negates the signed mixed-crossing count.
* `TauCeti.OrientedPDCode.even_card_apply_crossingComponentOfHalfEdge_ne`: in a planar code, the
  number of crossings between selected and unselected components is even.
* `TauCeti.OrientedPDCode.even_sum_crossingSign_apply_crossingComponentOfHalfEdge_ne`: in a planar
  code, the sum of the signs of these crossings is even.
* `TauCeti.OrientedPDCode.four_dvd_writhe_reverseComponents_sub`: in a planar code, reversing
  components changes the writhe by a multiple of `4`.
* `TauCeti.OrientedPDCode.exists_not_even_card_apply_crossingComponentOfHalfEdge_ne`: the parity
  fails for codes that are not planar.

## References

* M. Goussarov, M. Polyak and O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045–1068, Sections 1.5 and 1.7 (virtual links).
-/

public section

noncomputable section

namespace TauCeti.OrientedPDCode

open Equiv Finset PDCode

variable {n : ℕ}

/-- Reverse the orientation of the crossing-bearing components selected by `S`, keeping the
underlying code, the other components and the crossing-free circles. -/
def reverseComponents (D : OrientedPDCode n) (S : D.CrossingComponent → Bool) :
    OrientedPDCode n where
  toPDCode := D.toPDCode
  orientation h := (D.orientation h).xor (S (D.crossingComponentOfHalfEdge h))
  orientation_edgePair h := by simp
  orientation_oppositeCrossingSlot i slot := by
    have hturn := D.crossingComponentOfHalfEdge_crossingTurn
      (D.halfEdge (crossingSlotEquiv n (i, slot)))
    rw [PDCode.crossingTurn_crossing, crossing_apply] at hturn
    rw [hturn, D.orientation_oppositeCrossingSlot, Bool.not_xor]
  crossinglessComponents := D.crossinglessComponents
  card_crossinglessComponents := D.card_crossinglessComponents

variable (D : OrientedPDCode n) (S : D.CrossingComponent → Bool)

/-- Reversing components does not change the underlying unoriented code. -/
@[simp] theorem reverseComponents_toPDCode : (D.reverseComponents S).toPDCode = D.toPDCode :=
  (rfl)

/-- The direction at a half-edge is reversed exactly when its component is selected. -/
@[simp] theorem reverseComponents_orientation (h : Fin (4 * n)) :
    (D.reverseComponents S).orientation h =
      (D.orientation h).xor (S (D.crossingComponentOfHalfEdge h)) := (rfl)

/-- Reversing crossing-bearing components keeps the orientations of the crossing-free circles. -/
@[simp] theorem reverseComponents_crossinglessComponents :
    (D.reverseComponents S).crossinglessComponents = D.crossinglessComponents := (rfl)

/-- Reversing orientations preserves crossing-bearing components, with the component of each
half-edge transported to the component of the same half-edge. -/
def reverseComponentsCrossingComponentEquiv :
    D.CrossingComponent ≃ (D.reverseComponents S).CrossingComponent where
  toFun := D.liftCrossingComponent
    (D.reverseComponents S).crossingComponentOfHalfEdge
    (fun h ↦ by
      simpa using (D.reverseComponents S).crossingComponentOfHalfEdge_crossingTurn h)
    (fun h ↦ by
      simpa using (D.reverseComponents S).crossingComponentOfHalfEdge_edgePair h)
  invFun := (D.reverseComponents S).liftCrossingComponent D.crossingComponentOfHalfEdge
    (fun h ↦ by simp)
    (fun h ↦ by simp)
  left_inv c := by
    obtain ⟨h, rfl⟩ := Quotient.mk_surjective c
    simp only [liftCrossingComponent_mk, liftCrossingComponent_crossingComponentOfHalfEdge,
      crossingComponentOfHalfEdge_of_outgoing D h h.property]
  right_inv c := by
    obtain ⟨h, rfl⟩ := Quotient.mk_surjective c
    simp only [liftCrossingComponent_mk, liftCrossingComponent_crossingComponentOfHalfEdge,
      crossingComponentOfHalfEdge_of_outgoing (D.reverseComponents S) h h.property]

/-- Component transport through reversal sends each half-edge's component to the component of
the same half-edge. -/
@[simp] theorem reverseComponentsCrossingComponentEquiv_crossingComponentOfHalfEdge
    (h : Fin (4 * n)) :
    D.reverseComponentsCrossingComponentEquiv S (D.crossingComponentOfHalfEdge h) =
      (D.reverseComponents S).crossingComponentOfHalfEdge h := by
  simp [reverseComponentsCrossingComponentEquiv]

/-- Inverse component transport through reversal sends each half-edge's component back to the
component of the same half-edge. -/
@[simp] theorem reverseComponentsCrossingComponentEquiv_symm_crossingComponentOfHalfEdge
    (h : Fin (4 * n)) :
    (D.reverseComponentsCrossingComponentEquiv S).symm
        ((D.reverseComponents S).crossingComponentOfHalfEdge h) =
      D.crossingComponentOfHalfEdge h := by
  apply (D.reverseComponentsCrossingComponentEquiv S).injective
  simp

/-- Reversing orientations preserves labelled components: crossing-bearing components move along
`TauCeti.OrientedPDCode.reverseComponentsCrossingComponentEquiv`, and every crossing-free label is
kept. -/
def reverseComponentsComponentEquiv : D.Component ≃ (D.reverseComponents S).Component :=
  (D.reverseComponentsCrossingComponentEquiv S).sumCongr (finCongr (by simp))

/-- Component transport through reversal acts on crossing-bearing components by
`TauCeti.OrientedPDCode.reverseComponentsCrossingComponentEquiv`. -/
@[simp] theorem reverseComponentsComponentEquiv_inl (c : D.CrossingComponent) :
    D.reverseComponentsComponentEquiv S (.inl c) =
      .inl (D.reverseComponentsCrossingComponentEquiv S c) := (rfl)

/-- Component transport through reversal keeps every crossing-free label. -/
@[simp] theorem reverseComponentsComponentEquiv_inr (j : Fin D.crossinglessComponentCount) :
    D.reverseComponentsComponentEquiv S (.inr j) = .inr (Fin.cast (by simp) j) := (rfl)

/-- Undoing component transport through reversal acts on crossing-bearing components by the
inverse of `TauCeti.OrientedPDCode.reverseComponentsCrossingComponentEquiv`. -/
@[simp] theorem reverseComponentsComponentEquiv_symm_inl
    (c : (D.reverseComponents S).CrossingComponent) :
    (D.reverseComponentsComponentEquiv S).symm (.inl c) =
      .inl ((D.reverseComponentsCrossingComponentEquiv S).symm c) := (rfl)

/-- Undoing component transport through reversal keeps every crossing-free label. -/
@[simp] theorem reverseComponentsComponentEquiv_symm_inr
    (j : Fin (D.reverseComponents S).crossinglessComponentCount) :
    (D.reverseComponentsComponentEquiv S).symm (.inr j) = .inr (Fin.cast (by simp) j) := (rfl)

/-- Component transport through reversal sends the component of an outgoing half-edge to the
component of the same half-edge, which may be incoming after reversal. -/
@[simp] theorem reverseComponentsComponentEquiv_componentOfOutgoing
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.reverseComponentsComponentEquiv S (D.componentOfOutgoing h) =
      .inl ((D.reverseComponents S).crossingComponentOfHalfEdge h) := by
  rw [← inl_crossingComponentOfHalfEdge, reverseComponentsComponentEquiv_inl,
    reverseComponentsCrossingComponentEquiv_crossingComponentOfHalfEdge]

/-- Undoing component transport through reversal sends the component of an outgoing half-edge
to the component of the same half-edge, which may be incoming before reversal. -/
@[simp] theorem reverseComponentsComponentEquiv_symm_componentOfOutgoing
    (h : {h : Fin (4 * n) // (D.reverseComponents S).orientation h = true}) :
    (D.reverseComponentsComponentEquiv S).symm ((D.reverseComponents S).componentOfOutgoing h) =
      .inl (D.crossingComponentOfHalfEdge h) := by
  rw [← inl_crossingComponentOfHalfEdge, reverseComponentsComponentEquiv_symm_inl,
    reverseComponentsCrossingComponentEquiv_symm_crossingComponentOfHalfEdge]

/-- Selecting no component changes nothing. -/
@[simp] theorem reverseComponents_false : D.reverseComponents (fun _ ↦ false) = D := by
  ext <;> simp

/-- Reversing by `S`, then by the transported selector `T`, reverses the components selected by
the pointwise exclusive-or of `S` and `T`. -/
theorem reverseComponents_reverseComponents (T : D.CrossingComponent → Bool) :
    (D.reverseComponents S).reverseComponents
        (fun c ↦ T ((D.reverseComponentsCrossingComponentEquiv S).symm c)) =
      D.reverseComponents (fun c ↦ (S c).xor (T c)) := by
  ext <;> simp

/-- Reversing the same crossing-bearing components twice returns the original oriented code. -/
@[simp] theorem reverseComponents_reverseComponents_same :
    (D.reverseComponents S).reverseComponents
        (fun c ↦ S ((D.reverseComponentsCrossingComponentEquiv S).symm c)) = D := by
  rw [reverseComponents_reverseComponents]
  simp

/-- Selecting every component reverses the direction at every half-edge, as
`TauCeti.OrientedPDCode.reverse` does. -/
theorem reverseComponents_true_orientation :
    (D.reverseComponents fun _ ↦ true).orientation = D.reverse.orientation := by
  ext h
  simp

/-- **Reversing components changes the signs of the mixed crossings.** A crossing keeps its sign
when both of its strands are reversed or both are kept, and changes sign when exactly one of them
is reversed. The strands at slots `0` and `1` are the two different strands at the crossing. -/
@[simp]
theorem crossingSign_reverseComponents (i : Fin n) :
    (D.reverseComponents S).crossingSign i =
      if S (D.crossingComponentOfHalfEdge (D.crossing i 0)) =
          S (D.crossingComponentOfHalfEdge (D.crossing i 1)) then
        D.crossingSign i
      else -D.crossingSign i := by
  simp only [crossingSign_def, reverseComponents_orientation, reverseComponents_toPDCode]
  cases D.orientation (D.crossing i 0) <;> cases D.orientation (D.crossing i 1) <;>
    cases S (D.crossingComponentOfHalfEdge (D.crossing i 0)) <;>
    cases S (D.crossingComponentOfHalfEdge (D.crossing i 1)) <;>
    cases D.overPair i <;> simp

/-- **Reversing components changes the writhe by twice the mixed signs.** The writhe drops by
twice the sum of the signs of the crossings between selected and unselected components. -/
theorem writhe_reverseComponents :
    (D.reverseComponents S).writhe =
      D.writhe - 2 * ∑ i with S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
        S (D.crossingComponentOfHalfEdge (D.crossing i 1)), D.crossingSign i := by
  rw [writhe_def, writhe_def, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : S (D.crossingComponentOfHalfEdge (D.crossing i 0)) =
      S (D.crossingComponentOfHalfEdge (D.crossing i 1))
  · simp only [crossingSign_reverseComponents, h, ne_eq, not_true_eq_false, ↓reduceIte]
    ring
  · simp only [crossingSign_reverseComponents, h, ne_eq, not_false_eq_true, ↓reduceIte]
    ring

/-- **Reversing components negates the signed mixed-crossing count.** -/
theorem sum_crossingSign_reverseComponents_apply_crossingComponentOfHalfEdge_ne :
    (∑ i with S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
        S (D.crossingComponentOfHalfEdge (D.crossing i 1)),
      (D.reverseComponents S).crossingSign i) =
      -(∑ i with S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
        S (D.crossingComponentOfHalfEdge (D.crossing i 1)), D.crossingSign i) := by
  rw [sum_filter, sum_filter, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : S (D.crossingComponentOfHalfEdge (D.crossing i 0)) =
      S (D.crossingComponentOfHalfEdge (D.crossing i 1))
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, neg_zero]
  · simp only [crossingSign_reverseComponents, h, ne_eq, not_false_eq_true, ↓reduceIte]

/-- **Planar codes: reversing components changes the writhe by a multiple of `4`.** -/
theorem four_dvd_writhe_reverseComponents_sub (hD : D.toPDCode.IsPlanar) :
    (4 : ℤ) ∣ (D.reverseComponents S).writhe - D.writhe :=
  four_dvd_writhe_sub_of_toPDCode_eq hD (D.reverseComponents_toPDCode S).symm

/-- **Planar codes: the mixed signs have an even sum.** In a planar code, the sum of the signs of
the crossings between the selected components and the others is even, so half of it is an
integer. -/
theorem even_sum_crossingSign_apply_crossingComponentOfHalfEdge_ne (hD : D.toPDCode.IsPlanar) :
    Even (∑ i with S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
      S (D.crossingComponentOfHalfEdge (D.crossing i 1)), D.crossingSign i) := by
  obtain ⟨m, hm⟩ := D.four_dvd_writhe_reverseComponents_sub S hD
  rw [writhe_reverseComponents] at hm
  exact ⟨-m, by omega⟩

/-- A sum of crossing signs, each `1` or `-1`, has the parity of the number of its terms. -/
private theorem even_sum_crossingSign_sub_card (T : Finset (Fin n)) :
    Even (∑ i ∈ T, D.crossingSign i - #T) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.even_sum (fun i ↦ D.crossingSign i - 1) fun i _ ↦ by
    rcases D.crossingSign_eq_one_or_neg_one i with h | h <;> rw [h] <;> decide

/-- **Planar codes have an even number of mixed crossings.** In a planar code, the number of
crossings between the selected components and the others is even. In particular, selecting a
single component, it crosses the rest of the diagram an even number of times. -/
theorem even_card_apply_crossingComponentOfHalfEdge_ne (hD : D.toPDCode.IsPlanar) :
    Even #{i | S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
      S (D.crossingComponentOfHalfEdge (D.crossing i 1))} := by
  obtain ⟨m, hm⟩ := D.even_sum_crossingSign_sub_card
    {i | S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
      S (D.crossingComponentOfHalfEdge (D.crossing i 1))}
  obtain ⟨k, hk⟩ := D.even_sum_crossingSign_apply_crossingComponentOfHalfEdge_ne S hD
  rw [Nat.even_iff]
  rw [sum_filter] at hm hk
  omega

/-! ### Two circles meeting in a single crossing -/

/-- The two arcs of the one-crossing code of two circles, each joining a pair of opposite
slots. -/
private def twoCircleArc : PerfectMatching (Fin 1 × Fin 4) :=
  PerfectMatching.mk (swap (0, 0) (0, 2) * swap (0, 1) (0, 3)) (by decide) (by decide)

/-- The slots at which the strands of the two-circle code leave the crossing. -/
private def twoCircleOutgoing (p : Fin 1 × Fin 4) : Bool :=
  decide (p.2 = 1 ∨ p.2 = 2)

/-- The one-crossing oriented code whose two arcs join opposite slots: two circles meeting in a
single crossing, the code of `TauCeti.PDCode.exists_not_isPlanar`. -/
private def twoCircleCode : OrientedPDCode 1 where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv 1) twoCircleArc
  crossinglessComponentCount := 0
  overPair _ := true
  orientation h := twoCircleOutgoing ((crossingSlotEquiv 1).symm h)
  orientation_edgePair h := by
    obtain ⟨p, rfl⟩ := (crossingSlotEquiv 1).surjective h
    rw [PerfectMatching.congr_val_apply_apply, symm_apply_apply, symm_apply_apply]
    simp only [twoCircleArc, twoCircleOutgoing, PerfectMatching.val_mk]
    revert p
    decide
  orientation_oppositeCrossingSlot i slot := by
    simp only [Perm.one_apply, symm_apply_apply, oppositeCrossingSlot_apply, twoCircleOutgoing]
    revert i slot
    decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- The half-edges of the two-circle code are numbered by their crossing slots. -/
private theorem twoCircleCode_crossing (i : Fin 1) (slot : Fin 4) :
    twoCircleCode.crossing i slot = crossingSlotEquiv 1 (i, slot) := by
  rw [crossing_apply]
  exact Perm.one_apply _

/-- The parity of the slot of a half-edge of the two-circle code. -/
private def twoCircleParity (h : Fin (4 * 1)) : Bool :=
  decide (((crossingSlotEquiv 1).symm h).2.val % 2 = 0)

/-- Passing straight through the crossing keeps the slot parity. -/
private theorem twoCircleParity_crossingTurn (h : Fin (4 * 1)) :
    twoCircleParity (twoCircleCode.crossingTurn h) = twoCircleParity h := by
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv 1).surjective h
  have ht := twoCircleCode.crossingTurn_crossing i slot
  rw [← crossing_apply, twoCircleCode_crossing, twoCircleCode_crossing] at ht
  rw [ht]
  clear ht
  simp only [twoCircleParity, symm_apply_apply, oppositeCrossingSlot_apply]
  revert slot
  decide

/-- Both arcs join slots of the same parity. -/
private theorem twoCircleParity_edgePair (h : Fin (4 * 1)) :
    twoCircleParity (twoCircleCode.edgePair.val h) = twoCircleParity h := by
  obtain ⟨p, rfl⟩ := (crossingSlotEquiv 1).surjective h
  simp only [twoCircleCode, twoCircleParity, PerfectMatching.congr_val_apply_apply,
    symm_apply_apply, twoCircleArc, PerfectMatching.val_mk]
  revert p
  decide

/-- **The parity fails without planarity.** In the one-crossing code whose two arcs join opposite
slots, an oriented code of two circles meeting in a single crossing, the selected component
crosses the other one exactly once. -/
theorem exists_not_even_card_apply_crossingComponentOfHalfEdge_ne :
    ∃ (D : OrientedPDCode 1) (S : D.CrossingComponent → Bool),
      ¬Even #{i | S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
        S (D.crossingComponentOfHalfEdge (D.crossing i 1))} := by
  -- The slot parity is constant along both arcs and through the crossing, so it descends to the
  -- components and tells the two strands apart.
  let S := twoCircleCode.liftCrossingComponent twoCircleParity twoCircleParity_crossingTurn
    twoCircleParity_edgePair
  refine ⟨twoCircleCode, S, ?_⟩
  have hfilter : ({i | S (twoCircleCode.crossingComponentOfHalfEdge (twoCircleCode.crossing i 0)) ≠
      S (twoCircleCode.crossingComponentOfHalfEdge (twoCircleCode.crossing i 1))} :
        Finset (Fin 1)) = univ := by
    ext i
    simp only [S, liftCrossingComponent_crossingComponentOfHalfEdge, twoCircleCode_crossing,
      mem_filter, mem_univ, true_and, iff_true, twoCircleParity, symm_apply_apply]
    decide
  rw [hfilter, card_univ, Fintype.card_fin]
  decide

end TauCeti.OrientedPDCode
