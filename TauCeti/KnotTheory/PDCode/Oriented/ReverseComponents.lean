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
(`TauCeti.OrientedPDCode.negativeCrossingCount_mod_two_congr_toPDCode`), and reversing the
selected components changes that number by the number of crossings between selected and
unselected components modulo `2`. So in a planar code the selected components cross the others
an even number of times (`TauCeti.OrientedPDCode.even_card_apply_crossingComponentOfHalfEdge_ne`).
As every sign is `1` or `-1`, the sum of the signs of these crossings is even as well
(`TauCeti.OrientedPDCode.even_sum_crossingSign_apply_crossingComponentOfHalfEdge_ne`), so half of
it is an integer, and the writhe changes by a multiple of `4`
(`TauCeti.OrientedPDCode.four_dvd_writhe_reverseComponents_sub`). Selecting a single component,
it crosses the rest of the diagram an even number of times.

Without planarity both statements fail. In the one-crossing code whose two arcs join opposite
slots, two circles meeting in a single crossing, one component crosses the other exactly once
(`TauCeti.OrientedPDCode.exists_not_even_card_apply_crossingComponentOfHalfEdge_ne`). PD-codes
need not be planar, so they include such virtual links in the sense of Goussarov, Polyak and
Viro.

## Main definitions

* `TauCeti.OrientedPDCode.reverseComponents`: reverse the selected crossing-bearing components.

## Main results

* `TauCeti.OrientedPDCode.crossingSign_reverseComponents`: a crossing changes sign exactly when
  one of its two strands is reversed.
* `TauCeti.OrientedPDCode.writhe_reverseComponents`: the resulting change of the writhe.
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

/-- Selecting no component changes nothing. -/
@[simp] theorem reverseComponents_false : D.reverseComponents (fun _ ↦ false) = D := by
  ext <;> simp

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

/-- The crossings at which exactly one of the two strands lies on a selected component. -/
private abbrev mixedCrossings : Finset (Fin n) :=
  {i | S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
    S (D.crossingComponentOfHalfEdge (D.crossing i 1))}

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

/-- **Planar codes have an even number of mixed crossings.** In a planar code, the number of
crossings between the selected components and the others is even. In particular, selecting a
single component, it crosses the rest of the diagram an even number of times. -/
theorem even_card_apply_crossingComponentOfHalfEdge_ne (hD : D.toPDCode.IsPlanar) :
    Even #{i | S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
      S (D.crossingComponentOfHalfEdge (D.crossing i 1))} := by
  -- Both orientations have the same number of negative crossings modulo `2`, and reversing the
  -- selected components exchanges the positive and negative mixed crossings.
  have hmod := negativeCrossingCount_mod_two_congr_toPDCode hD
    (D.reverseComponents_toPDCode S).symm
  have hsplit (E : OrientedPDCode n) : E.negativeCrossingCount =
      #{i ∈ D.mixedCrossings S | E.crossingSign i = -1} +
        #{i ∈ (D.mixedCrossings S)ᶜ | E.crossingSign i = -1} := by
    rw [negativeCrossingCount_def, ← card_union_of_disjoint
      (disjoint_filter_filter (disjoint_compl_right))]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl]
    tauto
  have hmixed : #{i ∈ D.mixedCrossings S | (D.reverseComponents S).crossingSign i = -1} =
      #{i ∈ D.mixedCrossings S | D.crossingSign i = 1} := by
    congr 1
    refine filter_congr fun i hi ↦ ?_
    simp only [crossingSign_reverseComponents, (mem_filter.mp hi).2, ↓reduceIte, neg_inj]
  have hkept : #{i ∈ (D.mixedCrossings S)ᶜ | (D.reverseComponents S).crossingSign i = -1} =
      #{i ∈ (D.mixedCrossings S)ᶜ | D.crossingSign i = -1} := by
    congr 1
    refine filter_congr fun i hi ↦ ?_
    have hi' : S (D.crossingComponentOfHalfEdge (D.crossing i 0)) =
        S (D.crossingComponentOfHalfEdge (D.crossing i 1)) := by
      simpa using hi
    simp only [crossingSign_reverseComponents, hi', ↓reduceIte]
  have hall : #{i ∈ D.mixedCrossings S | D.crossingSign i = 1} +
      #{i ∈ D.mixedCrossings S | D.crossingSign i = -1} = #(D.mixedCrossings S) := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun i _ h ↦ by rw [h]; decide)]
    congr 1
    ext i
    simp only [mem_union, mem_filter]
    rcases D.crossingSign_eq_one_or_neg_one i with h | h <;> simp [h]
  have h₁ := hsplit D
  have h₂ := hsplit (D.reverseComponents S)
  have hM : #(D.mixedCrossings S) = #{i | S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
      S (D.crossingComponentOfHalfEdge (D.crossing i 1))} := rfl
  rw [Nat.even_iff]
  omega

/-- A sum of crossing signs, each `1` or `-1`, has the parity of the number of its terms. -/
private theorem even_sum_crossingSign_sub_card (T : Finset (Fin n)) :
    Even (∑ i ∈ T, D.crossingSign i - #T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    obtain ⟨m, hm⟩ := ih
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    rcases D.crossingSign_eq_one_or_neg_one a with h | h <;> rw [h]
    · exact ⟨m, by omega⟩
    · exact ⟨m - 1, by omega⟩

/-- **Planar codes: the mixed signs have an even sum.** In a planar code, the sum of the signs of
the crossings between the selected components and the others is even, so half of it is an
integer. -/
theorem even_sum_crossingSign_apply_crossingComponentOfHalfEdge_ne (hD : D.toPDCode.IsPlanar) :
    Even (∑ i with S (D.crossingComponentOfHalfEdge (D.crossing i 0)) ≠
      S (D.crossingComponentOfHalfEdge (D.crossing i 1)), D.crossingSign i) := by
  obtain ⟨k, hk⟩ := D.even_card_apply_crossingComponentOfHalfEdge_ne S hD
  obtain ⟨m, hm⟩ := D.even_sum_crossingSign_sub_card (D.mixedCrossings S)
  exact ⟨m + k, by rw [sum_filter] at hm ⊢; push_cast [hk] at hm; omega⟩

/-- **Planar codes: reversing components changes the writhe by a multiple of `4`.** -/
theorem four_dvd_writhe_reverseComponents_sub (hD : D.toPDCode.IsPlanar) :
    (4 : ℤ) ∣ (D.reverseComponents S).writhe - D.writhe := by
  obtain ⟨m, hm⟩ := D.even_sum_crossingSign_apply_crossingComponentOfHalfEdge_ne S hD
  rw [writhe_reverseComponents, hm]
  exact ⟨-m, by ring⟩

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
