/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Oriented.HopfLink
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Component

/-!
# Reidemeister invariance of over-linking numbers

The over-linking number `TauCeti.OrientedPDCode.overLinkingNumber D a b` of an oriented PD-code is
the sum of the signs of the crossings at which the component `a` passes over the component `b`.
This file proves that it is an invariant of Reidemeister equivalence for distinct components:
every generating move `TauCeti.OrientedPDCode.ReidemeisterMove`, and hence every word of moves,
keeps the over-linking number of two distinct components, transported along the component
bijection `TauCeti.OrientedPDCode.ReidemeisterMove.componentEquiv` of the move.

Move by move, the reason is the classical one (Lickorish, Chapter 1):

* reading a crossing from another slot changes neither its strands nor its sign;
* a first move adds a crossing of one component with itself, so it changes only a
  self-over-linking number (`TauCeti.OrientedPDCode.overLinkingNumber_reidemeisterOne_eq`, and
  `TauCeti.OrientedPDCode.overLinkingNumber_adjoinKink_eq` for a kink on a crossing-free circle);
* a second move adds two crossings with the same over- and under-strand and opposite signs, so it
  keeps every over-linking number, between two arcs, an arc and a circle, or two circles;
* a third move permutes the three crossings of its triangle together with their strands and signs:
  the first and the third crossing exchange their over- and under-strand components
  (`TauCeti.OrientedPDCode.overComponent_reidemeisterThree`).

A `PDCode` need not be planar and the moves place no planarity hypothesis on the codes, so these
are statements about the over-linking numbers `lk_{a/b}` of Goussarov, Polyak and Viro, who show
that they are invariants of virtual links as well. For the positive Hopf link the over-linking
number is `1`, while a code without crossings has only zero over-linking numbers, so the Hopf link
is not Reidemeister equivalent to any crossing-free unlink.

## Main results

* `TauCeti.OrientedPDCode.overLinkingNumber_rotateCrossing`,
  `TauCeti.OrientedPDCode.overLinkingNumber_insertClasp`,
  `TauCeti.OrientedPDCode.overLinkingNumber_insertCircleClasp`,
  `TauCeti.OrientedPDCode.overLinkingNumber_adjoinTwoCircleClasp`,
  `TauCeti.OrientedPDCode.overLinkingNumber_reidemeisterThree`: these moves keep every
  over-linking number.
* `TauCeti.OrientedPDCode.overLinkingNumber_adjoinKink`: a kink on a crossing-free circle keeps the
  over-linking numbers of distinct components.
* `TauCeti.OrientedPDCode.ReidemeisterMove.overLinkingNumber_componentEquiv`,
  `TauCeti.OrientedPDCode.ReidemeisterPath.overLinkingNumber_componentEquiv`: a move, and a word of
  moves, keeps the over-linking numbers of distinct components.
* `TauCeti.OrientedPDCode.ReidemeisterEquiv.exists_componentEquiv_overLinkingNumber`: Reidemeister
  equivalent codes have a bijection of components keeping these over-linking numbers.
* `TauCeti.OrientedPDCode.not_reidemeisterEquiv_positiveHopfLinkPDCode_unlink`: the positive Hopf
  link is not Reidemeister equivalent to an unlink.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997), Chapter 1
  (the linking number and its invariance under Reidemeister moves).
* M. Goussarov, M. Polyak and O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045–1068, Section 1.7 (the invariants `lk_{1/2}` and `lk_{2/1}`).
-/

public section

noncomputable section

namespace TauCeti.OrientedPDCode

open Finset PDCode

variable {n : ℕ}

section RotateCrossing

variable (D : OrientedPDCode n) (i : Fin n)

/-- Reading a crossing from its next slot keeps the over-strand component of every crossing. -/
@[simp]
theorem overComponent_rotateCrossing (j : Fin n) :
    (D.rotateCrossing i).overComponent j =
      D.rotateCrossingComponentEquiv i (D.overComponent j) := by
  by_cases hj : j = i
  · subst hj
    have h2 := (D.rotateCrossing j).crossingComponentOfHalfEdge_halfEdge_add_two j 1
    simp only [toPDCode_rotateCrossing, rotateCrossing_crossing_self] at h2
    cases h : D.overPair j <;> simp_all [overComponent_def]
  · simp [overComponent_def, hj]

/-- Reading a crossing from its next slot keeps the under-strand component of every crossing. -/
@[simp]
theorem underComponent_rotateCrossing (j : Fin n) :
    (D.rotateCrossing i).underComponent j =
      D.rotateCrossingComponentEquiv i (D.underComponent j) := by
  by_cases hj : j = i
  · subst hj
    have h2 := (D.rotateCrossing j).crossingComponentOfHalfEdge_halfEdge_add_two j 1
    simp only [toPDCode_rotateCrossing, rotateCrossing_crossing_self] at h2
    cases h : D.overPair j <;> simp_all [underComponent_def]
  · simp [underComponent_def, hj]

open Classical in
/-- **Reading a crossing from another slot keeps every over-linking number.** -/
@[simp]
theorem overLinkingNumber_rotateCrossing (a b : D.Component) :
    (D.rotateCrossing i).overLinkingNumber (D.rotateCrossingComponentEquiv i a)
        (D.rotateCrossingComponentEquiv i b) =
      D.overLinkingNumber a b := by
  simp only [overLinkingNumber_def, overComponent_rotateCrossing, underComponent_rotateCrossing,
    crossingSign_rotateCrossing, Equiv.apply_eq_iff_eq]

end RotateCrossing

section InsertClasp

variable (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

/-- After a clasp insertion, the over-strand of an old crossing still belongs to the transported
old over-strand component. -/
@[simp]
theorem overComponent_insertClasp_castSucc_castSucc (i : Fin n) :
    (D.insertClasp p q b hqp hqe).overComponent i.castSucc.castSucc =
      D.insertClaspComponentEquiv p q b hqp hqe (D.overComponent i) := by
  simp [overComponent_def]

/-- After a clasp insertion, the under-strand of an old crossing still belongs to the transported
old under-strand component. -/
@[simp]
theorem underComponent_insertClasp_castSucc_castSucc (i : Fin n) :
    (D.insertClasp p q b hqp hqe).underComponent i.castSucc.castSucc =
      D.insertClaspComponentEquiv p q b hqp hqe (D.underComponent i) := by
  simp [underComponent_def]

/-- The over-strand of the first new crossing of a clasp is the arc ending at `q` when `b` is
`true` and the arc ending at `p` otherwise. -/
@[simp]
theorem overComponent_insertClasp_castSucc_last :
    (D.insertClasp p q b hqp hqe).overComponent (Fin.last n).castSucc =
      D.insertClaspComponentEquiv p q b hqp hqe
        (.inl (D.crossingComponentOfHalfEdge (if b then q else p))) := by
  rw [← Equiv.symm_apply_eq]
  cases b <;> simp [overComponent_def]

/-- The under-strand of the first new crossing of a clasp is the arc ending at `p` when `b` is
`true` and the arc ending at `q` otherwise. -/
@[simp]
theorem underComponent_insertClasp_castSucc_last :
    (D.insertClasp p q b hqp hqe).underComponent (Fin.last n).castSucc =
      D.insertClaspComponentEquiv p q b hqp hqe
        (.inl (D.crossingComponentOfHalfEdge (if b then p else q))) := by
  rw [← Equiv.symm_apply_eq]
  cases b <;> simp [underComponent_def]

/-- The same arc passes over at both new crossings of a clasp. -/
@[simp]
theorem overComponent_insertClasp_last :
    (D.insertClasp p q b hqp hqe).overComponent (Fin.last (n + 1)) =
      D.insertClaspComponentEquiv p q b hqp hqe
        (.inl (D.crossingComponentOfHalfEdge (if b then q else p))) := by
  rw [← Equiv.symm_apply_eq]
  cases b <;> simp [overComponent_def]

/-- The same arc passes under at both new crossings of a clasp. -/
@[simp]
theorem underComponent_insertClasp_last :
    (D.insertClasp p q b hqp hqe).underComponent (Fin.last (n + 1)) =
      D.insertClaspComponentEquiv p q b hqp hqe
        (.inl (D.crossingComponentOfHalfEdge (if b then p else q))) := by
  rw [← Equiv.symm_apply_eq]
  cases b <;> simp [underComponent_def]

open Classical in
/-- **Clasp insertion keeps every over-linking number**, including the self-over-linking numbers:
the two new crossings have the same over- and under-strand and opposite signs. In particular the
oriented second Reidemeister move between two arcs keeps the over-linking numbers. -/
@[simp]
theorem overLinkingNumber_insertClasp (a c : D.Component) :
    (D.insertClasp p q b hqp hqe).overLinkingNumber (D.insertClaspComponentEquiv p q b hqp hqe a)
        (D.insertClaspComponentEquiv p q b hqp hqe c) =
      D.overLinkingNumber a c := by
  rw [overLinkingNumber_def, overLinkingNumber_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [overComponent_insertClasp_castSucc_castSucc,
    underComponent_insertClasp_castSucc_castSucc, crossingSign_insertClasp_castSucc_castSucc,
    overComponent_insertClasp_castSucc_last, underComponent_insertClasp_castSucc_last,
    overComponent_insertClasp_last, underComponent_insertClasp_last,
    crossingSign_insertClasp_last, Equiv.apply_eq_iff_eq]
  split_ifs <;> simp

end InsertClasp

section ReidemeisterThree

variable (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)

/-- **The third Reidemeister move permutes the over-strand components**: across a Reidemeister
triangle the first and the third crossing exchange their over-strand components, transported to
the new code, and every other crossing keeps its own. -/
theorem overComponent_reidemeisterThree (h : D.HasReidemeisterThreeTriangleArcs c) (i : Fin n) :
    (D.reidemeisterThree c).overComponent i =
      D.reidemeisterThreeComponentEquiv c (D.overComponent (Equiv.swap (c 0) (c 2) i)) := by
  rw [overComponent_def, overComponent_def, reidemeisterThreeComponentEquiv_inl_crossing D c h]
  simp only [toPDCode_reidemeisterThree, reidemeisterThree_overPair]

/-- **The third Reidemeister move permutes the under-strand components**: across a Reidemeister
triangle the first and the third crossing exchange their under-strand components, transported to
the new code, and every other crossing keeps its own. -/
theorem underComponent_reidemeisterThree (h : D.HasReidemeisterThreeTriangleArcs c) (i : Fin n) :
    (D.reidemeisterThree c).underComponent i =
      D.reidemeisterThreeComponentEquiv c (D.underComponent (Equiv.swap (c 0) (c 2) i)) := by
  rw [underComponent_def, underComponent_def, reidemeisterThreeComponentEquiv_inl_crossing D c h]
  simp only [toPDCode_reidemeisterThree, reidemeisterThree_overPair]

open Classical in
/-- **The third Reidemeister move keeps every over-linking number**, including the
self-over-linking numbers: it permutes the crossings together with their strands and signs.
Only the three internal arcs of the triangle are needed, not the height order of its strands. -/
theorem overLinkingNumber_reidemeisterThree (h : D.HasReidemeisterThreeTriangleArcs c)
    (a b : D.Component) :
    (D.reidemeisterThree c).overLinkingNumber (D.reidemeisterThreeComponentEquiv c a)
        (D.reidemeisterThreeComponentEquiv c b) =
      D.overLinkingNumber a b := by
  rw [overLinkingNumber_def, overLinkingNumber_def, Finset.sum_filter, Finset.sum_filter]
  simp only [overComponent_reidemeisterThree D c h, underComponent_reidemeisterThree D c h,
    crossingSign_reidemeisterThree D c h, Equiv.apply_eq_iff_eq]
  exact Equiv.sum_comp (Equiv.swap (c 0) (c 2))
    (fun i ↦ if D.overComponent i = a ∧ D.underComponent i = b then D.crossingSign i else 0)

end ReidemeisterThree

section InsertCircleClasp

variable (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool)

/-- After an arc-circle clasp insertion, the over-strand of an old crossing still belongs to the
transported old over-strand component. -/
@[simp]
theorem overComponent_insertCircleClasp_castSucc_castSucc (i : Fin n) :
    (D.insertCircleClasp p o b).overComponent i.castSucc.castSucc =
      D.insertCircleClaspComponentEquiv p o b ((D.adjoinCircle o).overComponent i) := by
  simp [overComponent_def]

/-- After an arc-circle clasp insertion, the under-strand of an old crossing still belongs to the
transported old under-strand component. -/
@[simp]
theorem underComponent_insertCircleClasp_castSucc_castSucc (i : Fin n) :
    (D.insertCircleClasp p o b).underComponent i.castSucc.castSucc =
      D.insertCircleClaspComponentEquiv p o b ((D.adjoinCircle o).underComponent i) := by
  simp [underComponent_def]

/-- The over-strand of the first new crossing of an arc-circle clasp is the consumed circle when
`b` is `true` and the cut arc otherwise. -/
@[simp]
theorem overComponent_insertCircleClasp_castSucc_last :
    (D.insertCircleClasp p o b).overComponent (Fin.last n).castSucc =
      D.insertCircleClaspComponentEquiv p o b
        (if b then .inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount))
          else .inl ((D.adjoinCircle o).crossingComponentOfHalfEdge p)) := by
  rw [← Equiv.symm_apply_eq]
  cases b <;> simp [overComponent_def]

/-- The under-strand of the first new crossing of an arc-circle clasp is the cut arc when `b` is
`true` and the consumed circle otherwise. -/
@[simp]
theorem underComponent_insertCircleClasp_castSucc_last :
    (D.insertCircleClasp p o b).underComponent (Fin.last n).castSucc =
      D.insertCircleClaspComponentEquiv p o b
        (if b then .inl ((D.adjoinCircle o).crossingComponentOfHalfEdge p)
          else .inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount))) := by
  rw [← Equiv.symm_apply_eq]
  cases b <;> simp [underComponent_def]

/-- The same strand passes over at both new crossings of an arc-circle clasp. -/
@[simp]
theorem overComponent_insertCircleClasp_last :
    (D.insertCircleClasp p o b).overComponent (Fin.last (n + 1)) =
      D.insertCircleClaspComponentEquiv p o b
        (if b then .inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount))
          else .inl ((D.adjoinCircle o).crossingComponentOfHalfEdge p)) := by
  rw [← Equiv.symm_apply_eq]
  cases b <;> simp [overComponent_def]

/-- The same strand passes under at both new crossings of an arc-circle clasp. -/
@[simp]
theorem underComponent_insertCircleClasp_last :
    (D.insertCircleClasp p o b).underComponent (Fin.last (n + 1)) =
      D.insertCircleClaspComponentEquiv p o b
        (if b then .inl ((D.adjoinCircle o).crossingComponentOfHalfEdge p)
          else .inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount))) := by
  rw [← Equiv.symm_apply_eq]
  cases b <;> simp [underComponent_def]

open Classical in
/-- **The second Reidemeister move between an arc and a crossing-free circle keeps every
over-linking number**, including the self-over-linking numbers. -/
@[simp]
theorem overLinkingNumber_insertCircleClasp (a c : (D.adjoinCircle o).Component) :
    (D.insertCircleClasp p o b).overLinkingNumber (D.insertCircleClaspComponentEquiv p o b a)
        (D.insertCircleClaspComponentEquiv p o b c) =
      (D.adjoinCircle o).overLinkingNumber a c := by
  rw [overLinkingNumber_def, overLinkingNumber_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [overComponent_insertCircleClasp_castSucc_castSucc,
    underComponent_insertCircleClasp_castSucc_castSucc,
    crossingSign_insertCircleClasp_castSucc_castSucc,
    overComponent_insertCircleClasp_castSucc_last, underComponent_insertCircleClasp_castSucc_last,
    overComponent_insertCircleClasp_last, underComponent_insertCircleClasp_last,
    crossingSign_insertCircleClasp_last, Equiv.apply_eq_iff_eq, crossingSign_adjoinCircle]
  split_ifs <;> simp

end InsertCircleClasp

section AdjoinKink

variable (D : OrientedPDCode n) (o b : Bool)

/-- After an isolated kink is adjoined, the over-strand of an old crossing still belongs to the
transported old over-strand component. -/
@[simp]
theorem overComponent_adjoinKink_castSucc (i : Fin n) :
    (D.adjoinKink o b).overComponent i.castSucc =
      D.adjoinKinkComponentEquiv o b ((D.adjoinCircle o).overComponent i) := by
  simp [overComponent_def]

/-- After an isolated kink is adjoined, the under-strand of an old crossing still belongs to the
transported old under-strand component. -/
@[simp]
theorem underComponent_adjoinKink_castSucc (i : Fin n) :
    (D.adjoinKink o b).underComponent i.castSucc =
      D.adjoinKinkComponentEquiv o b ((D.adjoinCircle o).underComponent i) := by
  simp [underComponent_def]

/-- The over-strand of the isolated kink is the consumed circle. -/
@[simp]
theorem overComponent_adjoinKink_last :
    (D.adjoinKink o b).overComponent (Fin.last n) =
      D.adjoinKinkComponentEquiv o b
        (.inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount))) := by
  rw [← Equiv.symm_apply_eq]
  simp [overComponent_def]

/-- The under-strand of the isolated kink is the consumed circle. -/
@[simp]
theorem underComponent_adjoinKink_last :
    (D.adjoinKink o b).underComponent (Fin.last n) =
      D.adjoinKinkComponentEquiv o b
        (.inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount))) := by
  rw [← Equiv.symm_apply_eq]
  simp [underComponent_def]

open Classical in
/-- The first Reidemeister move on a crossing-free circle changes only the self-over-linking
number of that circle, by the sign of the new crossing. -/
theorem overLinkingNumber_adjoinKink_eq (a c : (D.adjoinCircle o).Component) :
    (D.adjoinKink o b).overLinkingNumber (D.adjoinKinkComponentEquiv o b a)
        (D.adjoinKinkComponentEquiv o b c) =
      (D.adjoinCircle o).overLinkingNumber a c +
        if (.inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount)) :
            (D.adjoinCircle o).Component) = a ∧
          (.inr (Fin.cast (by simp) (Fin.last D.crossinglessComponentCount)) :
            (D.adjoinCircle o).Component) = c then
          if b then 1 else -1
        else 0 := by
  rw [overLinkingNumber_def, overLinkingNumber_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_castSucc]
  simp only [overComponent_adjoinKink_castSucc, underComponent_adjoinKink_castSucc,
    crossingSign_adjoinKink_castSucc, overComponent_adjoinKink_last,
    underComponent_adjoinKink_last, crossingSign_adjoinKink_last, Equiv.apply_eq_iff_eq,
    crossingSign_adjoinCircle]

open Classical in
/-- **The first Reidemeister move on a crossing-free circle keeps over-linking numbers of distinct
components.** -/
theorem overLinkingNumber_adjoinKink {a c : (D.adjoinCircle o).Component} (hac : a ≠ c) :
    (D.adjoinKink o b).overLinkingNumber (D.adjoinKinkComponentEquiv o b a)
        (D.adjoinKinkComponentEquiv o b c) =
      (D.adjoinCircle o).overLinkingNumber a c := by
  rw [overLinkingNumber_adjoinKink_eq, ite_eq_right fun hx ↦ hac (hx.1.symm.trans hx.2), add_zero]

end AdjoinKink

section AdjoinTwoCircleClasp

variable (D : OrientedPDCode n) (o₁ o₂ b : Bool)

/-- After a clasp between two new circles is adjoined, the over-strand of an old crossing still
belongs to the transported old over-strand component. -/
@[simp]
theorem overComponent_adjoinTwoCircleClasp_castAdd (i : Fin n) :
    (D.adjoinTwoCircleClasp o₁ o₂ b).overComponent (Fin.castAdd 2 i) =
      D.adjoinTwoCircleClaspComponentEquiv o₁ o₂ b
        (((D.adjoinCircle o₁).adjoinCircle o₂).overComponent i) := by
  rw [overComponent_def, overComponent_def, adjoinTwoCircleClaspComponentEquiv_inl_halfEdge]
  simp only [toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def,
    crossing_disjointUnion_castAdd, disjointUnion_overPair_castAdd]
  simp

/-- After a clasp between two new circles is adjoined, the under-strand of an old crossing still
belongs to the transported old under-strand component. -/
@[simp]
theorem underComponent_adjoinTwoCircleClasp_castAdd (i : Fin n) :
    (D.adjoinTwoCircleClasp o₁ o₂ b).underComponent (Fin.castAdd 2 i) =
      D.adjoinTwoCircleClaspComponentEquiv o₁ o₂ b
        (((D.adjoinCircle o₁).adjoinCircle o₂).underComponent i) := by
  rw [underComponent_def, underComponent_def, adjoinTwoCircleClaspComponentEquiv_inl_halfEdge]
  simp only [toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def,
    crossing_disjointUnion_castAdd, disjointUnion_overPair_castAdd]
  simp

/-- At both crossings of the adjoined clasp, the circle passing over is the second consumed circle
when `b` is `true` and the first one otherwise. -/
@[simp]
theorem overComponent_adjoinTwoCircleClasp_natAdd (k : Fin 2) :
    (D.adjoinTwoCircleClasp o₁ o₂ b).overComponent (Fin.natAdd n k) =
      D.adjoinTwoCircleClaspComponentEquiv o₁ o₂ b
        (.inr (Fin.cast (by simp)
          (if b then Fin.last (D.crossinglessComponentCount + 1)
            else (Fin.last D.crossinglessComponentCount).castSucc))) := by
  rw [← Equiv.symm_apply_eq, overComponent_def]
  simp only [toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def]
  simp only [crossing_disjointUnion_natAdd, disjointUnion_overPair_natAdd]
  simp only [crossing_apply, twoCircleClasp_halfEdge, Equiv.Perm.one_apply,
    disjointUnionHalfEdgeEquiv_inr_crossingSlot, adjoinTwoCircleClaspComponentEquiv_symm_inl_new]
  fin_cases k <;> cases b <;> simp

/-- At both crossings of the adjoined clasp, the circle passing under is the first consumed circle
when `b` is `true` and the second one otherwise. -/
@[simp]
theorem underComponent_adjoinTwoCircleClasp_natAdd (k : Fin 2) :
    (D.adjoinTwoCircleClasp o₁ o₂ b).underComponent (Fin.natAdd n k) =
      D.adjoinTwoCircleClaspComponentEquiv o₁ o₂ b
        (.inr (Fin.cast (by simp)
          (if b then (Fin.last D.crossinglessComponentCount).castSucc
            else Fin.last (D.crossinglessComponentCount + 1)))) := by
  rw [← Equiv.symm_apply_eq, underComponent_def]
  simp only [toPDCode_adjoinTwoCircleClasp, PDCode.adjoinTwoCircleClasp_def]
  simp only [crossing_disjointUnion_natAdd, disjointUnion_overPair_natAdd]
  simp only [crossing_apply, twoCircleClasp_halfEdge, Equiv.Perm.one_apply,
    disjointUnionHalfEdgeEquiv_inr_crossingSlot, adjoinTwoCircleClaspComponentEquiv_symm_inl_new]
  fin_cases k <;> cases b <;> simp

open Classical in
/-- **The second Reidemeister move between two crossing-free circles keeps every over-linking
number**, including the self-over-linking numbers. -/
@[simp]
theorem overLinkingNumber_adjoinTwoCircleClasp
    (a c : ((D.adjoinCircle o₁).adjoinCircle o₂).Component) :
    (D.adjoinTwoCircleClasp o₁ o₂ b).overLinkingNumber
        (D.adjoinTwoCircleClaspComponentEquiv o₁ o₂ b a)
        (D.adjoinTwoCircleClaspComponentEquiv o₁ o₂ b c) =
      ((D.adjoinCircle o₁).adjoinCircle o₂).overLinkingNumber a c := by
  rw [overLinkingNumber_def, overLinkingNumber_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [overComponent_adjoinTwoCircleClasp_castAdd,
    underComponent_adjoinTwoCircleClasp_castAdd, overComponent_adjoinTwoCircleClasp_natAdd,
    underComponent_adjoinTwoCircleClasp_natAdd, Equiv.apply_eq_iff_eq, adjoinTwoCircleClasp_def,
    crossingSign_disjointUnion_castAdd, crossingSign_disjointUnion_natAdd,
    crossingSign_twoCircleClasp_one, crossingSign_adjoinCircle]
  split_ifs <;> simp

end AdjoinTwoCircleClasp

section Path

variable {x y : Σ n, OrientedPDCode n}

/-- **A Reidemeister move keeps the over-linking numbers of distinct components**, transported
along its component bijection. For equal components it can fail: a first move changes the
self-crossing count of the kinked component by the sign of the kink. -/
theorem ReidemeisterMove.overLinkingNumber_componentEquiv (e : ReidemeisterMove x y)
    {a b : x.2.Component} (hab : a ≠ b) :
    y.2.overLinkingNumber (e.componentEquiv a) (e.componentEquiv b) =
      x.2.overLinkingNumber a b := by
  cases e with
  | relabel D half cross =>
    rw [ReidemeisterMove.componentEquiv_relabel]
    exact D.overLinkingNumber_relabel half cross a b
  | rotateCrossing D i =>
    rw [ReidemeisterMove.componentEquiv_rotateCrossing]
    exact D.overLinkingNumber_rotateCrossing i a b
  | reidemeisterOne D h o =>
    rw [ReidemeisterMove.componentEquiv_reidemeisterOne]
    exact D.overLinkingNumber_reidemeisterOne h o hab
  | adjoinKink D o o' =>
    rw [ReidemeisterMove.componentEquiv_adjoinKink]
    exact D.overLinkingNumber_adjoinKink o o' hab
  | insertClasp D p q o hqp hqe _ =>
    rw [ReidemeisterMove.componentEquiv_insertClasp]
    exact D.overLinkingNumber_insertClasp p q o hqp hqe a b
  | insertCircleClasp D p o o' =>
    rw [ReidemeisterMove.componentEquiv_insertCircleClasp]
    exact D.overLinkingNumber_insertCircleClasp p o o' a b
  | adjoinTwoCircleClasp D o₁ o₂ o =>
    rw [ReidemeisterMove.componentEquiv_adjoinTwoCircleClasp]
    exact D.overLinkingNumber_adjoinTwoCircleClasp o₁ o₂ o a b
  | reidemeisterThree D t h =>
    rw [ReidemeisterMove.componentEquiv_reidemeisterThree]
    exact D.overLinkingNumber_reidemeisterThree t h.arcs a b

/-- **A word of Reidemeister moves keeps the over-linking numbers of distinct components**,
transported along its component bijection. -/
theorem ReidemeisterPath.overLinkingNumber_componentEquiv (p : ReidemeisterPath x y)
    {a b : x.2.Component} (hab : a ≠ b) :
    y.2.overLinkingNumber (ReidemeisterPath.componentEquiv p a)
        (ReidemeisterPath.componentEquiv p b) =
      x.2.overLinkingNumber a b := by
  -- `induction` states the cases over the underlying vertex type `Σ n, OrientedPDCode n` rather
  -- than `Quiver.Symmetrify ReidemeisterQuiver`, so the path lemmas match only up to instances.
  induction p with
  | nil => erw [ReidemeisterPath.componentEquiv_nil, Equiv.refl_apply, Equiv.refl_apply]
  | cons p e ih =>
    have hne : ReidemeisterPath.componentEquiv p a ≠ ReidemeisterPath.componentEquiv p b :=
      (ReidemeisterPath.componentEquiv p).injective.ne hab
    rcases e with e | e
    · erw [ReidemeisterPath.componentEquiv_cons_toPos, Equiv.trans_apply, Equiv.trans_apply,
        e.overLinkingNumber_componentEquiv hne, ih]
    · erw [ReidemeisterPath.componentEquiv_cons_toNeg, Equiv.trans_apply, Equiv.trans_apply,
        ← ih, ← e.overLinkingNumber_componentEquiv (e.componentEquiv.symm.injective.ne hne),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Over-linking numbers of distinct components are invariants of Reidemeister equivalence**:
Reidemeister equivalent codes have a bijection of components that keeps the over-linking number
of every pair of distinct components. -/
theorem ReidemeisterEquiv.exists_componentEquiv_overLinkingNumber {m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : ReidemeisterEquiv D D') :
    ∃ e : D.Component ≃ D'.Component, ∀ a b, a ≠ b →
      D'.overLinkingNumber (e a) (e b) = D.overLinkingNumber a b := by
  obtain ⟨p⟩ := reidemeisterEquiv_iff_nonempty_reidemeisterPath.1 h
  exact ⟨ReidemeisterPath.componentEquiv p, fun a b hab ↦
    ReidemeisterPath.overLinkingNumber_componentEquiv p hab⟩

end Path

/-- **The positive Hopf link diagram is not Reidemeister equivalent to a crossing-free unlink**:
no chain of Reidemeister moves turns its diagram into a crossing-free unlink, since its two
components have over-linking number `1`, while a code without crossings has no nonzero
over-linking number. -/
theorem not_reidemeisterEquiv_positiveHopfLinkPDCode_unlink (orientations : Multiset Bool) :
    ¬ ReidemeisterEquiv positiveHopfLinkPDCode (unlink orientations) := by
  intro h
  obtain ⟨e, he⟩ := h.exists_componentEquiv_overLinkingNumber
  have h₁ := he _ _ positiveHopfLinkPDCode_overComponent_zero_ne
  rw [overLinkingNumber_positiveHopfLinkPDCode] at h₁
  simp [overLinkingNumber_def] at h₁

end TauCeti.OrientedPDCode
