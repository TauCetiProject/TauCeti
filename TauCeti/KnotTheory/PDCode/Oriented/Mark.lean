/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Mark

/-!
# Mark slides and link components

An orientation picks out one outgoing representative of each arc. The resulting
`OrientedPDCode.markEquiv` gives coordinates for transporting marks through moves which
subdivide arcs. Two marks are joined by a word of slides exactly when they have the same
`OrientedPDCode.componentOfMark`. In particular, an isolated circle retains its own label.
-/

public section

namespace TauCeti.OrientedPDCode

open PDCode Mark

variable {n : ℕ} (D : OrientedPDCode n)

/-- Outgoing representatives of marked arcs, together with the individual labels of
crossing-free circles, parametrize all marks bijectively. -/
noncomputable def markEquiv :
    {x // D.orientation x = true} ⊕ Fin D.crossinglessComponentCount ≃ D.Mark :=
  Equiv.ofBijective (Sum.elim (fun x ↦ onArc D.toPDCode x.val) (onCircle D.toPDCode)) <| by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
    · intro p
      induction p using Mark.induction_on with
      | ha x =>
        cases hx : D.orientation x with
        | true => exact ⟨.inl ⟨x, hx⟩, rfl⟩
        | false => exact ⟨.inl ⟨D.edgePair.val x, by simp [hx]⟩, onArc_edgePair x⟩
      | hi i => exact ⟨.inr i, rfl⟩
    · rw [Fintype.card_sum, D.card_outgoingHalfEdges, Fintype.card_fin, D.toPDCode.card_mark]

@[simp] theorem markEquiv_inl (x : {x // D.orientation x = true}) :
    D.markEquiv (.inl x) = onArc D.toPDCode x.val := (rfl)

@[simp] theorem markEquiv_inr (i : Fin D.crossinglessComponentCount) :
    D.markEquiv (.inr i) = onCircle D.toPDCode i := (rfl)

@[simp] theorem markEquiv_symm_onArc_of_outgoing (x : Fin (4 * n)) (hx : D.orientation x = true) :
    D.markEquiv.symm (onArc D.toPDCode x) = .inl ⟨x, hx⟩ :=
  D.markEquiv.symm_apply_apply (.inl ⟨x, hx⟩)

@[simp] theorem markEquiv_symm_onArc_of_incoming (x : Fin (4 * n))
    (hx : D.orientation x = false) :
    D.markEquiv.symm (onArc D.toPDCode x) = .inl ⟨D.edgePair.val x, by simp [hx]⟩ := by
  rw [← onArc_edgePair x, markEquiv_symm_onArc_of_outgoing D _ (by simp [hx])]

@[simp] theorem markEquiv_symm_onCircle (i : Fin D.crossinglessComponentCount) :
    D.markEquiv.symm (onCircle D.toPDCode i) = .inr i :=
  D.markEquiv.symm_apply_apply (.inr i)

/-- The link component carrying a mark, before any smoothing. -/
noncomputable def componentOfMark (p : D.Mark) : D.Component :=
  Sum.elim D.componentOfOutgoing Sum.inr (D.markEquiv.symm p)

@[simp] theorem componentOfMark_onArc (x : Fin (4 * n)) :
    D.componentOfMark (onArc D.toPDCode x) = .inl (D.crossingComponentOfHalfEdge x) := by
  cases hx : D.orientation x with
  | true =>
    rw [componentOfMark, markEquiv_symm_onArc_of_outgoing D x hx, Sum.elim_inl,
      ← inl_crossingComponentOfHalfEdge]
  | false =>
    rw [componentOfMark, markEquiv_symm_onArc_of_incoming D x hx,
      Sum.elim_inl, ← inl_crossingComponentOfHalfEdge, crossingComponentOfHalfEdge_edgePair]

@[simp] theorem componentOfMark_onCircle (i : Fin D.crossinglessComponentCount) :
    D.componentOfMark (onCircle D.toPDCode i) = .inr i := by
  simp [componentOfMark]

/-- Every link component admits a mark. -/
theorem componentOfMark_surjective : Function.Surjective D.componentOfMark := by
  intro c
  rcases D.component_cases c with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨onArc D.toPDCode x.val, by simp⟩
  · exact ⟨onCircle D.toPDCode i, by simp⟩

/-- A single slide follows a strand, hence preserves the marked component. -/
theorem componentOfMark_eq_of_markSlide {p q : D.Mark} (e : D.MarkSlide p q) :
    D.componentOfMark p = D.componentOfMark q := by
  obtain ⟨c, k, rfl, rfl⟩ := e
  rw [componentOfMark_onArc, componentOfMark_onArc, ← crossingTurn_crossing,
    crossingComponentOfHalfEdge_crossingTurn, crossing_apply]

private theorem nonempty_markSlidePath_crossingTurn (x : Fin (4 * n)) :
    Nonempty (D.MarkSlidePath (onArc D.toPDCode x) (onArc D.toPDCode (D.crossingTurn x))) := by
  obtain ⟨⟨c, k⟩, rfl⟩ := ((crossingSlotEquiv n).trans D.halfEdge).surjective x
  rw [Equiv.trans_apply, crossingTurn_crossing, ← crossing_apply]
  exact ⟨(MarkSlide.mk (D := D.toPDCode) c k rfl rfl).toPath⟩

/-- Marks can be joined by slides precisely on the same link component. The path keeps the
crossing and strand of every slide, including repeated visits to a self-crossing. -/
theorem nonempty_markSlidePath_iff (p q : D.Mark) :
    Nonempty (D.MarkSlidePath p q) ↔ D.componentOfMark p = D.componentOfMark q := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons _ e ih => exact ih.trans (D.componentOfMark_eq_of_markSlide e)
  · obtain ⟨x | i, rfl⟩ := D.markEquiv.surjective p <;>
      obtain ⟨y | j, rfl⟩ := D.markEquiv.surjective q
    case inl.inr => simp [componentOfOutgoing_def]
    case inr.inl => simp [componentOfOutgoing_def]
    case inr.inr =>
      simp only [markEquiv_inr, componentOfMark_onCircle, Sum.inr.injEq]
      rintro rfl; exact ⟨.nil⟩
    simp only [markEquiv_inl, componentOfMark_onArc, inl_crossingComponentOfHalfEdge,
      componentOfOutgoing_eq_iff]
    intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact ⟨.nil⟩
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply, componentPermOutgoing_apply, componentPerm_apply]
      obtain ⟨w⟩ := ih
      obtain ⟨u⟩ := D.nonempty_markSlidePath_crossingTurn
        (D.edgePair.val ((D.componentPermOutgoing ^ k) x).val)
      rw [onArc_edgePair] at u
      exact ⟨w.comp u⟩

end TauCeti.OrientedPDCode
