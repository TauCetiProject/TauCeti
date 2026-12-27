/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Symmetric
public import TauCeti.KnotTheory.PDCode.Oriented.Component
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Mark

/-!
# Mark slides and link components

A mark can move along its strand through a crossing. A slide records the crossing and
the starting slot, so that even when the incident arcs coincide one can recover the local
saddle used in comparing the two marked actions. In a resolution the two marks see exactly
the circles through that crossing.

An orientation picks out one outgoing representative of each arc. The resulting
`OrientedPDCode.markEquiv` gives coordinates for transporting marks through moves which
subdivide arcs. Two marks are joined by a word of slides exactly when they have the same
`OrientedPDCode.componentOfMark`. In particular, an isolated circle retains its own label.
-/

public section

namespace TauCeti

variable {n : ℕ}

namespace PDCode

/-- A directed slide of a mark through a crossing along one strand, in either direction.
Opposite slots are the two ends of the strand. -/
@[ext]
structure MarkSlide (D : PDCode n) (p q : D.Mark) where
  /-- The crossing traversed by the mark. -/
  crossing : Fin n
  /-- The slot at which the slide begins. -/
  slot : Fin 4
  /-- The marked arc before the slide. -/
  source : Mark.onArc D (D.crossing crossing slot) = p
  /-- The marked arc after the slide. -/
  target : Mark.onArc D (D.crossing crossing (oppositeCrossingSlot slot)) = q

/-- Marks as the vertices of the quiver of slides. -/
@[expose] def MarkSlideQuiver (D : PDCode n) := D.Mark

instance (D : PDCode n) : Quiver D.MarkSlideQuiver := ⟨D.MarkSlide⟩

/-- A word of mark slides, composed and reversed by the path operations. -/
abbrev MarkSlidePath (D : PDCode n) (p q : D.Mark) :=
  Quiver.Path (V := D.MarkSlideQuiver) p q

namespace MarkSlide

variable {D : PDCode n} {p q : D.Mark}

/-- Traverse the same strand starting at the other end. -/
def symm (e : D.MarkSlide p q) : D.MarkSlide q p where
  crossing := e.crossing
  slot := oppositeCrossingSlot e.slot
  source := e.target
  target := by rw [oppositeCrossingSlot_apply_oppositeCrossingSlot, e.source]

@[simp] theorem symm_crossing (e : D.MarkSlide p q) : e.symm.crossing = e.crossing := (rfl)

@[simp] theorem symm_slot (e : D.MarkSlide p q) :
    e.symm.slot = oppositeCrossingSlot e.slot := (rfl)

@[simp] theorem symm_symm (e : D.MarkSlide p q) : e.symm.symm = e := by
  ext <;> simp

instance (D : PDCode n) : Quiver.HasInvolutiveReverse D.MarkSlideQuiver where
  reverse' := symm
  inv' := symm_symm

/-- The one-letter word traversing this strand. -/
def toPath (e : D.MarkSlide p q) : D.MarkSlidePath p q :=
  Quiver.Hom.toPath (V := D.MarkSlideQuiver) e

theorem toPath_def (e : D.MarkSlide p q) :
    e.toPath = Quiver.Hom.toPath (V := D.MarkSlideQuiver) e := (rfl)

@[simp] theorem reverse_toPath (e : D.MarkSlide p q) :
    e.toPath.reverse = e.symm.toPath :=
  Quiver.Path.reverse_toPath (V := D.MarkSlideQuiver) e

/-- In every smoothing, the marked circles at the two ends of a slide are those at slots
zero and two, in one order or the other. The statement retains multiplicity in a one-circle
smoothing. -/
theorem resolvedCircle_pair (e : D.MarkSlide p q) (s : Fin n → Bool) :
    (p.resolvedCircle s = .inl ⟦D.crossing e.crossing 0⟧ ∧
      q.resolvedCircle s = .inl ⟦D.crossing e.crossing 2⟧) ∨
    (p.resolvedCircle s = .inl ⟦D.crossing e.crossing 2⟧ ∧
      q.resolvedCircle s = .inl ⟦D.crossing e.crossing 0⟧) := by
  obtain ⟨c, k, rfl, rfl⟩ := e
  simp only [Mark.resolvedCircle_onArc, Sum.inl.injEq]
  have key : ∀ (b : Bool) (i : Fin 4),
      (i = 0 ∧ oppositeCrossingSlot i = 2) ∨ (i = 2 ∧ oppositeCrossingSlot i = 0) ∨
      (slotSmoothing b i = 0 ∧ slotSmoothing b (oppositeCrossingSlot i) = 2) ∨
      (slotSmoothing b i = 2 ∧ slotSmoothing b (oppositeCrossingSlot i) = 0) := by
    simp only [oppositeCrossingSlot_eq_swap_mul_swap]
    intro b
    cases b <;> simp only [slotSmoothing_true, slotSmoothing_false] <;> decide
  have h := CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := s) c
  rcases key (D.smoothingChoice s c) k with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · left; rw [b, a]; exact ⟨rfl, rfl⟩
  · right; rw [b, a]; exact ⟨rfl, rfl⟩
  · left; rw [← h k, ← h (oppositeCrossingSlot k), a, b]; exact ⟨rfl, rfl⟩
  · right; rw [← h k, ← h (oppositeCrossingSlot k), a, b]; exact ⟨rfl, rfl⟩

/-- A slide has distinct marked circles precisely on the two-circle side of a saddle. -/
theorem resolvedCircle_ne_iff (e : D.MarkSlide p q) (s : Fin n → Bool) :
    p.resolvedCircle s ≠ q.resolvedCircle s ↔ (D.circlesAt s e.crossing).card = 2 := by
  rw [D.card_circlesAt_eq_two_iff]
  rcases e.resolvedCircle_pair s with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    simp only [hp, hq, ne_eq, Sum.inl.injEq, eq_comm]

end MarkSlide

end PDCode

namespace OrientedPDCode

open PDCode Mark

variable (D : OrientedPDCode n)

/-- Outgoing representatives of marked arcs, together with the individual labels of
crossing-free circles, parametrize all marks bijectively. -/
noncomputable def markEquiv :
    {x // D.orientation x = true} ⊕ Fin D.crossinglessComponentCount ≃ D.Mark :=
  Equiv.ofBijective (Sum.elim (fun x ↦ onArc D.toPDCode x.val) (onCircle D.toPDCode)) <| by
    constructor
    · rintro (x | i) (y | j) h
      · obtain he | he := (onArc_eq_onArc_iff _ _).mp h
        · exact congrArg Sum.inl (Subtype.ext he)
        · have := x.property
          simp [he, y.property] at this
      · exact (onArc_ne_onCircle _ _ h).elim
      · exact (onArc_ne_onCircle _ _ h.symm).elim
      · exact congrArg Sum.inr (onCircle_injective h)
    · intro p
      induction p using Mark.induction_on with
      | ha x =>
        cases hx : D.orientation x with
        | true => exact ⟨.inl ⟨x, hx⟩, rfl⟩
        | false => exact ⟨.inl ⟨D.edgePair.val x, by simp [hx]⟩, onArc_edgePair x⟩
      | hi i => exact ⟨.inr i, rfl⟩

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

end OrientedPDCode

end TauCeti
