/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.GaussCode.PDCode.Basepoint
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Orientation

/-!
# Reversing the orientation of a Gauss code and of its PD-code

Reversing the orientation of a based oriented Gauss code reads its visits backwards, keeping the
over/under data and the crossing signs (`TauCeti.BasedOrientedGaussCode.reverse`). Reversing an
oriented PD-code keeps the diagram and changes the direction of every half-edge
(`TauCeti.OrientedPDCode.reverse`). This file compares the two through the conversion
`TauCeti.BasedOrientedGaussCode.toOrientedPDCode`.

The PD-code of the reversed Gauss code labels the end of visit `i` by the half-edge that the
original code gives the other end of visit `rev i`; this is the relabelling
`TauCeti.visitHalfEdgeReverse`. After that relabelling, the reversed PD-code is the PD-code of
the reversed Gauss code with every crossing read from the opposite slot: the conversion places the
outgoing ends of a positive crossing on slots `2` and `3`, while reversal makes the ends on slots
`0` and `1` outgoing. Reading crossings from another slot and relabelling half-edges are
generators of Reidemeister equivalence, so the two codes are Reidemeister equivalent. Without
crossings, both codes are a single crossing-free circle, oriented oppositely, and these are
Reidemeister equivalent too.

Reversal is a different operation from mirroring, and mirrors are not compared here. Mirroring a
Gauss code keeps its over/under data and negates its signs, which reflects a diagram in a line of
its plane, while `TauCeti.OrientedPDCode.mirror` exchanges over- and under-strands. The two
mirrors differ by turning the diagram upside down, which for a code that is not planar can change
the virtual knot it represents (Goussarov, Polyak and Viro, Section 1.5).

## Main definitions

* `TauCeti.visitHalfEdgeReverse n`: the relabelling of the half-edges of `2 * n` visits sending
  each end of visit `i` to the other end of visit `rev i`.

## Main results

* `TauCeti.BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_reverse`: the PD-code of the
  reversed Gauss code is Reidemeister equivalent to the reversed PD-code.
* `TauCeti.BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_of_forgetOrientation_eq`:
  oriented Gauss codes with the same unoriented class have PD-codes that are Reidemeister
  equivalent up to reversing the orientation.
* `TauCeti.BasedOrientedGaussCode.reidemeisterEquiv_toOrientedPDCode_positiveKink_reverse`: the
  kink diagram is Reidemeister equivalent to its reverse.

## References

* M. Goussarov, M. Polyak and O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045–1068, Sections 1.1 and 1.5.
-/

public section

namespace TauCeti

/-- The relabelling of the half-edges of `2 * n` visits that sends the incoming or outgoing end
of visit `i` to the other end of visit `rev i`. This is how the half-edge labels of
`TauCeti.BasedOrientedGaussCode.toOrientedPDCode` change when the Gauss code is reversed. -/
def visitHalfEdgeReverse (n : ℕ) : Equiv.Perm (Fin (4 * n)) :=
  (visitHalfEdgeEquiv n).permCongr (Equiv.prodCongr Fin.revPerm (Equiv.swap true false))

/-- `TauCeti.visitHalfEdgeReverse n` sends each end of visit `i` to the other end of visit
`rev i`. -/
@[simp]
theorem visitHalfEdgeReverse_visitHalfEdgeEquiv (n : ℕ) (i : Fin (2 * n)) (outgoing : Bool) :
    visitHalfEdgeReverse n (visitHalfEdgeEquiv n (i, outgoing)) =
      visitHalfEdgeEquiv n (i.rev, !outgoing) := by
  cases outgoing <;> simp [visitHalfEdgeReverse, Equiv.permCongr_apply]

/-- `TauCeti.visitHalfEdgeReverse n` is an involution. -/
@[simp]
theorem visitHalfEdgeReverse_symm (n : ℕ) :
    (visitHalfEdgeReverse n).symm = visitHalfEdgeReverse n := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
  rw [Equiv.symm_apply_eq, visitHalfEdgeReverse_visitHalfEdgeEquiv,
    visitHalfEdgeReverse_visitHalfEdgeEquiv, Fin.rev_rev, Bool.not_not]

namespace BasedOrientedGaussCode

variable {n : ℕ}

/-- After reversing a Gauss code, the visit in a crossing slot is the reversed index of the visit
of the original code in that slot. -/
@[simp]
theorem crossingVisit_reverse (D : BasedOrientedGaussCode n) (c : Fin n) (slot : Fin 4) :
    D.reverse.crossingVisit c slot = (D.crossingVisit c slot).rev := by
  apply D.reverse.visitDataEquiv.injective
  -- First evaluate the left side, before `visit_reverse` can unfold the reversed code there.
  simp only [visitDataEquiv_apply, visit_crossingVisit, over_crossingVisit]
  simp only [visit_reverse, over_reverse, Fin.rev_rev, visit_crossingVisit, over_crossingVisit]

/-- Reversing a Gauss code keeps the incoming/outgoing direction of every crossing slot, which
depends only on the crossing sign. -/
@[simp]
theorem crossingOutgoing_reverse (D : BasedOrientedGaussCode n) (c : Fin n) (slot : Fin 4) :
    D.reverse.crossingOutgoing c slot = D.crossingOutgoing c slot := by
  simp [crossingOutgoing_def]

/-- The PD-code of the reversed Gauss code, relabelled by `TauCeti.visitHalfEdgeReverse`, is the
reversed PD-code with every crossing read from the opposite slot. -/
private theorem reidemeisterEquiv_toOrientedPDCode_reverse_of_ne_zero (hn : n ≠ 0)
    (D : BasedOrientedGaussCode n) :
    OrientedPDCode.ReidemeisterEquiv D.toOrientedPDCode.reverse
      (D.reverse.toOrientedPDCode.relabel (visitHalfEdgeReverse n) (Equiv.refl _)) := by
  refine OrientedPDCode.reidemeisterEquiv_of_halfEdge_eq_oppositeCrossingSlot Finset.univ
    (fun c s ↦ ?_) ?_ ?_ ?_ ?_
  · simp only [OrientedPDCode.relabel_toPDCode, PDCode.relabel_halfEdge,
      PDCode.crossingBlockEquiv_refl, Equiv.equivCongr_apply_apply, Equiv.refl_symm,
      Equiv.refl_apply, toOrientedPDCode_crossing, OrientedPDCode.reverse_toPDCode,
      Finset.mem_univ, ↓reduceIte, crossingVisit_reverse, crossingOutgoing_reverse,
      visitHalfEdgeReverse_visitHalfEdgeEquiv, Fin.rev_rev, crossingVisit_oppositeCrossingSlot,
      crossingOutgoing_oppositeCrossingSlot]
  · apply Subtype.ext
    refine Equiv.ext fun h ↦ ?_
    obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
    rw [OrientedPDCode.relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val_apply,
      visitHalfEdgeReverse_symm, visitHalfEdgeReverse_visitHalfEdgeEquiv,
      OrientedPDCode.reverse_toPDCode]
    cases b <;> simp
  · funext c
    simp
  · funext h
    obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
    simp
  · simp [hn]

/-- **Reversing a Gauss code reverses its PD-code up to Reidemeister equivalence.** The PD-code of
the reversed Gauss code is the reversed PD-code with its half-edges relabelled by
`TauCeti.visitHalfEdgeReverse` and every crossing read from the opposite slot. -/
theorem reidemeisterEquiv_toOrientedPDCode_reverse (D : BasedOrientedGaussCode n) :
    OrientedPDCode.ReidemeisterEquiv D.reverse.toOrientedPDCode D.toOrientedPDCode.reverse := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h₁ : D.reverse.toOrientedPDCode = OrientedPDCode.empty.adjoinCircle true :=
      OrientedPDCode.unlinkEquiv.symm.injective (by simp)
    have h₂ : D.toOrientedPDCode.reverse = OrientedPDCode.empty.adjoinCircle false :=
      OrientedPDCode.unlinkEquiv.symm.injective (by simp)
    rw [h₁, h₂]
    exact OrientedPDCode.reidemeisterEquiv_adjoinCircle_not _ true
  · exact (OrientedPDCode.reidemeisterEquiv_relabel _ _ _).trans
      (reidemeisterEquiv_toOrientedPDCode_reverse_of_ne_zero hn D).symm

/-- **The PD-code of an unoriented Gauss code is defined up to Reidemeister equivalence and
reversal.** Two oriented Gauss codes with the same unoriented class have PD-codes that are
Reidemeister equivalent, possibly after reversing the orientation of one of them. -/
theorem reidemeisterEquiv_toOrientedPDCode_of_forgetOrientation_eq
    {D E : BasedOrientedGaussCode n} (h : D.forgetOrientation = E.forgetOrientation) :
    OrientedPDCode.ReidemeisterEquiv D.toOrientedPDCode E.toOrientedPDCode ∨
      OrientedPDCode.ReidemeisterEquiv D.toOrientedPDCode E.toOrientedPDCode.reverse := by
  rcases forgetOrientation_eq_iff.1 h with rfl | rfl
  · exact Or.inl (OrientedPDCode.ReidemeisterEquiv.refl _)
  · exact Or.inr (reidemeisterEquiv_toOrientedPDCode_reverse E)

/-- Reversing the based Gauss code of the positive kink only moves its base point: the reversed
traversal meets the under visit first. -/
theorem reverse_positiveKink : positiveKink.reverse = rotateBasepoint 1 positiveKink := by
  apply ext
  · funext i
    simp [visit_rotateBasepoint]
  · funext i
    simp only [over_reverse, over_rotateBasepoint, over_positiveKink]
    revert i
    decide
  · simp [sign_rotateBasepoint]

/-- **The kink diagram is reversible.** The PD-code of the positive kink is Reidemeister
equivalent to its reverse: reversing the Gauss code moves its base point, which relabels the
half-edges of the PD-code, and reverses the PD-code up to Reidemeister equivalence. -/
theorem reidemeisterEquiv_toOrientedPDCode_positiveKink_reverse :
    OrientedPDCode.ReidemeisterEquiv positiveKink.toOrientedPDCode
      positiveKink.toOrientedPDCode.reverse := by
  refine OrientedPDCode.ReidemeisterEquiv.trans ?_
    (reidemeisterEquiv_toOrientedPDCode_reverse positiveKink)
  rw [reverse_positiveKink, toOrientedPDCode_rotateBasepoint]
  exact OrientedPDCode.reidemeisterEquiv_relabel _ _ _

end BasedOrientedGaussCode

end TauCeti
