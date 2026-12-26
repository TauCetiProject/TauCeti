/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Oriented.Component
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.One.Basic

/-!
# Component transport across an arc first Reidemeister move

`OrientedPDCode.reidemeisterOneComponentEquiv` tracks individual link components when
inserting a kink into an arc. Every old half-edge stays on its original component,
all four slots of the kink belong to the component of the cut arc, and each
crossing-free circle keeps its label. Both orientations of the cut arc and both
over-strand choices are included. The directed successor follows the kink in three steps
and stays unchanged elsewhere. `CrossinglessLabeling.cast` keeps the orientation at each
unchanged label. The correspondence holds for arbitrary native codes.

The component bijection commutes with orientation reversal: reversing after inserting
the kink transports components exactly as inserting the same kink after reversing does
(`OrientedPDCode.reverseComponentEquiv_reidemeisterOneComponentEquiv`), the two resulting codes
being equal by `OrientedPDCode.reverse_reidemeisterOne`.

The construction collapses the new kink to its cut arc on outgoing traversal
classes. The native component-count theorem proves that this explicit surjective
collapse is a bijection. The inverse is the component transport for kink insertion;
its identity and inverse-composition laws are the native `Equiv` laws.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory*, Chapter 1
  (the first Reidemeister move).
* M. Mastin, *Links and Planar Diagram Codes*, Definitions 2–3
  (oriented component traversal).
-/

public section

noncomputable section

namespace TauCeti.OrientedPDCode

open Equiv Equiv.Perm PDCode

variable {n : ℕ} (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool)

private def collapseHalfEdge (x : Fin (4 * (n + 1))) : D.CrossingComponent :=
  Sum.elim D.crossingComponentOfHalfEdge (fun _ ↦ D.crossingComponentOfHalfEdge h)
    ((halfEdgeSuccEquiv n).symm x)

private theorem collapseHalfEdge_crossingTurn (x : Fin (4 * (n + 1))) :
    collapseHalfEdge D h ((D.reidemeisterOne h b).crossingTurn x) =
      collapseHalfEdge D h x := by
  obtain ⟨x | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x <;>
    simp [collapseHalfEdge, crossingTurn_eq_permCongr_sumCongr
      (D.toPDCode.reidemeisterOne_halfEdge h b), Equiv.permCongr_apply]

private theorem collapseHalfEdge_edgePair (x : Fin (4 * (n + 1))) :
    collapseHalfEdge D h ((D.reidemeisterOne h b).edgePair.val x) =
      collapseHalfEdge D h x := by
  obtain ⟨x | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
  · by_cases hx : x = h
    · subst x
      simp [collapseHalfEdge]
    · by_cases hx' : x = D.edgePair.val h
      · subst x
        simp [collapseHalfEdge]
      · simp [collapseHalfEdge, PDCode.reidemeisterOne_edgePair_inl_of_ne, hx, hx']
  · fin_cases s <;> simp [collapseHalfEdge]

private def collapseCrossingComponent : (D.reidemeisterOne h b).CrossingComponent →
    D.CrossingComponent :=
  (D.reidemeisterOne h b).liftCrossingComponent (collapseHalfEdge D h)
    (collapseHalfEdge_crossingTurn D h b) (collapseHalfEdge_edgePair D h b)

private theorem collapseCrossingComponent_surjective :
    Function.Surjective (collapseCrossingComponent D h b) := by
  intro c
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.mk_surjective c
  refine ⟨(D.reidemeisterOne h b).crossingComponentOfHalfEdge
    (halfEdgeSuccEquiv n (.inl x)), ?_⟩
  rw [collapseCrossingComponent, liftCrossingComponent_crossingComponentOfHalfEdge]
  simpa [collapseHalfEdge] using D.crossingComponentOfHalfEdge_of_outgoing x hx

private def collapseCrossingComponentEquiv :
    (D.reidemeisterOne h b).CrossingComponent ≃ D.CrossingComponent :=
  Equiv.ofBijective (collapseCrossingComponent D h b)
    ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨collapseCrossingComponent_surjective D h b, by simp⟩)

/-- Inserting a kink into an arc transports every old component by inclusion and
keeps the individual crossing-free labels fixed. Its inverse collapses the kink
into the component containing the cut arc. -/
def reidemeisterOneComponentEquiv : D.Component ≃ (D.reidemeisterOne h b).Component :=
  Equiv.sumCongr (collapseCrossingComponentEquiv D h b).symm (finCongr (by simp))

/-- Under kink removal, every old half-edge recovers its original component. -/
@[simp] theorem reidemeisterOneComponentEquiv_symm_inl_halfEdge (x : Fin (4 * n)) :
    (D.reidemeisterOneComponentEquiv h b).symm
        (.inl ((D.reidemeisterOne h b).crossingComponentOfHalfEdge
          (halfEdgeSuccEquiv n (.inl x)))) =
      .inl (D.crossingComponentOfHalfEdge x) := by
  simp [reidemeisterOneComponentEquiv, collapseCrossingComponentEquiv,
    collapseCrossingComponent, collapseHalfEdge]

/-- Inserting a kink preserves the component represented by each old half-edge,
including incoming half-edges. -/
@[simp] theorem reidemeisterOneComponentEquiv_inl_halfEdge (x : Fin (4 * n)) :
    D.reidemeisterOneComponentEquiv h b (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl ((D.reidemeisterOne h b).crossingComponentOfHalfEdge
        (halfEdgeSuccEquiv n (.inl x))) := by
  apply (D.reidemeisterOneComponentEquiv h b).symm.injective
  simp

/-- An old outgoing representative is transported to its included half-edge. -/
@[simp] theorem reidemeisterOneComponentEquiv_componentOfOutgoing
    (x : {x : Fin (4 * n) // D.orientation x = true}) :
    D.reidemeisterOneComponentEquiv h b (D.componentOfOutgoing x) =
      (D.reidemeisterOne h b).componentOfOutgoing
        ⟨halfEdgeSuccEquiv n (.inl x.val), by simpa using x.property⟩ := by
  simpa only [← inl_crossingComponentOfHalfEdge] using
    D.reidemeisterOneComponentEquiv_inl_halfEdge h b x.val

/-- Every slot of the new kink belongs to the component of the cut arc. -/
@[simp] theorem reidemeisterOneComponentEquiv_symm_inl_new (s : Fin 4) :
    (D.reidemeisterOneComponentEquiv h b).symm
        (.inl ((D.reidemeisterOne h b).crossingComponentOfHalfEdge
          (halfEdgeSuccEquiv n (.inr s)))) =
      .inl (D.crossingComponentOfHalfEdge h) := by
  simp [reidemeisterOneComponentEquiv, collapseCrossingComponentEquiv,
    collapseCrossingComponent, collapseHalfEdge]

/-- Inserting a kink preserves each labelled crossing-free component. -/
@[simp] theorem reidemeisterOneComponentEquiv_inr (i : Fin D.crossinglessComponentCount) :
    D.reidemeisterOneComponentEquiv h b (.inr i) = .inr (finCongr (by simp) i) := (rfl)

/-- Removing a kink preserves each labelled crossing-free component. -/
@[simp] theorem reidemeisterOneComponentEquiv_symm_inr
    (i : Fin (D.reidemeisterOne h b).crossinglessComponentCount) :
    (D.reidemeisterOneComponentEquiv h b).symm (.inr i) = .inr (finCongr (by simp) i) := (rfl)

/-- On old half-edges the directed successor takes three steps across the inserted kink and one
step elsewhere. In particular, on outgoing half-edges this follows the original orientation. -/
theorem componentPerm_iterate_reidemeisterOne (x : Fin (4 * n)) :
    ((D.reidemeisterOne h b).toPDCode.componentPerm ^[
        if x = h ∨ x = D.edgePair.val h then 3 else 1])
        (halfEdgeSuccEquiv n (.inl x)) =
      halfEdgeSuccEquiv n (.inl (D.toPDCode.componentPerm x)) := by
  have hturn := crossingTurn_eq_permCongr_sumCongr (D.toPDCode.reidemeisterOne_halfEdge h b)
  rcases eq_or_ne x h with rfl | hx
  · simp [Function.iterate_succ_apply', hturn, Equiv.permCongr_apply,
      oppositeCrossingSlot_apply]
  rcases eq_or_ne x (D.edgePair.val h) with rfl | hx'
  · simp [Function.iterate_succ_apply', hturn, Equiv.permCongr_apply,
      oppositeCrossingSlot_apply]
  · simp [hx, hx', PDCode.reidemeisterOne_edgePair_inl_of_ne, hturn, Equiv.permCongr_apply]

/-- **Kink insertion commutes with orientation reversal on components.** Inserting a kink and then
reversing every component sends each component where reversing first and then inserting the same
kink does, the two codes being equal by `OrientedPDCode.reverse_reidemeisterOne`. -/
theorem reverseComponentEquiv_reidemeisterOneComponentEquiv (c : D.Component) :
    (D.reidemeisterOne h b).reverseComponentEquiv (D.reidemeisterOneComponentEquiv h b c) =
      componentEquivOfEq (D.reverse_reidemeisterOne h b).symm
        (D.reverse.reidemeisterOneComponentEquiv h b (D.reverseComponentEquiv c)) := by
  rcases D.component_cases_halfEdge c with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> simp

end TauCeti.OrientedPDCode
