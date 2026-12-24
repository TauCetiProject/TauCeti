/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.One.Component

/-!
# Over-linking numbers of oriented PD-codes

At a crossing of an oriented PD-code, the over-strand and the under-strand each belong to a
labelled link component, `OrientedPDCode.overComponent` and `OrientedPDCode.underComponent`.
For two components `a` and `b`, the over-linking number `OrientedPDCode.overLinkingNumber D a b`
is the sum of the signs of the crossings at which `a` passes over `b`.

A `PDCode` need not be planar, so this is the over-linking number `lk_{a/b}` of virtual link
diagrams of Goussarov, Polyak and Viro. For a classical link both `lk_{a/b}` and `lk_{b/a}`
extend the usual linking number, but for a non-planar code they can differ, so both orders are
kept; `TauCeti.overLinkingNumber_virtualHopfLinkPDCode_swap` gives an example. The comparison
with the linking number of a planar diagram is not proved here.

Crossing-free circles meet no crossing, so their over-linking numbers vanish. Relabelling
transports over-linking numbers along the induced component bijection, and mirroring negates
them and exchanges the two components. A first Reidemeister move adds a crossing of one
component with itself, so it keeps the over-linking number of any two distinct components.

## Main definitions

* `TauCeti.OrientedPDCode.overComponent`, `TauCeti.OrientedPDCode.underComponent`: the components
  of the over- and under-strand at a crossing.
* `TauCeti.OrientedPDCode.overLinkingNumber`: the signed count of the crossings at which one
  component passes over another.

## Main results

* `TauCeti.OrientedPDCode.overLinkingNumber_inr_left`,
  `TauCeti.OrientedPDCode.overLinkingNumber_inr_right`: crossing-free circles do not link.
* `TauCeti.OrientedPDCode.overLinkingNumber_relabel`: invariance under relabelling.
* `TauCeti.OrientedPDCode.overLinkingNumber_mirror`: the mirror negates and swaps.
* `TauCeti.OrientedPDCode.overLinkingNumber_reidemeisterOne`: invariance of the over-linking
  number of two distinct components under the first Reidemeister move.

## References

* M. Goussarov, M. Polyak and O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045–1068, Sections 1.5 and 1.7 (the invariants `lk_{1/2}` and
  `lk_{2/1}`).
-/

public section

noncomputable section

namespace TauCeti.OrientedPDCode

open Finset PDCode

variable {n m : ℕ}

/-- The component of the over-strand at crossing `i`. The over-strand passes through slot `1`
when `overPair i` is `true` and through slot `0` otherwise. -/
def overComponent (D : OrientedPDCode n) (i : Fin n) : D.Component :=
  .inl (D.crossingComponentOfHalfEdge (D.crossing i (if D.overPair i then 1 else 0)))

/-- The component of the under-strand at crossing `i`. The under-strand passes through slot `0`
when `overPair i` is `true` and through slot `1` otherwise. -/
def underComponent (D : OrientedPDCode n) (i : Fin n) : D.Component :=
  .inl (D.crossingComponentOfHalfEdge (D.crossing i (if D.overPair i then 0 else 1)))

/-- The defining equation of the over-strand component. -/
theorem overComponent_def (D : OrientedPDCode n) (i : Fin n) :
    D.overComponent i =
      .inl (D.crossingComponentOfHalfEdge (D.crossing i (if D.overPair i then 1 else 0))) :=
  (rfl)

/-- The defining equation of the under-strand component. -/
theorem underComponent_def (D : OrientedPDCode n) (i : Fin n) :
    D.underComponent i =
      .inl (D.crossingComponentOfHalfEdge (D.crossing i (if D.overPair i then 0 else 1))) :=
  (rfl)

open Classical in
/-- The over-linking number `lk_{a/b}`: the sum of the signs of the crossings at which the
component `a` passes over the component `b`. -/
def overLinkingNumber (D : OrientedPDCode n) (a b : D.Component) : ℤ :=
  ∑ i with D.overComponent i = a ∧ D.underComponent i = b, D.crossingSign i

open Classical in
/-- The defining equation of the over-linking number. -/
theorem overLinkingNumber_def (D : OrientedPDCode n) (a b : D.Component) :
    D.overLinkingNumber a b =
      ∑ i with D.overComponent i = a ∧ D.underComponent i = b, D.crossingSign i := (rfl)

/-- A crossing-free circle passes over no strand. -/
@[simp]
theorem overLinkingNumber_inr_left (D : OrientedPDCode n)
    (j : Fin D.crossinglessComponentCount) (b : D.Component) :
    D.overLinkingNumber (.inr j) b = 0 := by
  simp [overLinkingNumber, overComponent]

/-- No strand passes over a crossing-free circle. -/
@[simp]
theorem overLinkingNumber_inr_right (D : OrientedPDCode n) (a : D.Component)
    (j : Fin D.crossinglessComponentCount) :
    D.overLinkingNumber a (.inr j) = 0 := by
  simp [overLinkingNumber, underComponent]

section Relabel

variable (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)

/-- Relabelling transports the crossing-bearing component of every half-edge to that of its
image. -/
theorem relabelComponentEquiv_inl_crossingComponentOfHalfEdge (x : Fin (4 * n)) :
    D.relabelComponentEquiv half cross (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl ((D.relabel half cross).crossingComponentOfHalfEdge (half x)) :=
  D.apply_crossingComponentOfHalfEdge (fun c ↦ D.relabelComponentEquiv half cross (.inl c))
    (fun y ↦ .inl ((D.relabel half cross).crossingComponentOfHalfEdge (half y)))
    (fun y ↦ by
      have hy : half (D.edgePair.val y) = (D.relabel half cross).edgePair.val (half y) := by
        simp
      rw [hy, crossingComponentOfHalfEdge_edgePair])
    (fun y ↦ by
      rw [← componentOfOutgoing_def, relabelComponentEquiv_componentOfOutgoing,
        ← inl_crossingComponentOfHalfEdge, relabelOutgoingEquiv_apply]) x

/-- The over-strand component of a relabelled crossing is the transported over-strand component
at the old crossing name. -/
theorem overComponent_relabel (i : Fin m) :
    (D.relabel half cross).overComponent i =
      D.relabelComponentEquiv half cross (D.overComponent (cross.symm i)) := by
  simp only [overComponent, relabelComponentEquiv_inl_crossingComponentOfHalfEdge,
    relabel_toPDCode, PDCode.relabel_overPair, PDCode.crossing_relabel]

/-- The under-strand component of a relabelled crossing is the transported under-strand
component at the old crossing name. -/
theorem underComponent_relabel (i : Fin m) :
    (D.relabel half cross).underComponent i =
      D.relabelComponentEquiv half cross (D.underComponent (cross.symm i)) := by
  simp only [underComponent, relabelComponentEquiv_inl_crossingComponentOfHalfEdge,
    relabel_toPDCode, PDCode.relabel_overPair, PDCode.crossing_relabel]

open Classical in
/-- Relabelling preserves over-linking numbers of the transported components. -/
@[simp]
theorem overLinkingNumber_relabel (a b : D.Component) :
    (D.relabel half cross).overLinkingNumber (D.relabelComponentEquiv half cross a)
        (D.relabelComponentEquiv half cross b) =
      D.overLinkingNumber a b := by
  rw [overLinkingNumber, overLinkingNumber, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv cross.symm _ _ fun i ↦ ?_
  simp only [overComponent_relabel, underComponent_relabel, crossingSign_relabel,
    Equiv.apply_eq_iff_eq]

end Relabel

section Mirror

variable (D : OrientedPDCode n)

/-- Mirroring keeps the crossing-bearing component of every half-edge. -/
theorem mirrorComponentEquiv_inl_crossingComponentOfHalfEdge (x : Fin (4 * n)) :
    D.mirrorComponentEquiv (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl (D.mirror.crossingComponentOfHalfEdge x) :=
  D.apply_crossingComponentOfHalfEdge (fun c ↦ D.mirrorComponentEquiv (.inl c))
    (fun y ↦ .inl (D.mirror.crossingComponentOfHalfEdge y))
    (fun y ↦ by
      have hy : D.edgePair.val y = D.mirror.edgePair.val y := by simp
      rw [hy, crossingComponentOfHalfEdge_edgePair])
    (fun y ↦ by
      rw [← componentOfOutgoing_def, mirrorComponentEquiv_componentOfOutgoing,
        ← inl_crossingComponentOfHalfEdge, mirrorOutgoingEquiv_apply]) x

/-- The over-strand of a mirrored crossing is the old under-strand. -/
theorem overComponent_mirror (i : Fin n) :
    D.mirror.overComponent i = D.mirrorComponentEquiv (D.underComponent i) := by
  cases h : D.overPair i <;>
    simp [overComponent, underComponent, h,
      mirrorComponentEquiv_inl_crossingComponentOfHalfEdge]

/-- The under-strand of a mirrored crossing is the old over-strand. -/
theorem underComponent_mirror (i : Fin n) :
    D.mirror.underComponent i = D.mirrorComponentEquiv (D.overComponent i) := by
  cases h : D.overPair i <;>
    simp [overComponent, underComponent, h,
      mirrorComponentEquiv_inl_crossingComponentOfHalfEdge]

open Classical in
/-- Mirroring negates the over-linking numbers and exchanges the two components:
`lk_{a/b}` of the mirror is `-lk_{b/a}`. -/
@[simp]
theorem overLinkingNumber_mirror (a b : D.Component) :
    D.mirror.overLinkingNumber (D.mirrorComponentEquiv a) (D.mirrorComponentEquiv b) =
      -D.overLinkingNumber b a := by
  rw [overLinkingNumber, overLinkingNumber, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (Finset.filter_congr fun i _ ↦ ?_) fun i _ ↦ D.crossingSign_mirror i
  rw [overComponent_mirror, underComponent_mirror, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq,
    and_comm]

end Mirror

section ReidemeisterOne

variable (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool)

/-- After a first Reidemeister move, the over-strand of an old crossing still belongs to the
transported old over-strand component. -/
theorem overComponent_reidemeisterOne_castSucc (i : Fin n) :
    (D.reidemeisterOne h b).overComponent i.castSucc =
      D.reidemeisterOneComponentEquiv h b (D.overComponent i) := by
  simp [overComponent]

/-- After a first Reidemeister move, the under-strand of an old crossing still belongs to the
transported old under-strand component. -/
theorem underComponent_reidemeisterOne_castSucc (i : Fin n) :
    (D.reidemeisterOne h b).underComponent i.castSucc =
      D.reidemeisterOneComponentEquiv h b (D.underComponent i) := by
  simp [underComponent]

/-- Both strands of the new kink crossing belong to the component of the cut arc. -/
theorem overComponent_reidemeisterOne_last :
    (D.reidemeisterOne h b).overComponent (Fin.last n) =
      D.reidemeisterOneComponentEquiv h b (.inl (D.crossingComponentOfHalfEdge h)) := by
  rw [← Equiv.symm_apply_eq]
  simp [overComponent]

/-- Both strands of the new kink crossing belong to the component of the cut arc. -/
theorem underComponent_reidemeisterOne_last :
    (D.reidemeisterOne h b).underComponent (Fin.last n) =
      D.reidemeisterOneComponentEquiv h b (.inl (D.crossingComponentOfHalfEdge h)) := by
  rw [← Equiv.symm_apply_eq]
  simp [underComponent]

open Classical in
/-- **The first Reidemeister move keeps over-linking numbers of distinct components.** The new
kink crossing joins the cut component to itself, and every old crossing keeps its strands and
its sign. For `a = c` it can fail: a kink on `a` changes the self-crossing count by its sign. -/
theorem overLinkingNumber_reidemeisterOne {a c : D.Component} (hac : a ≠ c) :
    (D.reidemeisterOne h b).overLinkingNumber (D.reidemeisterOneComponentEquiv h b a)
        (D.reidemeisterOneComponentEquiv h b c) =
      D.overLinkingNumber a c := by
  have hlast : ¬((.inl (D.crossingComponentOfHalfEdge h) : D.Component) = a ∧
      (.inl (D.crossingComponentOfHalfEdge h) : D.Component) = c) :=
    fun hx ↦ hac (hx.1.symm.trans hx.2)
  rw [overLinkingNumber, overLinkingNumber, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_castSucc]
  simp only [overComponent_reidemeisterOne_castSucc, underComponent_reidemeisterOne_castSucc,
    crossingSign_reidemeisterOne_castSucc, overComponent_reidemeisterOne_last,
    underComponent_reidemeisterOne_last, Equiv.apply_eq_iff_eq, hlast, ↓reduceIte, add_zero]

end ReidemeisterOne

end TauCeti.OrientedPDCode
