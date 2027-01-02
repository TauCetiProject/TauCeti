/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.KnotTheory.PDCode.Oriented.DisjointUnion
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.One.Component
public import TauCeti.KnotTheory.PDCode.Oriented.ReverseComponents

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

Reversing every component keeps every crossing sign, hence every over-linking number. Reversing
only some components changes the sign of exactly the crossings between a reversed and a kept
component, so it negates the over-linking numbers of such pairs and keeps all others, including
the self-over-linking numbers. In a disjoint union no crossing involves both summands, so the
matrix of over-linking numbers, indexed by the components of the two summands, is the block
diagonal sum of the matrices of the summands: the diagrammatic form of the fact that a split
union of links has the orthogonal sum of the linking matrices of its parts.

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
* `TauCeti.OrientedPDCode.overLinkingNumber_reidemeisterOne_eq`: the change under a first
  Reidemeister move, including the self-crossing case.
* `TauCeti.OrientedPDCode.overLinkingNumber_reidemeisterOne`: invariance for two distinct
  components.
* `TauCeti.OrientedPDCode.overLinkingNumber_reverse`: invariance under reversing every
  component.
* `TauCeti.OrientedPDCode.overLinkingNumber_reverseComponents`: reversing some components negates
  the over-linking numbers of a reversed and a kept component and keeps the others.
* `TauCeti.OrientedPDCode.overLinkingNumber_disjointUnion_inl_inl`,
  `TauCeti.OrientedPDCode.overLinkingNumber_disjointUnion_inr_inr`,
  `TauCeti.OrientedPDCode.overLinkingNumber_disjointUnion_inl_inr`,
  `TauCeti.OrientedPDCode.overLinkingNumber_disjointUnion_inr_inl`: over-linking numbers in a
  disjoint union.
* `TauCeti.OrientedPDCode.reindex_overLinkingNumber_disjointUnion_eq_fromBlocks`: the
  over-linking matrix of a disjoint union is block diagonal.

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

/-- The over-strand component of a relabelled crossing is the transported over-strand component
at the old crossing name. -/
@[simp]
theorem overComponent_relabel (i : Fin m) :
    (D.relabel half cross).overComponent i =
      D.relabelComponentEquiv half cross (D.overComponent (cross.symm i)) := by
  simp only [overComponent, relabelComponentEquiv_inl_crossingComponentOfHalfEdge,
    relabel_toPDCode, PDCode.relabel_overPair, PDCode.crossing_relabel]

/-- The under-strand component of a relabelled crossing is the transported under-strand
component at the old crossing name. -/
@[simp]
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

/-- The over-strand of a mirrored crossing is the old under-strand. -/
@[simp]
theorem overComponent_mirror (i : Fin n) :
    D.mirror.overComponent i = D.mirrorComponentEquiv (D.underComponent i) := by
  cases h : D.overPair i <;>
    simp [overComponent, underComponent, h,
      mirrorComponentEquiv_inl_crossingComponentOfHalfEdge]

/-- The under-strand of a mirrored crossing is the old over-strand. -/
@[simp]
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
@[simp]
theorem overComponent_reidemeisterOne_castSucc (i : Fin n) :
    (D.reidemeisterOne h b).overComponent i.castSucc =
      D.reidemeisterOneComponentEquiv h b (D.overComponent i) := by
  simp [overComponent]

/-- After a first Reidemeister move, the under-strand of an old crossing still belongs to the
transported old under-strand component. -/
@[simp]
theorem underComponent_reidemeisterOne_castSucc (i : Fin n) :
    (D.reidemeisterOne h b).underComponent i.castSucc =
      D.reidemeisterOneComponentEquiv h b (D.underComponent i) := by
  simp [underComponent]

/-- The over-strand of the new kink crossing belongs to the transported component of the cut arc. -/
@[simp]
theorem overComponent_reidemeisterOne_last :
    (D.reidemeisterOne h b).overComponent (Fin.last n) =
      D.reidemeisterOneComponentEquiv h b (.inl (D.crossingComponentOfHalfEdge h)) := by
  rw [← Equiv.symm_apply_eq]
  simp [overComponent]

/-- The under-strand of the new kink crossing belongs to the transported component of the cut
arc. -/
@[simp]
theorem underComponent_reidemeisterOne_last :
    (D.reidemeisterOne h b).underComponent (Fin.last n) =
      D.reidemeisterOneComponentEquiv h b (.inl (D.crossingComponentOfHalfEdge h)) := by
  rw [← Equiv.symm_apply_eq]
  simp [underComponent]

open Classical in
/-- A first Reidemeister move changes only the self-over-linking number of the cut component, by
the sign of the new crossing. -/
theorem overLinkingNumber_reidemeisterOne_eq (a c : D.Component) :
    (D.reidemeisterOne h b).overLinkingNumber (D.reidemeisterOneComponentEquiv h b a)
        (D.reidemeisterOneComponentEquiv h b c) =
      D.overLinkingNumber a c +
        if (.inl (D.crossingComponentOfHalfEdge h) : D.Component) = a ∧
            (.inl (D.crossingComponentOfHalfEdge h) : D.Component) = c then
          if b then 1 else -1
        else 0 := by
  -- Old crossings contribute the original sum; the new crossing contributes only when both
  -- selected components are the cut component.
  rw [overLinkingNumber, overLinkingNumber, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_castSucc]
  simp only [overComponent_reidemeisterOne_castSucc, underComponent_reidemeisterOne_castSucc,
    crossingSign_reidemeisterOne_castSucc, overComponent_reidemeisterOne_last,
    underComponent_reidemeisterOne_last, crossingSign_reidemeisterOne_last,
    Equiv.apply_eq_iff_eq]

open Classical in
/-- **The first Reidemeister move keeps over-linking numbers of distinct components.** For
`a = c` it can fail: a kink on `a` changes the self-crossing count by its sign. -/
theorem overLinkingNumber_reidemeisterOne {a c : D.Component} (hac : a ≠ c) :
    (D.reidemeisterOne h b).overLinkingNumber (D.reidemeisterOneComponentEquiv h b a)
        (D.reidemeisterOneComponentEquiv h b c) =
      D.overLinkingNumber a c := by
  have hlast : ¬((.inl (D.crossingComponentOfHalfEdge h) : D.Component) = a ∧
      (.inl (D.crossingComponentOfHalfEdge h) : D.Component) = c) :=
    fun hx ↦ hac (hx.1.symm.trans hx.2)
  rw [D.overLinkingNumber_reidemeisterOne_eq h b, ite_eq_right hlast, add_zero]

end ReidemeisterOne

section Reverse

variable (D : OrientedPDCode n)

/-- Reversing every component keeps the over-strand of each crossing on its component. -/
@[simp]
theorem overComponent_reverse (i : Fin n) :
    D.reverse.overComponent i = D.reverseComponentEquiv (D.overComponent i) := by
  simp [overComponent]

/-- Reversing every component keeps the under-strand of each crossing on its component. -/
@[simp]
theorem underComponent_reverse (i : Fin n) :
    D.reverse.underComponent i = D.reverseComponentEquiv (D.underComponent i) := by
  simp [underComponent]

open Classical in
/-- Reversing every component keeps all over-linking numbers. -/
@[simp]
theorem overLinkingNumber_reverse (a b : D.Component) :
    D.reverse.overLinkingNumber (D.reverseComponentEquiv a) (D.reverseComponentEquiv b) =
      D.overLinkingNumber a b := by
  simp only [overLinkingNumber, overComponent_reverse, underComponent_reverse,
    crossingSign_reverse, Equiv.apply_eq_iff_eq]

end Reverse

section ReverseComponents

variable (D : OrientedPDCode n) (S : D.CrossingComponent → Bool)

/-- Reversing the selected components keeps the over-strand of each crossing on its
component. -/
@[simp]
theorem overComponent_reverseComponents (i : Fin n) :
    (D.reverseComponents S).overComponent i =
      D.reverseComponentsComponentEquiv S (D.overComponent i) := by
  simp [overComponent]

/-- Reversing the selected components keeps the under-strand of each crossing on its
component. -/
@[simp]
theorem underComponent_reverseComponents (i : Fin n) :
    (D.reverseComponents S).underComponent i =
      D.reverseComponentsComponentEquiv S (D.underComponent i) := by
  simp [underComponent]

/-- The strands at slots `0` and `1` of a crossing are its over- and under-strand, in some order,
so a function of crossing-bearing components takes equal values on them exactly when it takes
equal values on the over- and under-strand components. -/
private theorem apply_crossing_zero_eq_apply_crossing_one_iff {α : Type*}
    (f : D.CrossingComponent → α) {i : Fin n} {a b : D.CrossingComponent}
    (ha : D.overComponent i = .inl a) (hb : D.underComponent i = .inl b) :
    f (D.crossingComponentOfHalfEdge (D.crossing i 0)) =
        f (D.crossingComponentOfHalfEdge (D.crossing i 1)) ↔ f a = f b := by
  cases h : D.overPair i <;>
    simp only [overComponent, underComponent, h, Bool.false_eq_true, ↓reduceIte,
      Sum.inl.injEq] at ha hb <;>
    simp only [ha, hb, eq_comm]

open Classical in
/-- **Reversing components changes the sign of mixed over-linking numbers.** After reversing the
components selected by `S`, the over-linking number of two crossing-bearing components is kept
when both or neither are selected, and negated when exactly one is. In particular the
self-over-linking numbers are kept. -/
@[simp]
theorem overLinkingNumber_reverseComponents (a b : D.CrossingComponent) :
    (D.reverseComponents S).overLinkingNumber
        (.inl (D.reverseComponentsCrossingComponentEquiv S a))
        (.inl (D.reverseComponentsCrossingComponentEquiv S b)) =
      if S a = S b then D.overLinkingNumber (.inl a) (.inl b)
      else -D.overLinkingNumber (.inl a) (.inl b) := by
  rw [← reverseComponentsComponentEquiv_inl, ← reverseComponentsComponentEquiv_inl,
    overLinkingNumber, overLinkingNumber]
  simp only [overComponent_reverseComponents, underComponent_reverseComponents,
    Equiv.apply_eq_iff_eq]
  split_ifs with hab
  · refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨ha, hb⟩ := (mem_filter.1 hi).2
    simp only [crossingSign_reverseComponents,
      (D.apply_crossing_zero_eq_apply_crossing_one_iff S ha hb).2 hab, ↓reduceIte]
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨ha, hb⟩ := (mem_filter.1 hi).2
    simp only [crossingSign_reverseComponents,
      mt (D.apply_crossing_zero_eq_apply_crossing_one_iff S ha hb).1 hab, ↓reduceIte]

end ReverseComponents

section DisjointUnion

variable (D : OrientedPDCode n) (E : OrientedPDCode m)

/-- The over-strand of a crossing of the first summand lies on the included component of `D`. -/
@[simp]
theorem overComponent_disjointUnion_castAdd (i : Fin n) :
    (D.disjointUnion E).overComponent (Fin.castAdd m i) =
      (D.disjointUnionComponentEquiv E).symm (.inl (D.overComponent i)) := by
  simp [overComponent]

/-- The under-strand of a crossing of the first summand lies on the included component of `D`. -/
@[simp]
theorem underComponent_disjointUnion_castAdd (i : Fin n) :
    (D.disjointUnion E).underComponent (Fin.castAdd m i) =
      (D.disjointUnionComponentEquiv E).symm (.inl (D.underComponent i)) := by
  simp [underComponent]

/-- The over-strand of a crossing of the second summand lies on the included component of
`E`. -/
@[simp]
theorem overComponent_disjointUnion_natAdd (i : Fin m) :
    (D.disjointUnion E).overComponent (Fin.natAdd n i) =
      (D.disjointUnionComponentEquiv E).symm (.inr (E.overComponent i)) := by
  simp [overComponent]

/-- The under-strand of a crossing of the second summand lies on the included component of
`E`. -/
@[simp]
theorem underComponent_disjointUnion_natAdd (i : Fin m) :
    (D.disjointUnion E).underComponent (Fin.natAdd n i) =
      (D.disjointUnionComponentEquiv E).symm (.inr (E.underComponent i)) := by
  simp [underComponent]

open Classical in
/-- Over-linking numbers of two components of the first summand are those computed in `D`. -/
@[simp]
theorem overLinkingNumber_disjointUnion_inl_inl (a b : D.Component) :
    (D.disjointUnion E).overLinkingNumber ((D.disjointUnionComponentEquiv E).symm (.inl a))
        ((D.disjointUnionComponentEquiv E).symm (.inl b)) =
      D.overLinkingNumber a b := by
  rw [overLinkingNumber, overLinkingNumber, sum_filter, sum_filter, Fin.sum_univ_add]
  simp

open Classical in
/-- Over-linking numbers of two components of the second summand are those computed in `E`. -/
@[simp]
theorem overLinkingNumber_disjointUnion_inr_inr (a b : E.Component) :
    (D.disjointUnion E).overLinkingNumber ((D.disjointUnionComponentEquiv E).symm (.inr a))
        ((D.disjointUnionComponentEquiv E).symm (.inr b)) =
      E.overLinkingNumber a b := by
  rw [overLinkingNumber, overLinkingNumber, sum_filter, sum_filter, Fin.sum_univ_add]
  simp

open Classical in
/-- The over-linking number of a component of the first summand over a component of the second
is zero, as no crossing involves both summands. -/
@[simp]
theorem overLinkingNumber_disjointUnion_inl_inr (a : D.Component) (b : E.Component) :
    (D.disjointUnion E).overLinkingNumber ((D.disjointUnionComponentEquiv E).symm (.inl a))
        ((D.disjointUnionComponentEquiv E).symm (.inr b)) = 0 := by
  rw [overLinkingNumber, sum_filter, Fin.sum_univ_add]
  simp

open Classical in
/-- The over-linking number of a component of the second summand over a component of the first
is zero, as no crossing involves both summands. -/
@[simp]
theorem overLinkingNumber_disjointUnion_inr_inl (a : E.Component) (b : D.Component) :
    (D.disjointUnion E).overLinkingNumber ((D.disjointUnionComponentEquiv E).symm (.inr a))
        ((D.disjointUnionComponentEquiv E).symm (.inl b)) = 0 := by
  rw [overLinkingNumber, sum_filter, Fin.sum_univ_add]
  simp

/-- **The over-linking matrix of a disjoint union is block diagonal.** Indexed by the components
of the two summands, the matrix of over-linking numbers of `D.disjointUnion E` is the orthogonal
sum of those of `D` and `E`. -/
theorem reindex_overLinkingNumber_disjointUnion_eq_fromBlocks :
    Matrix.reindex (D.disjointUnionComponentEquiv E) (D.disjointUnionComponentEquiv E)
        (Matrix.of (D.disjointUnion E).overLinkingNumber) =
      Matrix.fromBlocks (Matrix.of D.overLinkingNumber) 0 0 (Matrix.of E.overLinkingNumber) := by
  ext (a | a) (b | b) <;> simp

end DisjointUnion

end TauCeti.OrientedPDCode
