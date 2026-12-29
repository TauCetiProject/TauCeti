/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PermutationTriple.Mirror
public import TauCeti.KnotTheory.PDCode.Kauffman
public import TauCeti.KnotTheory.PDCode.Oriented.Component
public import TauCeti.KnotTheory.PDCode.Planar
public import TauCeti.KnotTheory.PDCode.RotateCrossing

/-!
# Reflecting the plane of a PD-code

A PD-code lists the four half-edges at each crossing counterclockwise (the convention of
`TauCeti.PDCode`). Reflecting the plane of the diagram in a line reverses this cyclic order while
keeping which strand passes over, so it is recorded by reading every crossing clockwise:
`TauCeti.PDCode.reflectPlane D` has in slot `k` of crossing `i` the half-edge in slot `-k` of `D`.
The opposite-slot strands, and so the over-pair
indicator, are unchanged.

This is a different operation from `TauCeti.PDCode.mirror`, which keeps the plane and changes
every crossing. Both negate every crossing sign of an oriented code, and for a classical diagram
they give isotopic links: their composite turns the diagram over, a rotation by `π` about a line in
the plane. For a code that is not planar, a virtual diagram, the two may differ, because a virtual
knot cannot in general be turned over (Goussarov--Polyak--Viro, Section 1.5). A based oriented
Gauss code records over/under data and signs but no plane, and its mirror
`TauCeti.BasedOrientedGaussCode.mirror`, which keeps the over/under data and negates the signs,
corresponds to this reflection rather than to the crossing change
(`TauCeti.BasedOrientedGaussCode.toOrientedPDCode_mirror`).

The reflection inverts the counterclockwise rotation of the slots, so the permutation triple of its
underlying graph is the mirror triple `TauCeti.PermutationTriple.mirror`, up to relabelling. It
therefore keeps the faces, the connected components of the underlying graph and planarity. It keeps
the passage through each crossing to the opposite slot, and so the link components. It exchanges the
two local smoothings at every crossing exactly as the crossing change does. Its Kauffman bracket is
therefore that of the original code at the inverse unit, and agrees with that of the mirror at the
same unit. The writhes also agree, so the normalized brackets agree.

## Main definitions

* `TauCeti.PDCode.reflectPlane`: read every crossing of a PD-code clockwise.
* `TauCeti.OrientedPDCode.reflectPlane`: the same for an oriented PD-code.
* `TauCeti.OrientedPDCode.reflectPlaneComponentEquiv`: the labelled component bijection across the
  reflection.

## Main results

* `TauCeti.PDCode.crossingRotation_reflectPlane`: the reflection inverts the crossing rotation.
* `TauCeti.PDCode.toPermutationTriple_reflectPlane`: the permutation triple of the reflection is
  the mirror triple, relabelled by the arc matching.
* `TauCeti.PDCode.faceCount_reflectPlane` and `TauCeti.PDCode.isPlanar_reflectPlane`: it keeps
  the number of faces and planarity.
* `TauCeti.PDCode.componentCount_reflectPlane`: it keeps the number of components.
* `TauCeti.PDCode.kauffmanBracket_reflectPlane`: it inverts the unit of the Kauffman bracket.
* `TauCeti.OrientedPDCode.crossingSign_reflectPlane` and
  `TauCeti.OrientedPDCode.writhe_reflectPlane`: it negates every crossing sign and the writhe.
* `TauCeti.OrientedPDCode.normalizedKauffmanBracket_reflectPlane`: its normalized bracket is that
  of the mirror.

## Implementation notes

The component transport below is modelled on the existing crossing-rotation formalization
`TauCeti.KnotTheory.PDCode.RotateCrossing`, and in particular on
`TauCeti.OrientedPDCode.rotateCrossingComponentEquiv`: the labelled component bijection
`TauCeti.OrientedPDCode.reflectPlaneComponentEquiv` and its transport lemmas follow that
template, with the slot rotation replaced by the slot reflection.

## References

* M. Goussarov, M. Polyak, O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045-1068, Section 1.5 (turning a classical diagram over reverses every
  arrow of its Gauss diagram and keeps the signs; a virtual knot cannot be turned over).
-/

public section

namespace TauCeti

open Equiv Equiv.Perm

namespace PDCode

variable {n : ℕ}

/-- Reflect the plane of a PD-code: read every crossing clockwise, so that slot `k` of crossing
`i` holds the half-edge in slot `-k` of `D`. The opposite-slot strands and the over-pair indicators
are unchanged, so the same strand passes over at every crossing. -/
def reflectPlane (D : PDCode n) : PDCode n where
  halfEdge := D.halfEdge * (crossingSlotEquiv n).permCongr (prodCongrRight fun _ ↦ Equiv.neg _)
  edgePair := D.edgePair
  crossinglessComponentCount := D.crossinglessComponentCount
  overPair := D.overPair

section ReflectPlane

variable (D : PDCode n)

/-- Slot `k` of a crossing of the reflected code is slot `-k` of the same crossing of `D`. -/
@[simp] theorem reflectPlane_halfEdge_apply (i : Fin n) (slot : Fin 4) :
    D.reflectPlane.halfEdge (crossingSlotEquiv n (i, slot)) =
      D.halfEdge (crossingSlotEquiv n (i, -slot)) := by
  simp [reflectPlane, Perm.mul_apply, Equiv.permCongr_apply]

/-- The reflected half-edge in a slot is the original half-edge in the negated slot. -/
theorem crossing_reflectPlane (i : Fin n) (slot : Fin 4) :
    D.reflectPlane.crossing i slot = D.crossing i (-slot) := by
  simp only [crossing_apply, reflectPlane_halfEdge_apply]

/-- The reflection keeps the arcs. -/
@[simp] theorem reflectPlane_edgePair : D.reflectPlane.edgePair = D.edgePair := (rfl)

/-- The reflection keeps the crossing-free circles. -/
@[simp] theorem reflectPlane_crossinglessComponentCount :
    D.reflectPlane.crossinglessComponentCount = D.crossinglessComponentCount := (rfl)

/-- The reflection keeps the over-pair indicators. -/
@[simp] theorem reflectPlane_overPair : D.reflectPlane.overPair = D.overPair := (rfl)

/-- Reflection preserves over/under status at each slot index. -/
@[simp] theorem isOver_reflectPlane (i : Fin n) (slot : Fin 4) :
    D.reflectPlane.isOver i slot = D.isOver i slot := by
  simp only [isOver_def, reflectPlane_overPair]

/-- Plane reflection commutes with relabelling the half-edges and crossings. -/
@[simp] theorem reflectPlane_relabel {m : ℕ} (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    (D.relabel half cross).reflectPlane = D.reflectPlane.relabel half cross := by
  ext1
  · refine Equiv.ext fun x ↦ ?_
    obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv m).surjective x
    simpa only [crossing_apply] using
      (show (D.relabel half cross).reflectPlane.crossing i slot =
          (D.reflectPlane.relabel half cross).crossing i slot by
        simp only [crossing_reflectPlane, crossing_relabel])
  · simp
  · simp
  · funext i
    simp

/-- Reflecting the plane twice gives the original code. -/
@[simp] theorem reflectPlane_reflectPlane : D.reflectPlane.reflectPlane = D := by
  ext1
  · ext x
    obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
    simp
  · rfl
  · rfl
  · rfl

/-- Rotating a crossing before reflection is cancelled by rotating it again after reflection. -/
@[simp] theorem rotateCrossing_reflectPlane_rotateCrossing (i : Fin n) :
    ((D.rotateCrossing i).reflectPlane).rotateCrossing i = D.reflectPlane := by
  ext1
  · refine Equiv.ext fun x ↦ ?_
    obtain ⟨⟨j, slot⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
    by_cases hj : j = i
    · subst hj
      simp [add_assoc]
    · simp [hj]
  · simp
  · simp
  · funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- Reflecting the plane is an involution on PD-codes. -/
theorem reflectPlane_involutive : Function.Involutive (reflectPlane (n := n)) :=
  reflectPlane_reflectPlane

/-- Reflecting the plane commutes with changing every crossing. -/
@[simp] theorem mirror_reflectPlane : D.reflectPlane.mirror = D.mirror.reflectPlane := by
  ext1
  · simp [reflectPlane]
  · simp
  · simp
  · funext i
    simp

/-- The reflection inverts the counterclockwise rotation of the slots at every crossing. -/
@[simp] theorem crossingRotation_reflectPlane :
    D.reflectPlane.crossingRotation = D.crossingRotation⁻¹ := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨x, rfl⟩ := D.reflectPlane.halfEdge.surjective h
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [crossingRotation_crossing, crossing_apply, reflectPlane_halfEdge_apply,
    reflectPlane_halfEdge_apply, eq_comm, Perm.inv_eq_iff_eq, crossingRotation_crossing,
    crossing_apply, neg_add, neg_add_cancel_right]

/-- **The permutation triple of the reflected code is the mirror triple of `D`**, relabelled by
the arc matching: inverting the crossing rotation is the mirror involution
`TauCeti.PermutationTriple.mirror` of the underlying graph. -/
theorem toPermutationTriple_reflectPlane :
    D.reflectPlane.toPermutationTriple = D.edgePair.val • D.toPermutationTriple.mirror := by
  refine PermutationTriple.ext_of_two (Equiv.ext fun h ↦ ?_) (Equiv.ext fun h ↦ ?_) <;>
    simp [Perm.mul_apply]

/-- The reflection keeps the number of faces: the Euler characteristics of the underlying graphs
agree. -/
@[simp] theorem faceCount_reflectPlane : D.reflectPlane.faceCount = D.faceCount := by
  have h := congrArg PermutationTriple.eulerChar D.toPermutationTriple_reflectPlane
  rw [PermutationTriple.eulerChar_smul, PermutationTriple.eulerChar_mirror,
    eulerChar_toPermutationTriple, eulerChar_toPermutationTriple] at h
  omega

/-- The reflection keeps the monodromy group of the underlying graph, and so its connected
components. -/
@[simp] theorem monodromyGroup_toPermutationTriple_reflectPlane :
    D.reflectPlane.toPermutationTriple.monodromyGroup = D.toPermutationTriple.monodromyGroup := by
  rw [toPermutationTriple_reflectPlane]
  refine (PermutationTriple.mem_normalizer_iff_monodromyGroup_smul_eq.mp
    (Subgroup.le_normalizer ?_)).trans D.toPermutationTriple.monodromyGroup_mirror
  rw [PermutationTriple.monodromyGroup_mirror]
  exact D.edgePair_mem_monodromyGroup

/-- **The reflection keeps planarity.** -/
@[simp] theorem isPlanar_reflectPlane : D.reflectPlane.IsPlanar ↔ D.IsPlanar := by
  rw [isPlanar_def, isPlanar_def, toPermutationTriple_reflectPlane,
    PermutationTriple.eulerChar_smul, PermutationTriple.eulerChar_mirror,
    PermutationTriple.card_monodromyOrbit_smul, PermutationTriple.MonodromyOrbit,
    PermutationTriple.MonodromyOrbit, PermutationTriple.monodromyGroup_mirror]

/-- The reflection keeps the passage through each crossing to the opposite slot. -/
@[simp] theorem crossingTurn_reflectPlane : D.reflectPlane.crossingTurn = D.crossingTurn := by
  ext h
  obtain ⟨x, rfl⟩ := D.reflectPlane.halfEdge.surjective h
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [crossingTurn_crossing, crossing_apply, reflectPlane_halfEdge_apply,
    reflectPlane_halfEdge_apply, crossingTurn_crossing, crossing_apply,
    Fin.neg_oppositeCrossingSlot]

/-- The reflection keeps the component traversal. -/
@[simp] theorem componentPerm_reflectPlane : D.reflectPlane.componentPerm = D.componentPerm := by
  simp [componentPerm_def]

/-- The reflection keeps the number of components containing crossings. -/
@[simp] theorem crossingComponentCount_reflectPlane :
    D.reflectPlane.crossingComponentCount = D.crossingComponentCount := by
  simp [crossingComponentCount_def]

/-- The reflection keeps the number of components. -/
@[simp] theorem componentCount_reflectPlane :
    D.reflectPlane.componentCount = D.componentCount := by
  simp [componentCount_eq]

/-- Smoothing the reflected code by a family of local smoothings is smoothing `D` by the family
with the other local smoothing at every crossing. -/
@[simp] theorem smoothingTurn_reflectPlane (b : Fin n → Bool) :
    D.reflectPlane.smoothingTurn b = D.smoothingTurn fun i ↦ !(b i) := by
  ext h
  obtain ⟨x, rfl⟩ := D.reflectPlane.halfEdge.surjective h
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [smoothingTurn_crossing, crossing_apply, reflectPlane_halfEdge_apply,
    reflectPlane_halfEdge_apply, smoothingTurn_crossing, crossing_apply, Bool.neg_slotSmoothing]

/-- Plane reflection preserves the local smoothing choice selected by a symbolic state. -/
@[simp] theorem smoothingChoice_reflectPlane (s : Fin n → Bool) :
    D.reflectPlane.smoothingChoice s = D.smoothingChoice s := by
  funext i
  cases hs : s i <;> simp [hs]

/-- The reflection exchanges the `A`- and `B`-smoothings, so it acts on states by negation, like
the crossing change `TauCeti.PDCode.statePerm_mirror`. -/
@[simp] theorem statePerm_reflectPlane (s : Fin n → Bool) :
    D.reflectPlane.statePerm s = D.statePerm fun i ↦ !(s i) := by
  have h : (fun i ↦ !D.reflectPlane.smoothingChoice s i) = D.smoothingChoice fun i ↦ !(s i) := by
    funext i
    rw [smoothingChoice_reflectPlane]
    exact (D.smoothingChoice_eq_not_smoothingChoice
      (s := s) (t := fun j ↦ !(s j)) (c := i) (by simp)).symm
  rw [statePerm_def, statePerm_def, smoothingTurn_reflectPlane, h, reflectPlane_edgePair]

/-- Every state leaves as many circles in the reflected code as the negated state in `D`. -/
@[simp] theorem stateLoopCount_reflectPlane (s : Fin n → Bool) :
    D.reflectPlane.stateLoopCount s = D.stateLoopCount fun i ↦ !(s i) := by
  simp [stateLoopCount_def]

/-- **The reflection inverts the unit of the Kauffman bracket**, as the crossing change does
(`TauCeti.PDCode.kauffmanBracket_mirror`). -/
@[simp] theorem kauffmanBracket_reflectPlane {R : Type*} [CommRing R] (a : Rˣ) :
    D.reflectPlane.kauffmanBracket a = D.kauffmanBracket a⁻¹ := by
  rw [← kauffmanBracket_mirror, kauffmanBracket_def, kauffmanBracket_def]
  simp

end ReflectPlane

end PDCode

namespace OrientedPDCode

variable {n : ℕ}

/-- Reflect the plane of an oriented PD-code: read every crossing clockwise, keeping the
orientation of every half-edge. -/
def reflectPlane (D : OrientedPDCode n) : OrientedPDCode n where
  toPDCode := D.toPDCode.reflectPlane
  orientation := D.orientation
  orientation_edgePair := D.orientation_edgePair
  orientation_oppositeCrossingSlot i slot := by
    simp only [PDCode.reflectPlane_halfEdge_apply, Fin.neg_oppositeCrossingSlot]
    exact D.orientation_oppositeCrossingSlot i (-slot)
  crossinglessComponents := D.crossinglessComponents
  card_crossinglessComponents := D.card_crossinglessComponents

section ReflectPlane

variable (D : OrientedPDCode n)

/-- Forgetting orientation after the reflection gives the reflection of the underlying code. -/
@[simp] theorem toPDCode_reflectPlane : D.reflectPlane.toPDCode = D.toPDCode.reflectPlane := (rfl)

/-- The reflection keeps the orientation of every half-edge. -/
@[simp] theorem reflectPlane_orientation : D.reflectPlane.orientation = D.orientation := (rfl)

/-- The reflection keeps the oriented crossing-free circles. -/
@[simp] theorem reflectPlane_crossinglessComponents :
    D.reflectPlane.crossinglessComponents = D.crossinglessComponents := (rfl)

/-- Plane reflection of an oriented code commutes with relabelling. -/
@[simp] theorem reflectPlane_relabel {m : ℕ} (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    (D.relabel half cross).reflectPlane = D.reflectPlane.relabel half cross := by
  apply OrientedPDCode.ext
  · simp
  · funext x
    simp
  · simp

/-- Reflecting the plane of an oriented code twice gives the original code. -/
@[simp] theorem reflectPlane_reflectPlane : D.reflectPlane.reflectPlane = D := by
  apply OrientedPDCode.ext <;> simp

/-- Rotating an oriented crossing before reflection is cancelled by rotating it again after. -/
@[simp] theorem rotateCrossing_reflectPlane_rotateCrossing (i : Fin n) :
    ((D.rotateCrossing i).reflectPlane).rotateCrossing i = D.reflectPlane := by
  apply OrientedPDCode.ext <;> simp

/-- Reflecting the plane is an involution on oriented PD-codes. -/
theorem reflectPlane_involutive : Function.Involutive (reflectPlane (n := n)) :=
  reflectPlane_reflectPlane

/-- Reflecting the plane commutes with changing every crossing. -/
@[simp] theorem mirror_reflectPlane : D.reflectPlane.mirror = D.mirror.reflectPlane := by
  apply OrientedPDCode.ext <;> simp

/-- Reflecting the plane commutes with reversing every component. -/
@[simp] theorem reverse_reflectPlane : D.reflectPlane.reverse = D.reverse.reflectPlane := by
  apply OrientedPDCode.ext
  · simp
  · funext x; simp
  · simp

/-- **The reflection negates every crossing sign.** It keeps the over-strand but reverses the
cyclic order of the slots, so the orientation parity of slots `0` and `1` flips. -/
@[simp] theorem crossingSign_reflectPlane (i : Fin n) :
    D.reflectPlane.crossingSign i = -D.crossingSign i := by
  have h := D.orientation_oppositeCrossingSlot i 1
  have h₃ : PDCode.oppositeCrossingSlot 1 = -1 := by
    rw [PDCode.oppositeCrossingSlot_apply]
    decide
  rw [h₃] at h
  simp only [crossingSign_def, PDCode.crossing_apply, toPDCode_reflectPlane,
    PDCode.reflectPlane_halfEdge_apply, PDCode.reflectPlane_overPair, reflectPlane_orientation,
    neg_zero, h]
  cases D.orientation (D.halfEdge (PDCode.crossingSlotEquiv n (i, 0))) <;>
    cases D.orientation (D.halfEdge (PDCode.crossingSlotEquiv n (i, 1))) <;>
    cases D.overPair i <;> simp

/-- The positive crossings after plane reflection are the original negative crossings. -/
@[simp] theorem positiveCrossingCount_reflectPlane :
    D.reflectPlane.positiveCrossingCount = D.negativeCrossingCount := by
  simp [positiveCrossingCount_def, negativeCrossingCount_def, neg_eq_iff_eq_neg]

/-- The negative crossings after plane reflection are the original positive crossings. -/
@[simp] theorem negativeCrossingCount_reflectPlane :
    D.reflectPlane.negativeCrossingCount = D.positiveCrossingCount := by
  simp [positiveCrossingCount_def, negativeCrossingCount_def]

/-- The reflection negates the writhe. -/
@[simp] theorem writhe_reflectPlane : D.reflectPlane.writhe = -D.writhe := by
  simp [writhe_def]

/-- **The normalized Kauffman bracket of the reflected code is that of the mirror**: both negate
the writhe and invert the unit of the bracket. -/
@[simp] theorem normalizedKauffmanBracket_reflectPlane {R : Type*} [CommRing R] (a : Rˣ) :
    D.reflectPlane.normalizedKauffmanBracket a = D.mirror.normalizedKauffmanBracket a := by
  simp [normalizedKauffmanBracket_def]

/-- Reflecting the plane preserves outgoing half-edges while keeping every half-edge label
fixed. -/
abbrev reflectPlaneOutgoingEquiv :
    {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * n) // D.reflectPlane.orientation h = true} :=
  Equiv.subtypeEquivRight fun _ ↦ by simp

/-- Reflecting the plane conjugates outgoing component traversal along the identity on half-edge
labels. -/
@[simp] theorem componentPermOutgoing_reflectPlane :
    D.reflectPlane.componentPermOutgoing =
      D.reflectPlaneOutgoingEquiv.permCongr D.componentPermOutgoing := by
  ext h
  simp

noncomputable section

/-- Reflecting the plane preserves every component's outgoing half-edge representatives and every
crossing-free circle label. -/
def reflectPlaneComponentEquiv : D.Component ≃ D.reflectPlane.Component :=
  D.componentEquiv D.reflectPlane D.reflectPlaneOutgoingEquiv D.componentPermOutgoing_reflectPlane
    (finCongr (by simp))

/-- The reflection preserves the component represented by each outgoing half-edge. -/
@[simp] theorem reflectPlaneComponentEquiv_componentOfOutgoing
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.reflectPlaneComponentEquiv (D.componentOfOutgoing h) =
      D.reflectPlane.componentOfOutgoing (D.reflectPlaneOutgoingEquiv h) :=
  D.componentEquiv_componentOfOutgoing _ _ _ _ h

/-- The reflection preserves the component of every half-edge, incoming or outgoing. -/
@[simp] theorem reflectPlaneComponentEquiv_inl_halfEdge (x : Fin (4 * n)) :
    D.reflectPlaneComponentEquiv (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl (D.reflectPlane.crossingComponentOfHalfEdge x) :=
  D.componentEquiv_inl_crossingComponentOfHalfEdge D.reflectPlane D.reflectPlaneOutgoingEquiv
    D.componentPermOutgoing_reflectPlane (finCongr (by simp)) id (fun _ ↦ by simp)
    (fun _ ↦ by simp) x

/-- The reflection fixes every crossing-free component label. -/
@[simp] theorem reflectPlaneComponentEquiv_inr (j : Fin D.crossinglessComponentCount) :
    D.reflectPlaneComponentEquiv (.inr j) = .inr (Fin.cast (by simp) j) := by
  simp [reflectPlaneComponentEquiv]

/-- Inverse component transport preserves each outgoing half-edge representative. -/
@[simp] theorem reflectPlaneComponentEquiv_symm_componentOfOutgoing
    (h : {h : Fin (4 * n) // D.reflectPlane.orientation h = true}) :
    D.reflectPlaneComponentEquiv.symm (D.reflectPlane.componentOfOutgoing h) =
      D.componentOfOutgoing (D.reflectPlaneOutgoingEquiv.symm h) := by
  apply D.reflectPlaneComponentEquiv.injective
  simp

/-- Inverse component transport preserves the component of every half-edge. -/
@[simp] theorem reflectPlaneComponentEquiv_symm_inl_halfEdge (x : Fin (4 * n)) :
    D.reflectPlaneComponentEquiv.symm (.inl (D.reflectPlane.crossingComponentOfHalfEdge x)) =
      .inl (D.crossingComponentOfHalfEdge x) := by
  apply D.reflectPlaneComponentEquiv.injective
  simp

/-- Inverse component transport fixes each crossing-free label. -/
@[simp] theorem reflectPlaneComponentEquiv_symm_inr
    (j : Fin D.reflectPlane.crossinglessComponentCount) :
    D.reflectPlaneComponentEquiv.symm (.inr j) = .inr (Fin.cast (by simp) j) := by
  apply D.reflectPlaneComponentEquiv.injective
  simp

end

end ReflectPlane

end OrientedPDCode

end TauCeti
