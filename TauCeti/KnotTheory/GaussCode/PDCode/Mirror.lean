/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.GaussCode.PDCode.Basic
public import TauCeti.KnotTheory.PDCode.ReflectPlane

/-!
# The PD-code of a mirrored Gauss code

The mirror `TauCeti.BasedOrientedGaussCode.mirror` of a based oriented Gauss code keeps the
traversal and the over/under data and negates every crossing sign. Its PD-code is the reflection
of the plane of the PD-code of the original, `TauCeti.PDCode.reflectPlane`, which reads every
crossing clockwise: at a crossing of the opposite sign the over-strand keeps its slots and the
direction of the under-strand is reversed, which is what reading the slots in the opposite cyclic
order does. It is not the crossing change `TauCeti.OrientedPDCode.mirror`, which exchanges the
over- and under-strands. The two agree up to turning the diagram over, a rotation by `π` about a
line in the plane, which reverses every arrow of the Gauss diagram and keeps the signs
(Goussarov--Polyak--Viro, Section 1.5); for a virtual code they need not be equivalent.

So the PD-code of the mirror has the same components and planarity as that of the original and
the opposite writhe, and its normalized Kauffman bracket is that of the crossing change.

## Main results

* `TauCeti.BasedOrientedGaussCode.toOrientedPDCode_mirror`: the PD-code of the mirror of a Gauss
  code is the reflection of the plane of its PD-code.
* `TauCeti.BasedOrientedGaussCode.isPlanar_toOrientedPDCode_mirror` and
  `TauCeti.BasedOrientedGaussCode.normalizedKauffmanBracket_toOrientedPDCode_mirror`: its
  planarity and its normalized Kauffman bracket.

## References

* M. Goussarov, M. Polyak, O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045-1068, Section 1.1 (Gauss diagrams, arrows from the over- to the
  under-branch with the crossing sign) and Section 1.5 (turning a diagram over).
-/

public section

namespace TauCeti

namespace BasedOrientedGaussCode

variable {n : ℕ}

/-- Mirroring keeps the visit occupying each crossing slot. -/
@[simp]
theorem crossingVisit_mirror (D : BasedOrientedGaussCode n) (c : Fin n) (slot : Fin 4) :
    D.mirror.crossingVisit c slot = D.crossingVisit c slot := by
  apply D.mirror.visitDataEquiv.injective
  simp only [visitDataEquiv_apply, visit_crossingVisit, over_crossingVisit, visit_mirror,
    over_mirror]

/-- Reading a crossing clockwise keeps the visit occupying each slot: the slots `0` and `2` of the
over visit are fixed and the slots `1` and `3` of the under visit are exchanged. -/
@[simp]
theorem crossingVisit_neg (D : BasedOrientedGaussCode n) (c : Fin n) (slot : Fin 4) :
    D.crossingVisit c (-slot) = D.crossingVisit c slot := by
  apply D.visitDataEquiv.injective
  simp only [visitDataEquiv_apply, visit_crossingVisit, over_crossingVisit, Prod.mk.injEq,
    true_and]
  revert slot
  decide

/-- Mirroring reverses the cyclic order in which the incoming and outgoing ends occupy the slots
of a crossing. -/
@[simp]
theorem crossingOutgoing_mirror (D : BasedOrientedGaussCode n) (c : Fin n) (slot : Fin 4) :
    D.mirror.crossingOutgoing c slot = D.crossingOutgoing c (-slot) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or (D.sign c) with h | h <;>
    simp only [crossingOutgoing_def, sign_mirror, h, neg_neg, hne, ↓reduceIte] <;>
    revert slot <;> decide

/-- **The PD-code of a mirrored Gauss code is the reflection of the plane of its PD-code.** -/
theorem toOrientedPDCode_mirror (D : BasedOrientedGaussCode n) :
    D.mirror.toOrientedPDCode = D.toOrientedPDCode.reflectPlane := by
  apply OrientedPDCode.ext
  · apply PDCode.ext
    · ext x
      obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
      rw [toOrientedPDCode_crossing, OrientedPDCode.toPDCode_reflectPlane,
        PDCode.reflectPlane_halfEdge_apply, toOrientedPDCode_crossing, crossingVisit_mirror,
        crossingVisit_neg, crossingOutgoing_mirror]
    · apply PerfectMatching.ext
      intro h
      obtain ⟨⟨i, outgoing⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
      simp
    · simp
    · funext c
      simp
  · funext h
    obtain ⟨⟨i, outgoing⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
    simp
  · simp

/-- The PD-code of a mirrored Gauss code is planar exactly when the PD-code of the original is. -/
@[simp]
theorem isPlanar_toOrientedPDCode_mirror (D : BasedOrientedGaussCode n) :
    D.mirror.toOrientedPDCode.IsPlanar ↔ D.toOrientedPDCode.IsPlanar := by
  rw [toOrientedPDCode_mirror, OrientedPDCode.toPDCode_reflectPlane, PDCode.isPlanar_reflectPlane]

/-- The PD-code of a mirrored Gauss code has the normalized Kauffman bracket of the crossing
change of the PD-code of the original, although the two codes differ as soon as there is a
crossing. -/
@[simp]
theorem normalizedKauffmanBracket_toOrientedPDCode_mirror {R : Type*} [CommRing R]
    (D : BasedOrientedGaussCode n) (a : Rˣ) :
    D.mirror.toOrientedPDCode.normalizedKauffmanBracket a =
      D.toOrientedPDCode.mirror.normalizedKauffmanBracket a := by
  rw [toOrientedPDCode_mirror, OrientedPDCode.normalizedKauffmanBracket_reflectPlane]

end BasedOrientedGaussCode

end TauCeti
