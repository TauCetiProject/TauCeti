/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Kauffman
public import TauCeti.KnotTheory.PDCode.Oriented.Component
public import TauCeti.KnotTheory.PDCode.Planar

/-!
# Adjoining a crossing-free circle to a PD-code

A `PDCode` records components that never visit a crossing by their count.  This file makes the
corresponding diagram operation explicit: `PDCode.adjoinCircle` adds one disjoint circle without
changing any crossing data.  The oriented and framed versions also record the orientation and
relative framing of the new component, and `OrientedPDCode.adjoinCircleCrossingComponentEquiv`
identifies the crossing-bearing components before and after adjoining a circle.

The component and state-circle formulas make the operation usable in local move calculations.
For a nonempty diagram, adjoining a circle multiplies the Kauffman bracket by the loop value
`jonesDelta`; the nonemptiness hypothesis is necessary because the empty code is normalised to
have bracket one rather than a negative power of the loop value. Crossing-free circles are not
part of the underlying graph, so adjoining one leaves the graph, its faces and planarity
unchanged (`TauCeti.PDCode.isPlanar_adjoinCircle_iff`).

`ClaspInsertion` applies to clasps whose arcs meet crossings and does not treat a clasp through a
crossing-free circle; this file supplies the separate operation of adjoining a disjoint
crossing-free circle, which local move calculations need alongside it.

The PD-code convention follows M. Mastin, *Links and Planar Diagram Codes*, Definitions 2--3.
The disjoint-circle Kauffman-bracket relation follows L. H. Kauffman, *State models and the Jones
polynomial*, and W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997),
Chapter 3.
-/

public section

namespace TauCeti

open TemperleyLieb

namespace PDCode

variable {n : ℕ}

/-! ### Unoriented codes -/

/-- Adjoin one disjoint circle to a PD-code.  The crossing data and all crossing-bearing
components are unchanged; only the explicit count of crossing-free components increases. -/
def adjoinCircle (D : PDCode n) : PDCode n where
  halfEdge := D.halfEdge
  edgePair := D.edgePair
  crossinglessComponentCount := D.crossinglessComponentCount + 1
  overPair := D.overPair

/-- Adjoining a circle leaves the crossing labels unchanged. -/
@[simp] theorem adjoinCircle_halfEdge (D : PDCode n) : D.adjoinCircle.halfEdge = D.halfEdge := by
  rfl

/-- Adjoining a circle leaves the arc matching unchanged. -/
@[simp] theorem adjoinCircle_edgePair (D : PDCode n) : D.adjoinCircle.edgePair = D.edgePair := by
  rfl

/-- Adjoining a circle leaves the over-strand choice at every crossing unchanged. -/
@[simp] theorem adjoinCircle_overPair (D : PDCode n) : D.adjoinCircle.overPair = D.overPair := by
  rfl

/-- The new circle contributes one crossing-free component. -/
@[simp] theorem adjoinCircle_crossinglessComponentCount (D : PDCode n) :
    D.adjoinCircle.crossinglessComponentCount = D.crossinglessComponentCount + 1 := by
  rfl

/-- Adjoining a circle leaves the crossing traversal unchanged. -/
@[simp] theorem crossingTurn_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.crossingTurn = D.crossingTurn := by
  simp [crossingTurn_def]

/-- Adjoining a circle leaves the component traversal permutation unchanged. -/
@[simp] theorem componentPerm_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.componentPerm = D.componentPerm := by
  rw [componentPerm_def, componentPerm_def, crossingTurn_adjoinCircle,
    adjoinCircle_edgePair]

/-- Adjoining a circle does not change the crossing-bearing components. -/
@[simp] theorem crossingComponentCount_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.crossingComponentCount = D.crossingComponentCount := by
  rw [crossingComponentCount_def, crossingComponentCount_def, componentPerm_adjoinCircle]

/-- Adjoining a circle increases the total component count by one. -/
@[simp] theorem componentCount_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.componentCount = D.componentCount + 1 := by
  simp only [componentCount_eq, crossingComponentCount_adjoinCircle,
    adjoinCircle_crossinglessComponentCount]
  omega

/-- Adjoining a circle leaves the smoothing traversal permutation unchanged. -/
@[simp] theorem smoothingTurn_adjoinCircle (D : PDCode n) (s : Fin n → Bool) :
    D.adjoinCircle.smoothingTurn s = D.smoothingTurn s := by
  simp [smoothingTurn_def]

/-- Adjoining a circle leaves the chosen local smoothing at every crossing unchanged. -/
@[simp] theorem smoothingChoice_adjoinCircle (D : PDCode n) (s : Fin n → Bool) :
    D.adjoinCircle.smoothingChoice s = D.smoothingChoice s := by
  funext i
  cases hs : s i <;> simp [hs]

/-- Adjoining a circle leaves the state traversal permutation unchanged. -/
@[simp] theorem statePerm_adjoinCircle (D : PDCode n) (s : Fin n → Bool) :
    D.adjoinCircle.statePerm s = D.statePerm s := by
  rw [statePerm_def, statePerm_def, smoothingTurn_adjoinCircle,
    smoothingChoice_adjoinCircle, adjoinCircle_edgePair]

/-- Every smoothing has exactly one additional circle after adjoining a circle. -/
@[simp] theorem stateLoopCount_adjoinCircle (D : PDCode n) (s : Fin n → Bool) :
    D.adjoinCircle.stateLoopCount s = D.stateLoopCount s + 1 := by
  simp [stateLoopCount_def]
  omega

/-- Adjoining a circle to a nonempty diagram multiplies its Kauffman bracket by the loop
value. The empty code is excluded because its bracket is normalized to one. -/
@[simp] theorem kauffmanBracket_adjoinCircle {R : Type*} [CommRing R] (D : PDCode n)
    (h : 0 < D.componentCount) (a : Rˣ) :
    D.adjoinCircle.kauffmanBracket a = jonesDelta a * D.kauffmanBracket a := by
  rw [kauffmanBracket_def, kauffmanBracket_def, Finset.mul_sum]
  refine Fintype.sum_congr _ _ ?_
  intro s
  have hstate := D.one_le_stateLoopCount_of_componentCount_pos h s
  rw [stateLoopCount_adjoinCircle]
  rw [Nat.add_sub_cancel, ← mul_pow_sub_one (Nat.ne_of_gt hstate) (jonesDelta a)]
  ring

/-- Mirroring commutes with adjoining an unoriented circle. -/
@[simp] theorem mirror_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.mirror = D.mirror.adjoinCircle := by
  apply PDCode.ext
  · simp
  · simp
  · simp
  · funext i
    simp [PDCode.mirror_overPair]

/-- Adjoining a crossing-free circle preserves the crossing rotation. -/
@[simp] theorem crossingRotation_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.crossingRotation = D.crossingRotation := by
  simp [crossingRotation_def]

/-- Adjoining a crossing-free circle preserves the face traversal. -/
@[simp] theorem facePerm_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.facePerm = D.facePerm := by
  simp [facePerm_def]

/-- Adjoining a crossing-free circle adds no faces to the underlying graph. -/
@[simp] theorem faceCount_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.faceCount = D.faceCount := by
  simp [faceCount_def]

/-- Adjoining a crossing-free circle leaves the underlying graph unchanged: crossing-free
circles are not part of it. -/
@[simp] theorem toPermutationTriple_adjoinCircle (D : PDCode n) :
    D.adjoinCircle.toPermutationTriple = D.toPermutationTriple := by
  apply PermutationTriple.ext_of_two
  · simp
  · simp

/-- Adjoining a crossing-free circle preserves planarity: the underlying graph, which carries no
crossing-free circles, is unchanged. -/
@[simp] theorem isPlanar_adjoinCircle_iff (D : PDCode n) :
    D.adjoinCircle.IsPlanar ↔ D.IsPlanar := by
  rw [isPlanar_def, isPlanar_def, toPermutationTriple_adjoinCircle]

end PDCode

/-! ### Oriented codes -/

namespace OrientedPDCode

/-- Adjoin a crossing-free component with the specified orientation. -/
def adjoinCircle {n : ℕ} (D : OrientedPDCode n) (orientation : Bool) : OrientedPDCode n where
  toPDCode := D.toPDCode.adjoinCircle
  orientation := D.orientation
  orientation_edgePair := D.orientation_edgePair
  orientation_oppositeCrossingSlot := D.orientation_oppositeCrossingSlot
  crossinglessComponents := orientation ::ₘ D.crossinglessComponents
  card_crossinglessComponents := by simp

/-- Forgetting orientation leaves the added circle in the underlying code. -/
@[simp] theorem toPDCode_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (orientation : Bool) :
    (OrientedPDCode.adjoinCircle D orientation).toPDCode = D.toPDCode.adjoinCircle := by
  rfl

/-- The directions at existing crossings remain unchanged. -/
@[simp] theorem orientation_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (orientation : Bool) :
    (OrientedPDCode.adjoinCircle D orientation).orientation = D.orientation := by
  rfl

/-- The orientation of the new circle is added to the crossing-free orientation multiset. -/
@[simp] theorem crossinglessComponents_adjoinCircle {n : ℕ} (D : OrientedPDCode n)
    (orientation : Bool) :
    (OrientedPDCode.adjoinCircle D orientation).crossinglessComponents =
      orientation ::ₘ D.crossinglessComponents := by
  rfl

/-- Adjoining a circle leaves every existing crossing sign unchanged. -/
@[simp] theorem crossingSign_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (orientation : Bool)
    (i : Fin n) :
    (OrientedPDCode.adjoinCircle D orientation).crossingSign i = D.crossingSign i := by
  simp [crossingSign_def]

/-- An isolated circle does not change the writhe. -/
@[simp] theorem writhe_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (orientation : Bool) :
    (OrientedPDCode.adjoinCircle D orientation).writhe = D.writhe := by
  simp [writhe_def]

/-- A code with a crossing-free circle of orientation `o` is obtained by adjoining that circle to
the code without it. -/
theorem exists_eq_adjoinCircle_of_mem {n : ℕ} {D : OrientedPDCode n} {o : Bool}
    (h : o ∈ D.crossinglessComponents) :
    ∃ D₀ : OrientedPDCode n, D = OrientedPDCode.adjoinCircle D₀ o := by
  have hcard : D.crossinglessComponentCount = D.crossinglessComponentCount - 1 + 1 := by
    rw [← D.card_crossinglessComponents]
    exact (Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.2 ⟨o, h⟩)).symm
  refine ⟨{ toPDCode := { D.toPDCode with
              crossinglessComponentCount := D.crossinglessComponentCount - 1 }
            orientation := D.orientation
            orientation_edgePair := D.orientation_edgePair
            orientation_oppositeCrossingSlot := D.orientation_oppositeCrossingSlot
            crossinglessComponents := D.crossinglessComponents.erase o
            card_crossinglessComponents := by
              rw [Multiset.card_erase_of_mem h, D.card_crossinglessComponents,
                Nat.pred_eq_sub_one] },
    ?_⟩
  apply OrientedPDCode.ext
  · apply PDCode.ext <;> simp [← hcard]
  · simp
  · simp [Multiset.cons_erase h]

/-- Mirroring commutes with adjoining an oriented crossing-free circle. -/
@[simp] theorem mirror_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (orientation : Bool) :
    (OrientedPDCode.adjoinCircle D orientation).mirror =
      OrientedPDCode.adjoinCircle D.mirror orientation := by
  apply OrientedPDCode.ext <;> simp

/-- Reversing component directions reverses the direction of an added circle too. -/
@[simp] theorem reverse_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    (D.adjoinCircle o).reverse = D.reverse.adjoinCircle (!o) := by
  apply OrientedPDCode.ext
  · simp
  · funext x; simp
  · simp

/-- Adjoining a circle to a nonempty oriented diagram multiplies the normalized bracket by the
same loop value as the unoriented bracket, since the writhe is unchanged. -/
@[simp] theorem normalizedKauffmanBracket_adjoinCircle {n : ℕ} {R : Type*} [CommRing R]
    (D : OrientedPDCode n) (orientation : Bool) (h : 0 < D.toPDCode.componentCount)
    (a : Rˣ) :
    (OrientedPDCode.adjoinCircle D orientation).normalizedKauffmanBracket a =
      jonesDelta a * D.normalizedKauffmanBracket a := by
  simp only [OrientedPDCode.normalizedKauffmanBracket_def, writhe_adjoinCircle,
    toPDCode_adjoinCircle, PDCode.kauffmanBracket_adjoinCircle D.toPDCode h a]
  ring

/-- Adjoining a crossing-free circle preserves outgoing half-edges while keeping every half-edge
label fixed. -/
abbrev adjoinCircleOutgoingEquiv {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * n) // (D.adjoinCircle o).orientation h = true} :=
  Equiv.subtypeEquivRight fun _ ↦ by simp

/-- Adjoining a crossing-free circle conjugates outgoing component traversal along the identity on
half-edge labels. -/
@[simp] theorem componentPermOutgoing_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    (D.adjoinCircle o).componentPermOutgoing =
      (D.adjoinCircleOutgoingEquiv o).permCongr D.componentPermOutgoing := by
  ext h
  simp

noncomputable section

/-- Adjoining a crossing-free circle preserves the crossing-bearing components, keeping every
half-edge representative fixed. -/
def adjoinCircleCrossingComponentEquiv {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    D.CrossingComponent ≃ (D.adjoinCircle o).CrossingComponent :=
  (D.adjoinCircleOutgoingEquiv o).sameCycleQuotientCongr (D.componentPermOutgoing_adjoinCircle o)

/-- Adjoining a crossing-free circle sends each outgoing traversal class to the same
representative class. -/
@[simp] theorem adjoinCircleCrossingComponentEquiv_mk {n : ℕ} (D : OrientedPDCode n) (o : Bool)
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.adjoinCircleCrossingComponentEquiv o ⟦h⟧ = ⟦D.adjoinCircleOutgoingEquiv o h⟧ :=
  Equiv.sameCycleQuotientCongr_mk _ _ h

/-- Inverse crossing-component transport across `adjoinCircle` sends each outgoing traversal class
back to the same representative class. -/
@[simp] theorem adjoinCircleCrossingComponentEquiv_symm_mk {n : ℕ} (D : OrientedPDCode n) (o : Bool)
    (h : {h : Fin (4 * n) // (D.adjoinCircle o).orientation h = true}) :
    (D.adjoinCircleCrossingComponentEquiv o).symm ⟦h⟧ =
      ⟦(D.adjoinCircleOutgoingEquiv o).symm h⟧ := by
  apply (D.adjoinCircleCrossingComponentEquiv o).injective
  simp

/-- Adjoining a crossing-free circle preserves the crossing-bearing component of every half-edge,
incoming or outgoing. -/
@[simp] theorem adjoinCircleCrossingComponentEquiv_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (o : Bool)
    (x : Fin (4 * n)) :
    D.adjoinCircleCrossingComponentEquiv o (D.crossingComponentOfHalfEdge x) =
      (D.adjoinCircle o).crossingComponentOfHalfEdge x :=
  D.apply_crossingComponentOfHalfEdge (D.adjoinCircleCrossingComponentEquiv o)
    (D.adjoinCircle o).crossingComponentOfHalfEdge
    (fun x ↦ (D.adjoinCircle o).crossingComponentOfHalfEdge_edgePair x)
    (fun h ↦ by
      rw [adjoinCircleCrossingComponentEquiv_mk,
        crossingComponentOfHalfEdge_of_outgoing _ h.val (by simpa using h.property)]
      congr 1)
    x

/-- Inverse crossing-component transport across `adjoinCircle` preserves the crossing-bearing
component of every half-edge. -/
@[simp] theorem adjoinCircleCrossingComponentEquiv_symm_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (o : Bool)
    (x : Fin (4 * n)) :
    (D.adjoinCircleCrossingComponentEquiv o).symm
        ((D.adjoinCircle o).crossingComponentOfHalfEdge x) =
      D.crossingComponentOfHalfEdge x := by
  apply (D.adjoinCircleCrossingComponentEquiv o).injective
  simp

end

end OrientedPDCode

/-! ### Framed oriented codes -/

namespace FramedOrientedPDCode

/-- Adjoin a crossing-free component with its orientation and Seifert-relative framing. -/
def adjoinCircle {n : ℕ} (D : FramedOrientedPDCode n) (orientation : Bool) (framing : ℤ) :
    FramedOrientedPDCode n where
  toOrientedPDCode := OrientedPDCode.adjoinCircle D.toOrientedPDCode orientation
  framing := D.framing
  framing_edgePair := D.framing_edgePair
  framing_oppositeCrossingSlot := D.framing_oppositeCrossingSlot
  crossinglessFramings := (orientation, framing) ::ₘ D.crossinglessFramings
  map_fst_crossinglessFramings := by simp [D.map_fst_crossinglessFramings]

/-- Forgetting framing retains the orientation of the added circle. -/
@[simp] theorem toOrientedPDCode_adjoinCircle {n : ℕ} (D : FramedOrientedPDCode n)
    (orientation : Bool) (framing : ℤ) :
    (FramedOrientedPDCode.adjoinCircle D orientation framing).toOrientedPDCode =
      OrientedPDCode.adjoinCircle D.toOrientedPDCode orientation := by
  rfl

/-- Existing framing coefficients are unchanged. -/
@[simp] theorem framing_adjoinCircle {n : ℕ} (D : FramedOrientedPDCode n)
    (orientation : Bool) (framing : ℤ) :
    (FramedOrientedPDCode.adjoinCircle D orientation framing).framing = D.framing := by
  rfl

/-- The new circle's orientation and framing are recorded together. -/
@[simp] theorem crossinglessFramings_adjoinCircle {n : ℕ} (D : FramedOrientedPDCode n)
    (orientation : Bool) (framing : ℤ) :
    (FramedOrientedPDCode.adjoinCircle D orientation framing).crossinglessFramings =
      (orientation, framing) ::ₘ D.crossinglessFramings := by
  rfl

/-- Mirroring commutes with adjoining a framed oriented crossing-free circle and negates its
framing. -/
@[simp] theorem mirror_adjoinCircle {n : ℕ} (D : FramedOrientedPDCode n) (orientation : Bool)
    (framing : ℤ) :
    (FramedOrientedPDCode.adjoinCircle D orientation framing).mirror =
      FramedOrientedPDCode.adjoinCircle D.mirror orientation (-framing) := by
  apply FramedOrientedPDCode.ext <;> simp

end FramedOrientedPDCode

end TauCeti
