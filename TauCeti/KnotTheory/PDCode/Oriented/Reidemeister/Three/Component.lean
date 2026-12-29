/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Oriented.Component
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Three.Basic

/-!
# Labelled components under the third Reidemeister move

The local half-edge rewire restricts to an equivalence of outgoing half-edges and conjugates
outgoing traversal. It therefore induces `OrientedPDCode.reidemeisterThreeComponentEquiv`,
a bijection of actual link components, not just an equality of component counts. Every
crossing-free label is fixed individually. The representative formulas in both directions
specify the transport, including its identity action outside the three selected crossings.

The transport is defined for the native rewire at any three distinct crossings. When they
satisfy `PDCode.HasReidemeisterThreeTriangle`, it is the component correspondence of a third
Reidemeister move. Neither planarity nor the triangle's height order is needed for the
traversal conjugacy itself. Along the three internal arcs of the triangle, the first and the
third crossing exchange their strands: `OrientedPDCode.reidemeisterThreeComponentEquiv_inl_crossing`
puts each slot of the new code on the transported component of the same slot of the old crossing
whose strands it carries.

The diagram and move conventions follow M. Mastin, *Links and Planar Diagram Codes*,
Definitions 2–3, and W. B. R. Lickorish, *An Introduction to Knot Theory*, Chapter 1.
-/

public section

noncomputable section

namespace TauCeti.OrientedPDCode

open Equiv

variable {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)

/-- The third-move rewire carries outgoing half-edges to outgoing half-edges, preserving the
orientation of each strand. -/
def reidemeisterThreeOutgoingEquiv :
    {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * n) // (D.reidemeisterThree c).orientation h = true} :=
  (D.reidemeisterThreePerm c).subtypeEquiv fun _ ↦ by simp

/-- On half-edge labels, outgoing transport is the native local rewire. -/
@[simp] theorem reidemeisterThreeOutgoingEquiv_apply
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    (D.reidemeisterThreeOutgoingEquiv c h).val = D.reidemeisterThreePerm c h := by
  simp [reidemeisterThreeOutgoingEquiv, Equiv.subtypeEquiv]

/-- Inverse outgoing transport uses the inverse native local rewire. -/
@[simp] theorem reidemeisterThreeOutgoingEquiv_symm_apply
    (h : {h : Fin (4 * n) // (D.reidemeisterThree c).orientation h = true}) :
    ((D.reidemeisterThreeOutgoingEquiv c).symm h).val =
      (D.reidemeisterThreePerm c).symm h := by
  simp [reidemeisterThreeOutgoingEquiv, Equiv.subtypeEquiv]

/-- Outgoing traversal before and after a third-move rewire is conjugate by its outgoing
half-edge equivalence. -/
theorem componentPermOutgoing_reidemeisterThree :
    (D.reidemeisterThree c).componentPermOutgoing =
      (D.reidemeisterThreeOutgoingEquiv c).permCongr D.componentPermOutgoing := by
  ext h
  simp [reidemeisterThreeOutgoingEquiv, Equiv.subtypeEquiv,
    PDCode.componentPerm_reidemeisterThree]

/-- The labelled component bijection for the native third-move rewire. It transports outgoing
traversal classes and keeps each crossing-free circle label. -/
def reidemeisterThreeComponentEquiv : D.Component ≃ (D.reidemeisterThree c).Component :=
  D.componentEquiv _ (D.reidemeisterThreeOutgoingEquiv c)
    (D.componentPermOutgoing_reidemeisterThree c) (finCongr (by simp))

/-- A component represented by an outgoing half-edge is sent to the component represented by
its local rewire image. -/
@[simp] theorem reidemeisterThreeComponentEquiv_componentOfOutgoing
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.reidemeisterThreeComponentEquiv c (D.componentOfOutgoing h) =
      (D.reidemeisterThree c).componentOfOutgoing (D.reidemeisterThreeOutgoingEquiv c h) := by
  exact D.componentEquiv_componentOfOutgoing _ _ _ _ h

/-- The component of any half-edge, incoming or outgoing, is sent to the component of its local
rewire image. -/
@[simp] theorem reidemeisterThreeComponentEquiv_inl_halfEdge (x : Fin (4 * n)) :
    D.reidemeisterThreeComponentEquiv c (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl ((D.reidemeisterThree c).crossingComponentOfHalfEdge (D.reidemeisterThreePerm c x)) :=
  D.componentEquiv_inl_crossingComponentOfHalfEdge _ (D.reidemeisterThreeOutgoingEquiv c)
    (D.componentPermOutgoing_reidemeisterThree c) (finCongr (by simp))
    (D.reidemeisterThreePerm c) (fun _ ↦ by simp)
    (fun x ↦ by simpa using D.toPDCode.reidemeisterThree_edgePair_transport c x) x

/-- The third move carries the component of every half-edge, incoming or outgoing, to the
component of its local rewire image. -/
@[simp] theorem reidemeisterThreeComponentEquiv_inl_crossingComponentOfHalfEdge
    (x : Fin (4 * n)) :
    D.reidemeisterThreeComponentEquiv c (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl ((D.reidemeisterThree c).crossingComponentOfHalfEdge (D.reidemeisterThreePerm c x)) :=
  D.componentEquiv_inl_crossingComponentOfHalfEdge _ _ _ _ (D.reidemeisterThreePerm c)
    (fun _ ↦ by simp) (fun y ↦ by
      simpa only [← toPDCode_reidemeisterThree] using
        PDCode.reidemeisterThree_edgePair_transport D.toPDCode c y) x

/-- The third move keeps every individual crossing-free component label. -/
@[simp] theorem reidemeisterThreeComponentEquiv_inr (i : Fin D.crossinglessComponentCount) :
    D.reidemeisterThreeComponentEquiv c (Sum.inr i) =
      Sum.inr (Fin.cast (by simp) i) := by
  rw [reidemeisterThreeComponentEquiv, componentEquiv_inr]
  rfl

/-- Inverse component transport is represented by inverse outgoing transport. -/
@[simp] theorem reidemeisterThreeComponentEquiv_symm_componentOfOutgoing
    (h : {h : Fin (4 * n) // (D.reidemeisterThree c).orientation h = true}) :
    (D.reidemeisterThreeComponentEquiv c).symm
        ((D.reidemeisterThree c).componentOfOutgoing h) =
      D.componentOfOutgoing ((D.reidemeisterThreeOutgoingEquiv c).symm h) := by
  apply (D.reidemeisterThreeComponentEquiv c).injective
  simp

/-- Inverse component transport also fixes every crossing-free label. -/
@[simp] theorem reidemeisterThreeComponentEquiv_symm_inr
    (i : Fin (D.reidemeisterThree c).crossinglessComponentCount) :
    (D.reidemeisterThreeComponentEquiv c).symm (Sum.inr i) =
      Sum.inr (Fin.cast (by simp) i) := by
  apply (D.reidemeisterThreeComponentEquiv c).injective
  simp

/-- Outside the three selected crossings, a component can be transported using the very same
outgoing half-edge label. This records the unchanged exterior of the local rewire. -/
theorem reidemeisterThreeComponentEquiv_componentOfOutgoing_of_notMem
    {i : Fin n} (hi : i ∉ Set.range c) (k : Fin 4)
    (hk : D.orientation (D.crossing i k) = true) :
    D.reidemeisterThreeComponentEquiv c (D.componentOfOutgoing ⟨D.crossing i k, hk⟩) =
      (D.reidemeisterThree c).componentOfOutgoing ⟨D.crossing i k, by
        rw [orientation_reidemeisterThree_crossing_of_notMem D c hi]
        exact hk⟩ := by
  rw [reidemeisterThreeComponentEquiv_componentOfOutgoing]
  congr 1
  apply Subtype.ext
  rw [reidemeisterThreeOutgoingEquiv_apply]
  exact PDCode.reidemeisterThreePerm_crossing_of_notMem D.toPDCode c hi k

section Triangle

open PDCode

/-- A slot of one of the three crossings of the new tangle lies on the transported component of
the slot of the old tangle that the local rewire moves to it. -/
private theorem inl_crossingComponentOfHalfEdge_reidemeisterThree_crossing (k : Fin 3)
    (s : Fin 4) :
    (.inl ((D.reidemeisterThree c).crossingComponentOfHalfEdge (D.crossing (c k) s)) :
        (D.reidemeisterThree c).Component) =
      D.reidemeisterThreeComponentEquiv c (.inl (D.crossingComponentOfHalfEdge
        (D.crossing (c (reidemeisterThreeSlots.symm (k, s)).1)
          (reidemeisterThreeSlots.symm (k, s)).2))) := by
  rw [reidemeisterThreeComponentEquiv_inl_halfEdge, reidemeisterThreePerm_apply_crossing,
    Prod.mk.eta, Equiv.apply_symm_apply]

/-- Over the three internal arcs of a Reidemeister triangle, the strands through the three
crossings belong to three components, each meeting two of the crossings. -/
private theorem crossingComponentOfHalfEdge_triangle (h : D.HasReidemeisterThreeTriangleArcs c) :
    D.crossingComponentOfHalfEdge (D.crossing (c 1) 1) =
        D.crossingComponentOfHalfEdge (D.crossing (c 2) 1) ∧
      D.crossingComponentOfHalfEdge (D.crossing (c 0) 3) =
        D.crossingComponentOfHalfEdge (D.crossing (c 2) 0) ∧
      D.crossingComponentOfHalfEdge (D.crossing (c 2) 2) =
        D.crossingComponentOfHalfEdge (D.crossing (c 0) 1) ∧
      D.crossingComponentOfHalfEdge (D.crossing (c 0) 0) =
        D.crossingComponentOfHalfEdge (D.crossing (c 1) 0) := by
  obtain ⟨h₀₁, h₁₂, h₀₂⟩ := (hasReidemeisterThreeTriangleArcs_iff _ c).1 h
  have hturn (i : Fin n) (s : Fin 4) := D.crossingComponentOfHalfEdge_halfEdge_add_two i s
  simp only [crossing_apply] at h₀₁ h₁₂ h₀₂ ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← crossingComponentOfHalfEdge_edgePair, h₁₂]
    exact hturn (c 2) 1
  · rw [← h₀₂, crossingComponentOfHalfEdge_edgePair]
    exact hturn (c 0) 1
  · refine (hturn (c 2) 0).trans ?_
    rw [← h₀₂, crossingComponentOfHalfEdge_edgePair]
  · rw [← h₀₁, crossingComponentOfHalfEdge_edgePair]
    exact (hturn (c 0) 0).symm

/-- The triangle case of `reidemeisterThreeComponentEquiv_inl_crossing`. -/
private theorem reidemeisterThreeComponentEquiv_inl_crossing_triangle
    (h : D.HasReidemeisterThreeTriangleArcs c) (k : Fin 3) (s : Fin 4) :
    D.reidemeisterThreeComponentEquiv c
        (.inl (D.crossingComponentOfHalfEdge (D.crossing (c (Equiv.swap 0 2 k)) s))) =
      .inl ((D.reidemeisterThree c).crossingComponentOfHalfEdge
        ((D.reidemeisterThree c).crossing (c k) s)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := D.crossingComponentOfHalfEdge_triangle c h
  have hnew := D.inl_crossingComponentOfHalfEdge_reidemeisterThree_crossing c
  have hturn (i : Fin n) (t : Fin 4) := D.crossingComponentOfHalfEdge_halfEdge_add_two i t
  have hturn' (i : Fin n) (t : Fin 4) :=
    (D.reidemeisterThree c).crossingComponentOfHalfEdge_halfEdge_add_two i t
  simp only [crossing_apply, toPDCode_reidemeisterThree, reidemeisterThree_halfEdge] at *
  -- Slots `2` and `3` lie on the strands of slots `0` and `1`, on both sides.
  obtain ⟨t, ht, rfl | rfl⟩ : ∃ t : Fin 4, (t = 0 ∨ t = 1) ∧ (s = t ∨ s = t + 2) := by
    revert s; decide
  all_goals
    try rw [hturn, hturn']
    rw [hnew]
    fin_cases k <;> rcases ht with rfl | rfl <;>
      simp [reidemeisterThreeSlots_symm_apply, h₁, h₂, h₃, h₄, Equiv.swap_apply_of_ne_of_ne
        (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]

/-- Across a Reidemeister triangle, the first and the third crossing exchange their strands: each
slot of a crossing of the new code lies on the transported component of the same slot of the
corresponding old crossing. That is the old third crossing for the new first one and vice versa,
and the crossing itself otherwise. -/
theorem reidemeisterThreeComponentEquiv_inl_crossing (h : D.HasReidemeisterThreeTriangleArcs c)
    (i : Fin n) (s : Fin 4) :
    D.reidemeisterThreeComponentEquiv c
        (.inl (D.crossingComponentOfHalfEdge (D.crossing (Equiv.swap (c 0) (c 2) i) s))) =
      .inl ((D.reidemeisterThree c).crossingComponentOfHalfEdge
        ((D.reidemeisterThree c).crossing i s)) := by
  by_cases hi : i ∈ Set.range c
  · obtain ⟨k, rfl⟩ := hi
    rw [← c.injective.map_swap]
    exact D.reidemeisterThreeComponentEquiv_inl_crossing_triangle c h k s
  · have h₀ : i ≠ c 0 := fun h ↦ hi ⟨0, h.symm⟩
    have h₂ : i ≠ c 2 := fun h ↦ hi ⟨2, h.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne h₀ h₂, reidemeisterThreeComponentEquiv_inl_halfEdge,
      reidemeisterThreePerm_crossing_of_notMem _ c hi]
    simp only [toPDCode_reidemeisterThree, reidemeisterThree_crossing]

end Triangle

/-- **The third Reidemeister move commutes with orientation reversal on components.** Rewiring
the triangle and then reversing every component sends each component where reversing first and
then rewiring does, the two codes being equal by `OrientedPDCode.reverse_reidemeisterThree`. -/
theorem reverseComponentEquiv_reidemeisterThreeComponentEquiv (x : D.Component) :
    (D.reidemeisterThree c).reverseComponentEquiv (D.reidemeisterThreeComponentEquiv c x) =
      componentEquivOfEq (D.reverse_reidemeisterThree c).symm
        (D.reverse.reidemeisterThreeComponentEquiv c (D.reverseComponentEquiv x)) := by
  rcases D.component_cases_halfEdge x with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> simp

end TauCeti.OrientedPDCode
