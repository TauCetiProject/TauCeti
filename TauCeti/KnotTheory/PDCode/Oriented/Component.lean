/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Components
public import TauCeti.Data.Fintype.Fiber.Basic
public import TauCeti.GroupTheory.Perm.Basic

/-! # Labelled components of oriented PD-codes

`OrientedPDCode.Component` consists of the outgoing traversal classes and a separate finite
set of crossing-free circle labels. Its cardinality is the native component count. The
constructor `componentOfOutgoing` assigns an outgoing half-edge to its component, independently
of the point chosen along that traversal.
`crossingComponentOfHalfEdge` also accepts incoming half-edges, and is invariant
under arc pairing and passing straight through a crossing. `apply_crossingComponentOfHalfEdge`
evaluates maps on crossing-bearing components at arbitrary half-edges from their action on
outgoing half-edges, and `liftCrossingComponent` descends crossing-turn- and arc-invariant
half-edge functions to `CrossingComponent`.

`componentEquiv` transports these components along an equivalence of outgoing traversals and
an explicit bijection of crossing-free labels. It preserves identities and composition;
`relabelComponentEquiv` and `mirrorComponentEquiv` apply it to the native diagram operations.
`reverseComponentEquiv` identifies the components of a code with those of its reversal: the
outgoing traversal of the reversal is the inverse of the original one, so each component goes to
itself traversed backwards, and every half-edge stays on its component.
`componentEquivOfEq` transports components along an equality of codes, for comparing the
component bijections of operations that agree only up to such an equality.

`CrossinglessLabeling` decorates the crossing-free labels by the prescribed orientation
multiset. Such labellings exist and any two differ by a permutation, so choosing labels does
not lose multiplicities or distinguish circles with equal orientation artificially.
`CrossinglessLabeling.reverse` flips the orientation at each crossing-free circle while keeping
its numerical label.

The component traversal follows M. Mastin, *Links and Planar Diagram Codes*, Definitions 2–3.
No planarity hypothesis is needed for these component constructions.
-/

public section

noncomputable section

namespace TauCeti.OrientedPDCode

open Equiv Equiv.Perm

variable {n m r : ℕ}

/-- The components meeting a crossing, represented by outgoing traversal classes. -/
abbrev CrossingComponent (D : OrientedPDCode n) :=
  Quotient (SameCycle.setoid D.componentPermOutgoing)

/-- The link components, including individually labelled crossing-free circles. -/
abbrev Component (D : OrientedPDCode n) :=
  D.CrossingComponent ⊕ Fin D.crossinglessComponentCount

/-- The component containing an outgoing half-edge. -/
def componentOfOutgoing (D : OrientedPDCode n)
    (h : {h : Fin (4 * n) // D.orientation h = true}) : D.Component :=
  Sum.inl (Quotient.mk _ h)

/-- The component of an outgoing half-edge is its traversal class in the crossing-bearing
summand. -/
theorem componentOfOutgoing_def (D : OrientedPDCode n)
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.componentOfOutgoing h = Sum.inl (Quotient.mk _ h) := (rfl)

/-- Two outgoing half-edges represent the same component exactly when traversal joins them. -/
@[simp] theorem componentOfOutgoing_eq_iff (D : OrientedPDCode n)
    (h k : {h : Fin (4 * n) // D.orientation h = true}) :
    D.componentOfOutgoing h = D.componentOfOutgoing k ↔
      D.componentPermOutgoing.SameCycle h k := by
  simp [componentOfOutgoing, Quotient.eq, SameCycle.setoid]

-- Not simp: the native outgoing-traversal simp lemma expands the argument first.
/-- Traversing to the next outgoing half-edge does not change the component. -/
theorem componentOfOutgoing_componentPermOutgoing (D : OrientedPDCode n)
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.componentOfOutgoing (D.componentPermOutgoing h) = D.componentOfOutgoing h := by
  rw [componentOfOutgoing_eq_iff]
  exact sameCycle_apply_left.mpr (SameCycle.refl _ _)

section HalfEdge

variable (D : OrientedPDCode n)

/-- The crossing-bearing component containing a half-edge, irrespective of its direction.
An incoming half-edge is represented by the outgoing half-edge at the other end of its arc. -/
def crossingComponentOfHalfEdge (h : Fin (4 * n)) : D.CrossingComponent :=
  if hh : D.orientation h = true then ⟦⟨h, hh⟩⟧
  else ⟦⟨D.edgePair.val h, by simpa using hh⟩⟧

/-- An outgoing half-edge represents its own crossing-bearing component. -/
@[simp] theorem crossingComponentOfHalfEdge_of_outgoing (h : Fin (4 * n))
    (hh : D.orientation h = true) :
    D.crossingComponentOfHalfEdge h = ⟦⟨h, hh⟩⟧ := by
  simp [crossingComponentOfHalfEdge, hh]

/-- An incoming half-edge is represented by the outgoing end of its arc. -/
@[simp] theorem crossingComponentOfHalfEdge_of_incoming (h : Fin (4 * n))
    (hh : D.orientation h = false) :
    D.crossingComponentOfHalfEdge h =
      ⟦⟨D.edgePair.val h, by simp [hh]⟩⟧ := by
  simp [crossingComponentOfHalfEdge, hh]

/-- The arbitrary-half-edge assignment agrees with the outgoing component constructor. -/
@[simp] theorem inl_crossingComponentOfHalfEdge
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    Sum.inl (D.crossingComponentOfHalfEdge h) = D.componentOfOutgoing h := by
  simp [crossingComponentOfHalfEdge, h.property, componentOfOutgoing]

/-- The two ends of an arc belong to the same crossing-bearing component. -/
@[simp] theorem crossingComponentOfHalfEdge_edgePair (h : Fin (4 * n)) :
    D.crossingComponentOfHalfEdge (D.edgePair.val h) = D.crossingComponentOfHalfEdge h := by
  cases hh : D.orientation h <;> simp [crossingComponentOfHalfEdge, hh]

/-- Passing straight through a crossing does not change the link component. -/
@[simp] theorem crossingComponentOfHalfEdge_crossingTurn (h : Fin (4 * n)) :
    D.crossingComponentOfHalfEdge (D.crossingTurn h) = D.crossingComponentOfHalfEdge h := by
  cases hh : D.orientation h with
  | false =>
    have he : D.orientation (D.edgePair.val h) = true := by simp [hh]
    rw [crossingComponentOfHalfEdge_of_outgoing D _ (by simp [hh])]
    have ht := sameCycle_apply_left.mpr
      (SameCycle.refl D.componentPermOutgoing ⟨D.edgePair.val h, he⟩)
    have hv : D.componentPermOutgoing ⟨D.edgePair.val h, he⟩ =
        ⟨D.crossingTurn h, by simp [hh]⟩ := by
      apply Subtype.ext
      simp
    rw [hv] at ht
    exact (Quotient.sound ht).trans (by simp [crossingComponentOfHalfEdge, hh])
  | true =>
    have he : D.orientation (D.edgePair.val (D.crossingTurn h)) = true := by simp [hh]
    have ht := sameCycle_apply_left.mpr
      (SameCycle.refl D.componentPermOutgoing ⟨D.edgePair.val (D.crossingTurn h), he⟩)
    have hv : D.componentPermOutgoing ⟨D.edgePair.val (D.crossingTurn h), he⟩ =
        ⟨h, hh⟩ := by
      apply Subtype.ext
      simp
    rw [hv] at ht
    rw [crossingComponentOfHalfEdge_of_outgoing D h hh]
    exact (by simp [crossingComponentOfHalfEdge, hh] :
      D.crossingComponentOfHalfEdge (D.crossingTurn h) =
        ⟦⟨D.edgePair.val (D.crossingTurn h), he⟩⟧).trans (Quotient.sound ht.symm)

/-- A function on crossing-bearing components agrees with an arc-invariant half-edge function on
every half-edge once it agrees on outgoing half-edges. -/
theorem apply_crossingComponentOfHalfEdge {α : Sort*} (φ : D.CrossingComponent → α)
    (g : Fin (4 * n) → α)
    (hedge : ∀ x, g (D.edgePair.val x) = g x)
    (hout : ∀ h : {h : Fin (4 * n) // D.orientation h = true}, φ ⟦h⟧ = g h.val)
    (x : Fin (4 * n)) :
    φ (D.crossingComponentOfHalfEdge x) = g x := by
  cases hx : D.orientation x with
  | true =>
    rw [crossingComponentOfHalfEdge_of_outgoing D x hx, hout]
  | false =>
    rw [crossingComponentOfHalfEdge_of_incoming D x hx, hout, hedge]

/-- Descend a half-edge function invariant under crossing turns and arc pairing to the
crossing-bearing components of `D`. -/
def liftCrossingComponent {α : Sort*} (f : Fin (4 * n) → α)
    (hturn : ∀ x, f (D.crossingTurn x) = f x)
    (hedge : ∀ x, f (D.edgePair.val x) = f x) :
    D.CrossingComponent → α :=
  Quotient.lift (fun x ↦ f x.val) fun _ _ hxy ↦
    hxy.apply_eq_of_apply_eq (f := fun x ↦ f x.val) fun x ↦ by
      simp only [componentPermOutgoing_apply, PDCode.componentPerm_apply, hturn, hedge]

/-- Evaluating `liftCrossingComponent` on an outgoing traversal class evaluates the underlying
half-edge function at that representative. -/
@[simp] theorem liftCrossingComponent_mk {α : Sort*} (f : Fin (4 * n) → α)
    (hturn : ∀ x, f (D.crossingTurn x) = f x)
    (hedge : ∀ x, f (D.edgePair.val x) = f x)
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.liftCrossingComponent f hturn hedge ⟦h⟧ = f h.val := by
  simp only [liftCrossingComponent, Quotient.lift_mk]

/-- Evaluating `liftCrossingComponent` on the crossing component of any half-edge, incoming or
outgoing, recovers the underlying half-edge function. -/
@[simp] theorem liftCrossingComponent_crossingComponentOfHalfEdge {α : Sort*}
    (f : Fin (4 * n) → α)
    (hturn : ∀ x, f (D.crossingTurn x) = f x)
    (hedge : ∀ x, f (D.edgePair.val x) = f x) (x : Fin (4 * n)) :
    D.liftCrossingComponent f hturn hedge (D.crossingComponentOfHalfEdge x) = f x :=
  D.apply_crossingComponentOfHalfEdge _ f hedge
    (fun h ↦ D.liftCrossingComponent_mk f hturn hedge h) x

end HalfEdge

/-- The number of crossing-bearing component classes is the native crossing-component count. -/
@[simp] theorem card_crossingComponent (D : OrientedPDCode n) :
    Nat.card D.CrossingComponent = D.toPDCode.crossingComponentCount := by
  rw [← orbitCount_def, orbitCount_componentPermOutgoing]

-- Not simp: the native sum-cardinality lemmas already expand the left-hand side.
/-- The labelled component carrier has exactly the native number of components. -/
theorem card_component (D : OrientedPDCode n) :
    Nat.card D.Component = D.toPDCode.componentCount := by
  simp [Component, PDCode.componentCount_eq]

/-- Every component either contains an outgoing half-edge or is a crossing-free label. -/
theorem component_cases (D : OrientedPDCode n) (c : D.Component) :
    (∃ h, D.componentOfOutgoing h = c) ∨ (∃ i, Sum.inr i = c) := by
  rcases c with c | i
  · obtain ⟨h, rfl⟩ := Quotient.mk_surjective c
    exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- A component is represented by a half-edge or by a crossing-free label. -/
theorem component_cases_halfEdge (D : OrientedPDCode n) (c : D.Component) :
    (∃ x, .inl (D.crossingComponentOfHalfEdge x) = c) ∨ (∃ i, .inr i = c) := by
  rcases D.component_cases c with ⟨h, rfl⟩ | hi
  · exact Or.inl ⟨h.val, D.inl_crossingComponentOfHalfEdge h⟩
  · exact Or.inr hi

/-- Transport components by an equivalence of outgoing traversals and a chosen bijection of
crossing-free labels. The latter is data, not just equality of component counts. -/
def componentEquiv (D : OrientedPDCode n) (E : OrientedPDCode m)
    (e : {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * m) // E.orientation h = true})
    (he : E.componentPermOutgoing = e.permCongr D.componentPermOutgoing)
    (isolated : Fin D.crossinglessComponentCount ≃ Fin E.crossinglessComponentCount) :
    D.Component ≃ E.Component :=
  Equiv.sumCongr (e.sameCycleQuotientCongr he) isolated

/-- Component transport sends a represented component to the transported representative. -/
@[simp] theorem componentEquiv_componentOfOutgoing (D : OrientedPDCode n) (E : OrientedPDCode m)
    (e : {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * m) // E.orientation h = true})
    (he : E.componentPermOutgoing = e.permCongr D.componentPermOutgoing)
    (isolated : Fin D.crossinglessComponentCount ≃ Fin E.crossinglessComponentCount)
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.componentEquiv E e he isolated (D.componentOfOutgoing h) =
      E.componentOfOutgoing (e h) := by
  simp only [componentEquiv, componentOfOutgoing, Equiv.sumCongr_apply, Sum.map_inl,
    sameCycleQuotientCongr_mk]

/-- If an outgoing half-edge equivalence acts on labels by a map commuting with arc pairing, then
component transport carries every half-edge's crossing-bearing component along that map. -/
theorem componentEquiv_inl_crossingComponentOfHalfEdge (D : OrientedPDCode n)
    (E : OrientedPDCode m)
    (e : {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * m) // E.orientation h = true})
    (he : E.componentPermOutgoing = e.permCongr D.componentPermOutgoing)
    (isolated : Fin D.crossinglessComponentCount ≃ Fin E.crossinglessComponentCount)
    (f : Fin (4 * n) → Fin (4 * m))
    (hf : ∀ h : {h : Fin (4 * n) // D.orientation h = true}, (e h).val = f h.val)
    (hedge : ∀ x, E.edgePair.val (f x) = f (D.edgePair.val x))
    (x : Fin (4 * n)) :
    D.componentEquiv E e he isolated (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl (E.crossingComponentOfHalfEdge (f x)) :=
  D.apply_crossingComponentOfHalfEdge
    (fun c ↦ D.componentEquiv E e he isolated (.inl c))
    (fun x ↦ .inl (E.crossingComponentOfHalfEdge (f x)))
    (fun x ↦ by rw [← hedge x, E.crossingComponentOfHalfEdge_edgePair])
    (fun h ↦ by
      have hsub : e h = ⟨f h.val, hf h ▸ (e h).property⟩ := Subtype.ext (hf h)
      rw [← componentOfOutgoing_def, componentEquiv_componentOfOutgoing, hsub,
        ← inl_crossingComponentOfHalfEdge])
    x

/-- Component transport acts on crossing-free circles by the supplied bijection. -/
@[simp] theorem componentEquiv_inr (D : OrientedPDCode n) (E : OrientedPDCode m)
    (e : {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * m) // E.orientation h = true})
    (he : E.componentPermOutgoing = e.permCongr D.componentPermOutgoing)
    (isolated : Fin D.crossinglessComponentCount ≃ Fin E.crossinglessComponentCount)
    (i : Fin D.crossinglessComponentCount) :
    D.componentEquiv E e he isolated (Sum.inr i) = Sum.inr (isolated i) := (rfl)

/-- Identity traversal and label bijections induce identity component transport. -/
@[simp] theorem componentEquiv_refl (D : OrientedPDCode n) :
    D.componentEquiv D (Equiv.refl _) (by ext h; simp) (Equiv.refl _) = Equiv.refl _ := by
  rw [componentEquiv, sameCycleQuotientCongr_refl, Equiv.sumCongr_refl]

/-- Inverting component transport reverses both traversal and crossing-free label bijections. -/
@[simp] theorem componentEquiv_symm (D : OrientedPDCode n) (E : OrientedPDCode m)
    (e : {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * m) // E.orientation h = true})
    (he : E.componentPermOutgoing = e.permCongr D.componentPermOutgoing)
    (isolated : Fin D.crossinglessComponentCount ≃ Fin E.crossinglessComponentCount) :
    (D.componentEquiv E e he isolated).symm =
      E.componentEquiv D e.symm (by ext h; simp [he]) isolated.symm := by
  simp only [componentEquiv, Equiv.sumCongr_symm, sameCycleQuotientCongr_symm]

/-- Component transport respects composition, including the chosen crossing-free labels. -/
theorem componentEquiv_trans (D : OrientedPDCode n) (E : OrientedPDCode m)
    (F : OrientedPDCode r)
    (e : {h : Fin (4 * n) // D.orientation h = true} ≃
      {h : Fin (4 * m) // E.orientation h = true})
    (f : {h : Fin (4 * m) // E.orientation h = true} ≃
      {h : Fin (4 * r) // F.orientation h = true})
    (he : E.componentPermOutgoing = e.permCongr D.componentPermOutgoing)
    (hf : F.componentPermOutgoing = f.permCongr E.componentPermOutgoing)
    (i : Fin D.crossinglessComponentCount ≃ Fin E.crossinglessComponentCount)
    (j : Fin E.crossinglessComponentCount ≃ Fin F.crossinglessComponentCount) :
    (D.componentEquiv E e he i).trans (E.componentEquiv F f hf j) =
      D.componentEquiv F (e.trans f) (by ext h; simp [hf, he]) (i.trans j) := by
  simp only [componentEquiv, Equiv.sumCongr_trans, sameCycleQuotientCongr_trans]

/-- Native relabelling conjugates the outgoing traversal and keeps the crossing-free labels
fixed. -/
def relabelComponentEquiv (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    D.Component ≃ (D.relabel half cross).Component :=
  D.componentEquiv _ (D.relabelOutgoingEquiv half cross)
    (D.componentPermOutgoing_relabel half cross) (finCongr (by simp))

/-- Relabelling transports the component of an outgoing half-edge to that of its image. -/
@[simp] theorem relabelComponentEquiv_componentOfOutgoing (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.relabelComponentEquiv half cross (D.componentOfOutgoing h) =
      (D.relabel half cross).componentOfOutgoing (D.relabelOutgoingEquiv half cross h) := by
  exact D.componentEquiv_componentOfOutgoing _ _ _ _ h

/-- Relabelling transports the crossing-bearing component of every half-edge to that of its
image. -/
@[simp] theorem relabelComponentEquiv_inl_crossingComponentOfHalfEdge (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (x : Fin (4 * n)) :
    D.relabelComponentEquiv half cross (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl ((D.relabel half cross).crossingComponentOfHalfEdge (half x)) := by
  exact D.componentEquiv_inl_crossingComponentOfHalfEdge _ (D.relabelOutgoingEquiv half cross)
    (D.componentPermOutgoing_relabel half cross) (finCongr (by simp)) half
    (fun _ ↦ by simp) (fun _ ↦ by simp) x

/-- Relabelling fixes each crossing-free component label. -/
@[simp] theorem relabelComponentEquiv_inr (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (i : Fin D.crossinglessComponentCount) :
    D.relabelComponentEquiv half cross (Sum.inr i) =
      Sum.inr (Fin.cast (by simp) i) := (rfl)

/-- Relabelling carries the component of every half-edge to the component of its image. -/
@[simp] theorem relabelComponentEquiv_inl_crossingComponentOfHalfEdge (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (x : Fin (4 * n)) :
    D.relabelComponentEquiv half cross (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl ((D.relabel half cross).crossingComponentOfHalfEdge (half x)) :=
  D.componentEquiv_inl_crossingComponentOfHalfEdge _ _ _ _ half (fun _ ↦ by simp)
    (fun _ ↦ by simp) x

/-- Native mirroring preserves component representatives and crossing-free labels. -/
def mirrorComponentEquiv (D : OrientedPDCode n) : D.Component ≃ D.mirror.Component :=
  D.componentEquiv _ D.mirrorOutgoingEquiv D.componentPermOutgoing_mirror (finCongr (by simp))

/-- Mirroring transports the component of each outgoing half-edge. -/
@[simp] theorem mirrorComponentEquiv_componentOfOutgoing (D : OrientedPDCode n)
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.mirrorComponentEquiv (D.componentOfOutgoing h) =
      D.mirror.componentOfOutgoing (D.mirrorOutgoingEquiv h) := by
  exact D.componentEquiv_componentOfOutgoing _ _ _ _ h

/-- Mirroring keeps the crossing-bearing component of every half-edge. -/
@[simp] theorem mirrorComponentEquiv_inl_crossingComponentOfHalfEdge (D : OrientedPDCode n)
    (x : Fin (4 * n)) :
    D.mirrorComponentEquiv (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl (D.mirror.crossingComponentOfHalfEdge x) := by
  exact D.componentEquiv_inl_crossingComponentOfHalfEdge _ D.mirrorOutgoingEquiv
    D.componentPermOutgoing_mirror (finCongr (by simp)) id
    (fun _ ↦ by simp) (fun _ ↦ by simp) x

/-- Mirroring fixes each crossing-free component label. -/
@[simp] theorem mirrorComponentEquiv_inr (D : OrientedPDCode n)
    (i : Fin D.crossinglessComponentCount) :
    D.mirrorComponentEquiv (Sum.inr i) = Sum.inr (Fin.cast (by simp) i) := (rfl)

/-- Reversing every component orientation sends each link component to itself, traversed
backwards. The component of an outgoing half-edge goes to the component of the far end of its
arc, which is outgoing after reversal, and every crossing-free label is kept. -/
def reverseComponentEquiv (D : OrientedPDCode n) : D.Component ≃ D.reverse.Component :=
  Equiv.sumCongr
    (Quotient.congr D.reverseOutgoingEquiv fun a b ↦ by
      rw [componentPermOutgoing_reverse]
      exact sameCycle_inv.symm.trans (sameCycle_permCongr _ D.reverseOutgoingEquiv).symm)
    (finCongr (by simp))

/-- Reversal sends the component of an outgoing half-edge to the component of the far end of its
arc, an outgoing half-edge of the reversal. -/
@[simp] theorem reverseComponentEquiv_componentOfOutgoing (D : OrientedPDCode n)
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.reverseComponentEquiv (D.componentOfOutgoing h) =
      D.reverse.componentOfOutgoing (D.reverseOutgoingEquiv h) := (rfl)

/-- **Reversal keeps every half-edge on its component**, incoming and outgoing alike. -/
@[simp] theorem reverseComponentEquiv_inl_crossingComponentOfHalfEdge (D : OrientedPDCode n)
    (x : Fin (4 * n)) :
    D.reverseComponentEquiv (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl (D.reverse.crossingComponentOfHalfEdge x) := by
  apply D.apply_crossingComponentOfHalfEdge (fun c ↦ D.reverseComponentEquiv (.inl c))
    (fun y ↦ .inl (D.reverse.crossingComponentOfHalfEdge y))
  · intro y
    rw [← show D.reverse.edgePair.val y = D.edgePair.val y by rw [reverse_toPDCode],
      D.reverse.crossingComponentOfHalfEdge_edgePair]
  · rintro ⟨y, hy⟩
    rw [D.reverse.crossingComponentOfHalfEdge_of_incoming y (by simp [hy])]
    simp only [reverseComponentEquiv, Equiv.sumCongr_apply, Sum.map_inl, Quotient.congr_mk]
    congr 2
    apply Subtype.ext
    simp

/-- Inverse reversal transports an outgoing representative using the inverse outgoing map. -/
@[simp] theorem reverseComponentEquiv_symm_componentOfOutgoing (D : OrientedPDCode n)
    (h : {h : Fin (4 * n) // D.reverse.orientation h = true}) :
    D.reverseComponentEquiv.symm (D.reverse.componentOfOutgoing h) =
      D.componentOfOutgoing (D.reverseOutgoingEquiv.symm h) := by
  apply D.reverseComponentEquiv.injective
  simp

/-- Reversal keeps every crossing-free component label. -/
@[simp] theorem reverseComponentEquiv_inr (D : OrientedPDCode n)
    (i : Fin D.crossinglessComponentCount) :
    D.reverseComponentEquiv (.inr i) = .inr (Fin.cast (by simp) i) := (rfl)

/-- Undoing the reversal keeps every half-edge on its component. -/
@[simp] theorem reverseComponentEquiv_symm_inl_crossingComponentOfHalfEdge (D : OrientedPDCode n)
    (x : Fin (4 * n)) :
    D.reverseComponentEquiv.symm (.inl (D.reverse.crossingComponentOfHalfEdge x)) =
      .inl (D.crossingComponentOfHalfEdge x) := by
  rw [Equiv.symm_apply_eq, reverseComponentEquiv_inl_crossingComponentOfHalfEdge]

/-- Undoing the reversal keeps every crossing-free component label. -/
@[simp] theorem reverseComponentEquiv_symm_inr (D : OrientedPDCode n)
    (i : Fin D.reverse.crossinglessComponentCount) :
    D.reverseComponentEquiv.symm (.inr i) = .inr (Fin.cast (by simp) i) := (rfl)

/-- Transport the components of a code along an equality of codes. Operations on PD-codes that
agree only up to such an equality, such as a move followed by reversal and reversal followed by
the move, compare their component bijections through it. -/
def componentEquivOfEq {D E : OrientedPDCode n} (h : D = E) : D.Component ≃ E.Component :=
  Equiv.cast (congrArg Component h)

/-- Transport along reflexivity fixes every component. -/
@[simp] theorem componentEquivOfEq_rfl (D : OrientedPDCode n) :
    componentEquivOfEq (rfl : D = D) = Equiv.refl _ := (rfl)

/-- Inverting a transport reverses the equality of codes. -/
@[simp] theorem componentEquivOfEq_symm {D E : OrientedPDCode n} (h : D = E) :
    (componentEquivOfEq h).symm = componentEquivOfEq h.symm := by
  subst h
  rfl

/-- Two consecutive transports compose along the transitive equality. -/
theorem componentEquivOfEq_trans {D E F : OrientedPDCode n} (h : D = E) (k : E = F) :
    (componentEquivOfEq h).trans (componentEquivOfEq k) = componentEquivOfEq (h.trans k) := by
  subst h k
  rfl

/-- Transport along an equality of codes keeps the same outgoing representative. -/
@[simp] theorem componentEquivOfEq_componentOfOutgoing {D E : OrientedPDCode n} (h : D = E)
    (x : {x : Fin (4 * n) // D.orientation x = true}) :
    componentEquivOfEq h (D.componentOfOutgoing x) =
      E.componentOfOutgoing ⟨x.val, h ▸ x.property⟩ := by
  subst h
  rfl

/-- Transport along an equality of codes keeps every half-edge on its component. -/
@[simp] theorem componentEquivOfEq_inl_crossingComponentOfHalfEdge {D E : OrientedPDCode n}
    (h : D = E) (x : Fin (4 * n)) :
    componentEquivOfEq h (.inl (D.crossingComponentOfHalfEdge x)) =
      .inl (E.crossingComponentOfHalfEdge x) := by
  subst h
  rfl

/-- Transport along an equality of codes keeps every crossing-free component label. -/
@[simp] theorem componentEquivOfEq_inr {D E : OrientedPDCode n} (h : D = E)
    (i : Fin D.crossinglessComponentCount) :
    componentEquivOfEq h (.inr i) = .inr (Fin.cast (by rw [h]) i) := by
  subst h
  rfl

/-- Reversing twice transports the component along the double-reversal equality. -/
@[simp] theorem reverseComponentEquiv_reverseComponentEquiv (D : OrientedPDCode n)
    (c : D.Component) :
    D.reverse.reverseComponentEquiv (D.reverseComponentEquiv c) =
      componentEquivOfEq D.reverse_reverse.symm c := by
  rcases D.component_cases_halfEdge c with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> simp

/-- **Relabelling commutes with orientation reversal on components.** Relabelling and then
reversing every component sends each component where reversing first and then relabelling does,
the two codes being equal by `OrientedPDCode.reverse_relabel`. -/
theorem reverseComponentEquiv_relabelComponentEquiv (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (c : D.Component) :
    (D.relabel half cross).reverseComponentEquiv (D.relabelComponentEquiv half cross c) =
      componentEquivOfEq (D.reverse_relabel half cross).symm
        (D.reverse.relabelComponentEquiv half cross (D.reverseComponentEquiv c)) := by
  rcases D.component_cases_halfEdge c with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> simp

/-- A labelling of the crossing-free circles by orientations with the prescribed multiset.
Repeated orientations still occupy distinct labels. -/
abbrev CrossinglessLabeling (D : OrientedPDCode n) :=
  {o : Fin D.crossinglessComponentCount → Bool //
    Finset.univ.val.map o = D.crossinglessComponents}

namespace CrossinglessLabeling

/-- Crossing-free circles admit orientation labels, including when there are no such circles. -/
instance (D : OrientedPDCode n) : Nonempty D.CrossinglessLabeling := by
  obtain ⟨o, ho⟩ := D.crossinglessComponents.exists_map_univ_eq
    (X := Fin D.crossinglessComponentCount) (by simp)
  exact ⟨⟨o, ho⟩⟩

/-- Transport a crossing-free labelling between codes with the same orientation multiset.
The numerical label of each circle is kept. -/
def cast {D : OrientedPDCode n} {E : OrientedPDCode m} (o : D.CrossinglessLabeling)
    (h : E.crossinglessComponents = D.crossinglessComponents) : E.CrossinglessLabeling :=
  ⟨o.val ∘ (finCongr (E.card_crossinglessComponents.symm.trans
    ((congrArg Multiset.card h).trans D.card_crossinglessComponents))), by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, o.property, h]⟩

/-- At any target numerical label, equality transport retains the original circle orientation. -/
@[simp] theorem cast_apply {D : OrientedPDCode n} {E : OrientedPDCode m}
    (o : D.CrossinglessLabeling) (h : E.crossinglessComponents = D.crossinglessComponents)
    (j : Fin E.crossinglessComponentCount) :
    (o.cast h).val j = o.val (Fin.cast (E.card_crossinglessComponents.symm.trans
      ((congrArg Multiset.card h).trans D.card_crossinglessComponents)) j) := (rfl)

/-- Transport by the reflexive equality keeps every circle orientation and numerical label. -/
@[simp] theorem cast_rfl {D : OrientedPDCode n} (o : D.CrossinglessLabeling) :
    o.cast rfl = o := by
  apply Subtype.ext
  rfl

/-- Successive equality transports compose without changing the numerical circle labels. -/
theorem cast_trans {D : OrientedPDCode n} {E : OrientedPDCode m} {F : OrientedPDCode r}
    (o : D.CrossinglessLabeling) (h : E.crossinglessComponents = D.crossinglessComponents)
    (k : F.crossinglessComponents = E.crossinglessComponents) :
    (o.cast h).cast k = o.cast (k.trans h) := by
  apply Subtype.ext
  funext j
  simp only [cast_apply]
  rfl

/-- Reindex the crossing-free labels, keeping their orientation multiset unchanged. -/
def reindex {D : OrientedPDCode n} (o : D.CrossinglessLabeling)
    (e : Equiv.Perm (Fin D.crossinglessComponentCount)) : D.CrossinglessLabeling :=
  ⟨o.val ∘ e, by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    exact o.property⟩

/-- The reindexed orientation at a label is the old orientation at its image. -/
@[simp] theorem reindex_apply {D : OrientedPDCode n} (o : D.CrossinglessLabeling)
    (e : Equiv.Perm (Fin D.crossinglessComponentCount))
    (i : Fin D.crossinglessComponentCount) :
    (o.reindex e).val i = o.val (e i) := (rfl)

/-- Reindexing by the identity changes no orientation labels. -/
@[simp] theorem reindex_refl {D : OrientedPDCode n} (o : D.CrossinglessLabeling) :
    o.reindex (Equiv.refl _) = o := by
  apply Subtype.ext
  rfl

/-- Reindexing composes contravariantly, as precomposition of the orientation function. -/
theorem reindex_trans {D : OrientedPDCode n} (o : D.CrossinglessLabeling)
    (e f : Equiv.Perm (Fin D.crossinglessComponentCount)) :
    o.reindex (e.trans f) = (o.reindex f).reindex e := by
  apply Subtype.ext
  rfl

/-- The number of labels of a given orientation is its multiplicity in the native multiset. -/
@[simp] theorem occCount_val {D : OrientedPDCode n} (o : D.CrossinglessLabeling) (b : Bool) :
    Function.occCount o.val b = D.crossinglessComponents.count b := by
  rw [Function.occCount_eq_count_map_univ, o.property]

/-- Any two choices of orientation labels differ by a permutation of the individual circles. -/
theorem exists_reindex_eq {D : OrientedPDCode n} (o p : D.CrossinglessLabeling) :
    ∃ e : Equiv.Perm (Fin D.crossinglessComponentCount), p.reindex e = o := by
  obtain ⟨e, he⟩ := Function.exists_perm_of_map_univ_eq (o.property.trans p.property.symm)
  exact ⟨e, Subtype.ext he⟩

/-- Flip the orientation of every crossing-free circle in the reversal, keeping its numerical
label. -/
def reverse {D : OrientedPDCode n} (o : D.CrossinglessLabeling) :
    D.reverse.CrossinglessLabeling :=
  ⟨fun i ↦ !o.val (Fin.cast (by simp) i), by
    have h : D.reverse.crossinglessComponentCount = D.crossinglessComponentCount := by simp
    calc Finset.univ.val.map (fun i ↦ !o.val (Fin.cast h i))
        = (Finset.univ.val.map (finCongr h)).map ((!·) ∘ o.val) := by
          rw [Multiset.map_map]
          rfl
      _ = (Finset.univ.val.map o.val).map (!·) := by
          rw [Multiset.map_univ_val_equiv, Multiset.map_map]
      _ = D.reverse.crossinglessComponents := by
          rw [o.property, reverse_crossinglessComponents]⟩

/-- At each numerical label, the reversal has the opposite of the original circle orientation. -/
@[simp] theorem reverse_apply {D : OrientedPDCode n} (o : D.CrossinglessLabeling)
    (i : Fin D.reverse.crossinglessComponentCount) :
    o.reverse.val i = !o.val (Fin.cast (by simp) i) := (rfl)

/-- Reversing twice restores the circle orientations at the same numerical labels. -/
@[simp] theorem reverse_reverse {D : OrientedPDCode n} (o : D.CrossinglessLabeling) :
    o.reverse.reverse = o.cast (congrArg crossinglessComponents D.reverse_reverse) := by
  apply Subtype.ext
  funext j
  simp only [reverse_apply, cast_apply, Bool.not_not]
  rfl

/-- Equality transport commutes with flipping the circle orientations under reversal. -/
theorem reverse_cast {D : OrientedPDCode n} {E : OrientedPDCode m}
    (o : D.CrossinglessLabeling) (h : E.crossinglessComponents = D.crossinglessComponents) :
    (o.cast h).reverse = o.reverse.cast
      (by simpa only [reverse_crossinglessComponents] using congrArg (Multiset.map (!·)) h) := by
  apply Subtype.ext
  funext j
  simp only [reverse_apply, cast_apply]
  rfl

end CrossinglessLabeling

end TauCeti.OrientedPDCode
