/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Eulerian.Ordered
import Mathlib.Data.Fintype.List

/-!
# The last-exit bijection

An Eulerian circuit orders the outgoing arrows at every vertex. The final departures from
the vertices other than its initial vertex form an arborescence toward that vertex.
Conversely, in a finite balanced arrow family, local orders with this property reconstruct
the circuit uniquely.

`TauCeti.LastExitOrders` bundles the local orders and their parent arborescence. Its
extensionality theorem uses only the orders: the parents are determined by the targets of
the final departures. Parallel arrows retain their identities, and loops are allowed in
the orders but cannot be nonroot last exits.

`TauCeti.ArrowWalk.eulerianCircuitEquivLastExitOrders` is the resulting bijection when every
nonroot vertex has an outgoing arrow. Its restriction
`TauCeti.ArrowWalk.eulerianCircuitHeadEquivLastExitOrders` prescribes the first arrow by
prescribing the first departure at the root. These are the combinatorial correspondences
underlying the BEST enumeration of Eulerian circuits.

The construction follows R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft
of 1 February 2013, proof of Theorem 10.2, pp. 191–192, using the last-exit and reconstruction
theorems in the imported modules.
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*} {s : V}

/-- Orders of all outgoing arrows, whose last departures away from the root follow a
spanning arborescence toward it. The order at the root is unrestricted. -/
structure LastExitOrders (Q : V → V → Type*) (s : V) where
  /-- The parent determined by the target of each nonroot last departure. -/
  parent : V → V
  /-- Following the parents leads to the root, which is fixed. -/
  isArborescence : IsArborescence s parent
  /-- The departure order at each vertex, retaining arrow identities. -/
  orders : V → List (Σ u v, Q u v)
  /-- No outgoing arrow occurs twice. -/
  nodup_orders : ∀ x, (orders x).Nodup
  /-- Each order contains exactly the arrows with its prescribed source. -/
  mem_orders : ∀ x a, a ∈ orders x ↔ a.1 = x
  /-- The final departure at each nonroot vertex goes to its parent. -/
  last : ∀ x, x ≠ s → ∃ e : Q x (parent x),
    (orders x).getLast? = some ⟨x, parent x, e⟩

namespace LastExitOrders

attribute [simp] nodup_orders mem_orders

/-- Departure orders determine all the last-exit data, including the parent function. -/
@[ext]
theorem ext {a b : LastExitOrders Q s} (h : a.orders = b.orders) : a = b := by
  have hp : a.parent = b.parent := by
    funext x
    by_cases hx : x = s
    · subst x
      exact a.isArborescence.apply_root.trans b.isArborescence.apply_root.symm
    obtain ⟨e, he⟩ := a.last x hx
    obtain ⟨f, hf⟩ := b.last x hx
    rw [h, hf] at he
    exact congrArg (fun z : Σ u v, Q u v ↦ z.2.1) (Option.some.inj he).symm
  cases a
  cases b
  cases hp
  cases h
  rfl

/-- A finite arrow family has only finitely many compatible last-exit orders. -/
instance [Finite V] [∀ u v, Finite (Q u v)] : Finite (LastExitOrders Q s) := by
  classical
  let := Fintype.ofFinite V
  let (u v : V) : Fintype (Q u v) := Fintype.ofFinite _
  apply Finite.of_injective
    (fun a : LastExitOrders Q s ↦ fun x ↦ (⟨a.orders x, a.nodup_orders x⟩ :
      {l : List (Σ u v, Q u v) // l.Nodup}))
  intro a b h
  exact ext (funext fun x ↦ congrArg Subtype.val (congrFun h x))

end LastExitOrders

namespace ArrowWalk

/-- A finite arrow family has only finitely many Eulerian circuits at each root,
without any balance or degree assumption. -/
instance [Finite V] [∀ u v, Finite (Q u v)] :
    Finite {c : ArrowWalk Q s s // c.IsEulerianCircuit} := by
  classical
  let := Fintype.ofFinite V
  let (u v : V) : Fintype (Q u v) := Fintype.ofFinite _
  apply Finite.of_injective
    (fun c : {c : ArrowWalk Q s s // c.IsEulerianCircuit} ↦ fun x ↦
      (⟨c.val.outgoingArrows x, nodup_outgoingArrows c.property.nodup_arrows x⟩ :
        {l : List (Σ u v, Q u v) // l.Nodup}))
  intro c d h
  exact Subtype.ext (eq_of_outgoingArrows_eq c.val d.val
    (fun x ↦ congrArg Subtype.val (congrFun h x)))

variable [DecidableEq V]

/-- The outgoing orders and last-exit arborescence of an Eulerian circuit. Only the nonroot
vertices need outgoing arrows; the root may carry the empty circuit. -/
noncomputable def IsEulerianCircuit.lastExitOrders {c : ArrowWalk Q s s}
    (hc : c.IsEulerianCircuit) (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y)) :
    LastExitOrders Q s where
  parent := (hc.existsUnique_isArborescence_and_isLastExit hout).choose
  isArborescence := (hc.existsUnique_isArborescence_and_isLastExit hout).choose_spec.1.1
  orders := c.outgoingArrows
  nodup_orders := nodup_outgoingArrows hc.nodup_arrows
  mem_orders x a := by simp [hc.mem_arrows a]
  last x hx := by
    obtain ⟨e, he⟩ :=
      (hc.existsUnique_isArborescence_and_isLastExit hout).choose_spec.1.2 x hx
    exact ⟨e, (isLastExit_iff_getLast?_outgoingArrows c e).mp he⟩

/-- The orders extracted from a circuit are its chronological departures. -/
@[simp]
theorem IsEulerianCircuit.lastExitOrders_orders {c : ArrowWalk Q s s}
    (hc : c.IsEulerianCircuit) (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y)) :
    (hc.lastExitOrders hout).orders = c.outgoingArrows := (rfl)

variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- The last-exit bijection for a finite balanced arrow family: Eulerian circuits at `s`
correspond to departure orders whose nonroot last departures form an arborescence toward `s`.
Every nonroot vertex must have an outgoing arrow, so no isolated vertex is lost. -/
noncomputable def eulerianCircuitEquivLastExitOrders
    (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y)) :
    {c : ArrowWalk Q s s // c.IsEulerianCircuit} ≃ LastExitOrders Q s :=
  Equiv.ofBijective (fun c ↦ c.property.lastExitOrders hout) <| by
    constructor
    · intro c d h
      apply Subtype.ext
      apply eq_of_outgoingArrows_eq
      exact congrFun (congrArg LastExitOrders.orders h)
    · intro a
      obtain ⟨c, hc, _⟩ := existsUnique_isEulerianCircuit_outgoingArrows_eq a.orders
        a.nodup_orders a.mem_orders hbal a.isArborescence a.last
      refine ⟨⟨c, hc.1⟩, LastExitOrders.ext ?_⟩
      exact funext hc.2

/-- The forward bijection records the departures of the given circuit. -/
@[simp]
theorem eulerianCircuitEquivLastExitOrders_apply_orders
    (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y))
    (c : {c : ArrowWalk Q s s // c.IsEulerianCircuit}) :
    (eulerianCircuitEquivLastExitOrders hbal hout c).orders = c.val.outgoingArrows := (rfl)

/-- The inverse bijection realizes the prescribed departure orders. -/
@[simp]
theorem outgoingArrows_eulerianCircuitEquivLastExitOrders_symm
    (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y)) (a : LastExitOrders Q s) (x : V) :
    ((eulerianCircuitEquivLastExitOrders hbal hout).symm a).val.outgoingArrows x =
      a.orders x := by
  simpa only [eulerianCircuitEquivLastExitOrders_apply_orders] using
    congrArg (fun b : LastExitOrders Q s ↦ b.orders x)
      ((eulerianCircuitEquivLastExitOrders hbal hout).apply_symm_apply a)

/-- The last-exit bijection restricted to circuits beginning with the given arrow. Its
only additional constraint on the orders is the first departure at the root. -/
noncomputable def eulerianCircuitHeadEquivLastExitOrders
    (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y)) {t : V} (e : Q s t) :
    {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} ≃
      {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((eulerianCircuitEquivLastExitOrders hbal hout).subtypeEquiv fun c ↦ by simp)

/-- Restricting the bijection to a first arrow still records all departure orders. -/
@[simp]
theorem eulerianCircuitHeadEquivLastExitOrders_apply_orders
    (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y)) {t : V} (e : Q s t)
    (c : {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩}) :
    (eulerianCircuitHeadEquivLastExitOrders hbal hout e c).val.orders =
      c.val.outgoingArrows := (rfl)

/-- The inverse restricted bijection realizes the departure orders with the prescribed
first arrow. -/
@[simp]
theorem outgoingArrows_eulerianCircuitHeadEquivLastExitOrders_symm
    (hbal : ∀ x, inDegree Q x = outDegree Q x)
    (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y)) {t : V} (e : Q s t)
    (a : {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩}) (x : V) :
    ((eulerianCircuitHeadEquivLastExitOrders hbal hout e).symm a).val.outgoingArrows x =
      a.val.orders x := by
  simpa only [eulerianCircuitHeadEquivLastExitOrders_apply_orders] using
    congrArg (fun b : {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩} ↦
      b.val.orders x) ((eulerianCircuitHeadEquivLastExitOrders hbal hout e).apply_symm_apply a)

end ArrowWalk

end TauCeti
