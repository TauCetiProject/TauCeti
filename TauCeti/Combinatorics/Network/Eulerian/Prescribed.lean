/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Eulerian.Bijection
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.Finset.ListOrders

/-!
# Eulerian circuits with prescribed last exits

Fix a first arrow out of `s` and a spanning arborescence toward `s`, specifying an actual
arrow at each nonroot vertex, not just its parent. In a balanced arrow family, the number
of Eulerian circuits with these data is the product of `(outDegree Q x - 1)!` over all
vertices `x`. In particular this count is independent of the chosen arborescence, even
when several parallel arrows lead to the same parent.

This is the fixed-tree count in the proof of the BEST theorem (R. P. Stanley, *Topics in
Algebraic Combinatorics*, author's draft of 1 February 2013, Theorem 10.2, pp. 191–192).
`TauCeti.LastExitOrders.card_head_last_eq` counts the local orders without assuming balance;
`TauCeti.ArrowWalk.card_isEulerianCircuit_head_isLastExit_eq` transfers the count through
`TauCeti.ArrowWalk.eulerianCircuitEquivLastExitOrders`.
-/

public section

namespace TauCeti

open Finset

variable {V : Type*} {Q : V → V → Type*} {s t : V} {p : V → V}
  [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Fixing the first departure at the root and the last departure at every other vertex
leaves all remaining departures independently orderable. The prescribed last arrows must
point along an arborescence, but the arrow family need not be balanced. -/
theorem LastExitOrders.card_head_last_eq (e : Q s t) (hp : IsArborescence s p)
    (last : ∀ x : {x // x ≠ s}, Q x (p x)) :
    Nat.card {a : LastExitOrders Q s // (a.orders s).head? = some ⟨s, t, e⟩ ∧
      ∀ x : {x // x ≠ s}, (a.orders x).getLast? = some ⟨x, p x, last x⟩} =
        ∏ x, (outDegree Q x - 1).factorial := by
  classical
  let orders (x : V) := {l : List (Σ u v, Q u v) // l.Nodup ∧ (∀ a, a ∈ l ↔ a.1 = x) ∧
    if hx : x = s then l.head? = some ⟨s, t, e⟩ else
      l.getLast? = some ⟨x, p x, last ⟨x, hx⟩⟩}
  -- The prescribed arrows already determine the parent, so only the lists vary.
  refine (Nat.card_congr (β := ∀ x, orders x) ?_).trans ?_
  · exact {
      toFun := fun a x ↦ ⟨a.val.orders x, a.val.nodup_orders x, a.val.mem_orders x, by
        split_ifs with hx
        · exact hx.symm ▸ a.property.1
        · exact a.property.2 ⟨x, hx⟩⟩
      invFun := fun f ↦ ⟨{
        parent := p
        isArborescence := hp
        orders := fun x ↦ (f x).val
        nodup_orders := fun x ↦ (f x).property.1
        mem_orders := fun x ↦ (f x).property.2.1
        last := fun x hx ↦ ⟨last ⟨x, hx⟩, by
          simpa only [dite_eq_right hx] using (f x).property.2.2⟩ },
        by simpa using (f s).property.2.2,
        fun x ↦ by simpa only [dite_eq_right x.property] using (f x).property.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (LastExitOrders.ext rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_pi]
  refine prod_congr rfl fun x _ ↦ ?_
  let out := univ.filter (fun a : Σ u v, Q u v ↦ a.1 = x)
  have hcard : out.card = outDegree Q x := card_filter_fst_eq_outDegree Q x
  rw [← hcard]
  by_cases hx : x = s
  · simpa [orders, hx, out] using out.natCard_nodup_lists_head?
      (a := ⟨s, t, e⟩) (by simp [out, hx])
  · simpa [orders, hx, out] using out.natCard_nodup_lists_getLast?
      (a := ⟨x, p x, last ⟨x, hx⟩⟩) (by simp [out])

/-- **BEST with prescribed last exits.** In a balanced multidigraph, the number of Eulerian
circuits beginning with `e` and leaving each nonroot vertex for the last time along the
specified arrow of a spanning arborescence is the product of the departure factorials. -/
theorem ArrowWalk.card_isEulerianCircuit_head_isLastExit_eq
    (hbal : ∀ x, inDegree Q x = outDegree Q x) (e : Q s t) (hp : IsArborescence s p)
    (last : ∀ x : {x // x ≠ s}, Q x (p x)) :
    Nat.card {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩ ∧
      ∀ x : {x // x ≠ s}, c.IsLastExit (last x)} = ∏ x, (outDegree Q x - 1).factorial := by
  classical
  have hout (x : V) (hx : x ≠ s) : ∃ y, Nonempty (Q x y) := ⟨p x, ⟨last ⟨x, hx⟩⟩⟩
  rw [← LastExitOrders.card_head_last_eq e hp last]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((eulerianCircuitEquivLastExitOrders hbal hout).subtypeEquiv fun c ↦ ?_))
  simp only [eulerianCircuitEquivLastExitOrders_apply_orders, head?_outgoingArrows_start,
    isLastExit_iff_getLast?_outgoingArrows]

end TauCeti
