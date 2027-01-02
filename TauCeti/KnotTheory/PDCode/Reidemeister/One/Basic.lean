/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Kauffman
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# The first Reidemeister move on PD-codes

The first Reidemeister move adds a kink to an arc of a diagram: the arc is cut open and a small
loop crossing itself once is spliced in. On a PD-code with `n` crossings,
`TauCeti.PDCode.reidemeisterOne D h b` adds this kink to the arc ending at the half-edge `h`. The
new crossing is the last one, `Fin.last n`, and its four slots take the last four half-edge
positions (`TauCeti.PDCode.halfEdgeSuccEquiv`). Slot `0` is joined to `h`, slot `1` to the other
end of the old arc, and slots `2` and `3` to each other. So the strand coming from `h` enters at
slot `0`, leaves through slot `2`, comes back round the loop into slot `3`, and leaves through
slot `1`. The Boolean `b` is the over-pair indicator of the new crossing. With `b = true` the
crossing looks like the one of `TauCeti.PDCode.kink`, which is the kink added to a crossing-free
circle instead.

The move keeps the number of components. A state of the new code leaves the circles of its
restriction to the old crossings, plus one more exactly when its smoothing at the new crossing joins
slot `2` to slot `3` and so cuts the loop off; the other smoothing runs along the kink. That first
smoothing is the `A`-smoothing when `b = true` and the `B`-smoothing when `b = false`, so the
Kauffman bracket gets multiplied by `a * δ + a⁻¹ = -a ^ 3` when `b = true` and by
`a + a⁻¹ * δ = -a⁻¹ ^ 3` when `b = false`, where `δ = -(a ^ 2 + a⁻¹ ^ 2)`. Up to this framing factor
the bracket is invariant under the first Reidemeister move. The writhe of an oriented code corrects
that factor, and the second and third moves leave the bracket unchanged; neither is treated here.

## Main definitions

* `TauCeti.PDCode.reidemeisterOne`: add a kink to an arc of a PD-code.

## Main results

* `TauCeti.PDCode.stateLoopCount_reidemeisterOne`: a state of the new code leaves one circle more
  than its restriction to the old crossings exactly when it cuts off the loop of the kink.
* `TauCeti.PDCode.crossingComponentCount_reidemeisterOne`: the move keeps the number of
  components.
* `TauCeti.PDCode.kauffmanBracket_reidemeisterOne`: the move multiplies the Kauffman bracket by
  `-a ^ 3` or `-a⁻¹ ^ 3`, depending on the crossing it adds.
* `TauCeti.PDCode.mirror_reidemeisterOne`: mirroring the new code adds the mirror kink to the
  mirror code.

## References

* L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), 395-407.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997), Chapter 1 (the
  Reidemeister moves) and Chapter 3 (the bracket under the Reidemeister moves).
* M. Mastin, *Links and Planar Diagram Codes*, Definitions 2-3 (the PD convention).
-/

public section

namespace TauCeti

open Equiv Equiv.Perm TemperleyLieb

namespace PDCode

variable {n : ℕ}

section Kink

/-! ### The arcs of a kink, on the sum of the old half-edges and the new slots

A kink's arcs are built as a permutation of `α ⊕ Fin 4`: `α` holds the old half-edges and
`Fin 4` the four slots of the new crossing. With `e` the old arcs and `h` a half-edge, the
arc from `h` to `e h` is cut and spliced through the slots. This helper and the orbit counts
below serve only the proofs in this file. -/

variable {α : Type*} [DecidableEq α] {e : Perm α} {h : α}

/-- The arcs of the code with a kink added at `h`: slot `0` is joined to `h`, slot `1` to `e h`,
slot `2` to slot `3`, and every other half-edge to its old partner. It is `e` together with the
arcs `0`-`1` and `2`-`3` of `TauCeti.PDCode.kink`, conjugated by the transposition of `e h` with
slot `0`. -/
private def kinkPerm (e : Perm α) (h : α) : Perm (α ⊕ Fin 4) :=
  swap (.inl (e h)) (.inr 0) * Perm.sumCongr e (slotSmoothing true) * swap (.inl (e h)) (.inr 0)

private theorem kinkPerm_inl_self (hne : e h ≠ h) : kinkPerm e h (.inl h) = .inr 0 := by
  simp [kinkPerm, swap_apply_of_ne_of_ne, Ne.symm hne]

private theorem kinkPerm_inr_zero (he : e (e h) = h) (hne : e h ≠ h) :
    kinkPerm e h (.inr 0) = .inl h := by
  simp [kinkPerm, swap_apply_of_ne_of_ne, he, Ne.symm hne]

private theorem kinkPerm_inl_apply_self : kinkPerm e h (.inl (e h)) = .inr 1 := by
  simp [kinkPerm, swap_apply_of_ne_of_ne]

private theorem kinkPerm_inr_one : kinkPerm e h (.inr 1) = .inl (e h) := by
  simp [kinkPerm, swap_apply_of_ne_of_ne]

private theorem kinkPerm_inr_two : kinkPerm e h (.inr 2) = .inr 3 := by
  simp [kinkPerm, swap_apply_of_ne_of_ne]

private theorem kinkPerm_inr_three : kinkPerm e h (.inr 3) = .inr 2 := by
  simp [kinkPerm, swap_apply_of_ne_of_ne]

private theorem kinkPerm_inl_of_ne {x : α} (hx : x ≠ h) (hx' : x ≠ e h) :
    kinkPerm e h (.inl x) = .inl (e x) := by
  have h₁ : e x ≠ e h := fun hxh => hx (e.injective hxh)
  simp [kinkPerm, swap_apply_of_ne_of_ne, hx', h₁]

/-- For any permutation `r` of the four slots, `Perm.sumCongr T r * kinkPerm e h` is
`Perm.sumCongr (T * e) (r * slotSmoothing true)` (that is, `slotSmoothing true` followed by `r` on
the slots), multiplied on the right by `swap (.inl h) (.inr 1)` and `swap (.inl (e h)) (.inr 0)`. -/
private theorem sumCongr_mul_kinkPerm (T : Perm α) (r : Perm (Fin 4)) :
    Perm.sumCongr T r * kinkPerm e h =
      Perm.sumCongr (T * e) (r * slotSmoothing true) * swap (.inl h) (.inr 1) *
        swap (.inl (e h)) (.inr 0) := by
  have key : swap (.inl (e h)) (.inr 0) * Perm.sumCongr e (slotSmoothing true) =
      Perm.sumCongr e (slotSmoothing true) * swap (.inl h) (.inr 1) := by
    rw [Equiv.swap_mul_eq_mul_swap]
    simp [swap_apply_of_ne_of_ne]
  have hk : kinkPerm e h = Perm.sumCongr e (slotSmoothing true) * swap (.inl h) (.inr 1) *
      swap (.inl (e h)) (.inr 0) := by rw [kinkPerm, key]
  rw [hk, ← mul_assoc, ← mul_assoc, ← Perm.sumCongr_mul]

/-- Closing the new crossing by a perfect matching `τ` of its four slots, after the arcs of the
kink, leaves the orbits of the old traversal `T * e`, plus two more exactly when `τ` is the
`true` smoothing `slotSmoothing true`, which pairs slots `0`-`1` and `2`-`3`. -/
private theorem orbitCount_sumCongr_mul_kinkPerm [Finite α] (T : Perm α) {τ : Perm (Fin 4)}
    (hτ : IsPerfectMatching τ) :
    orbitCount (Perm.sumCongr T τ * kinkPerm e h) =
      orbitCount (T * e) + if τ = slotSmoothing true then 2 else 0 := by
  have hq := isPerfectMatching_slotSmoothing true
  have h₁ := Perm.orbitCount_sumCongr_mul_swap_mul_swap_add_two (T * e) (τ * slotSmoothing true)
    h (e h) (b := 1) (d := 0) (by
      have := hτ.not_sameCycle_self_apply hq 1
      rwa [slotSmoothing_true_one] at this)
  have h₂ := hτ.orbitCount_mul_fin_four hq
  rw [sumCongr_mul_kinkPerm]
  split_ifs at h₂ ⊢ <;> omega

end Kink

/-- The arcs of a code with a kink added at `h`, as a perfect matching of the old half-edges and
the four new slots. -/
private def kinkMatching (e : PerfectMatching (Fin (4 * n))) (h : Fin (4 * n)) :
    PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  PerfectMatching.congr (swap (.inl (e.val h)) (.inr 0))
    (e.sumCongr (.mk _ (slotSmoothing_apply_apply true) (slotSmoothing_ne true)))

/-- **The first Reidemeister move**: add a kink, with over-pair indicator `b`, to the arc of `D`
ending at the half-edge `h`. The new crossing is `Fin.last n`. Its slot `0` is joined to `h`, its
slot `1` to the other end `D.edgePair.val h` of the old arc, and its slots `2` and `3` to each
other. -/
def reidemeisterOne (D : PDCode n) (h : Fin (4 * n)) (b : Bool) : PDCode (n + 1) where
  halfEdge := (halfEdgeSuccEquiv n).permCongr (Perm.sumCongr D.halfEdge 1)
  edgePair := PerfectMatching.congr (halfEdgeSuccEquiv n) (kinkMatching D.edgePair h)
  crossinglessComponentCount := D.crossinglessComponentCount
  overPair := Fin.snoc (α := fun _ => Bool) D.overPair b

variable (D : PDCode n) (h : Fin (4 * n)) (b : Bool)

/-- The old crossings keep their half-edges. -/
@[simp] theorem reidemeisterOne_crossing_castSucc (i : Fin n) (slot : Fin 4) :
    (D.reidemeisterOne h b).halfEdge
        (halfEdgeSuccEquiv n (.inl (crossingSlotEquiv n (i, slot)))) =
      halfEdgeSuccEquiv n (.inl (D.crossing i slot)) := by
  simp [reidemeisterOne, Equiv.permCongr_apply]

/-- The slots of the new crossing are the four new half-edges. -/
@[simp] theorem reidemeisterOne_crossing_last (slot : Fin 4) :
    (D.reidemeisterOne h b).halfEdge (halfEdgeSuccEquiv n (.inr slot)) =
      halfEdgeSuccEquiv n (.inr slot) := by
  simp [reidemeisterOne, Equiv.permCongr_apply]

/-- The old crossings of the code with a kink keep their half-edges, stated through the
crossing-slot accessor. -/
theorem crossing_reidemeisterOne_castSucc (i : Fin n) (slot : Fin 4) :
    (D.reidemeisterOne h b).crossing i.castSucc slot =
      halfEdgeSuccEquiv n (.inl (D.crossing i slot)) := by
  simp

/-- The slots of the kink are the four new half-edges, stated through the crossing-slot
accessor. -/
theorem crossing_reidemeisterOne_last (slot : Fin 4) :
    (D.reidemeisterOne h b).crossing (Fin.last n) slot = halfEdgeSuccEquiv n (.inr slot) := by
  simp

/-- The old crossings keep their over-strands. -/
@[simp] theorem reidemeisterOne_overPair_castSucc (i : Fin n) :
    (D.reidemeisterOne h b).overPair i.castSucc = D.overPair i := by
  simp [reidemeisterOne]

/-- The over-pair indicator of the new crossing is `b`. -/
@[simp] theorem reidemeisterOne_overPair_last :
    (D.reidemeisterOne h b).overPair (Fin.last n) = b := by
  simp [reidemeisterOne]

/-- Old over-strand slots are unchanged by inserting a kink. -/
@[simp] theorem overSlot_reidemeisterOne_castSucc (i : Fin n) :
    (D.reidemeisterOne h b).overSlot i.castSucc = D.overSlot i := by
  simp [overSlot_def]

/-- The move keeps the crossing-free circles. -/
@[simp] theorem reidemeisterOne_crossinglessComponentCount :
    (D.reidemeisterOne h b).crossinglessComponentCount = D.crossinglessComponentCount := by
  simp [reidemeisterOne]

/-- The half-edge labelling after kink insertion is the old labelling extended by four new
slots at the last crossing. -/
theorem reidemeisterOne_halfEdge :
    (D.reidemeisterOne h b).halfEdge =
      (halfEdgeSuccEquiv n).permCongr (Perm.sumCongr D.halfEdge 1) := (rfl)

private theorem reidemeisterOne_overPair :
    (D.reidemeisterOne h b).overPair = Fin.snoc (α := fun _ => Bool) D.overPair b := (rfl)

private theorem reidemeisterOne_edgePair_val :
    (D.reidemeisterOne h b).edgePair.val =
      (halfEdgeSuccEquiv n).permCongr (kinkPerm D.edgePair.val h) := by
  simp only [reidemeisterOne, kinkMatching, PerfectMatching.congr_val,
    PerfectMatching.sumCongr_val, PerfectMatching.val_mk, kinkPerm, permCongr_eq_mul, swap_inv]

/-- The half-edge `h` is joined to slot `0` of the new crossing. -/
@[simp] theorem reidemeisterOne_edgePair_inl_self :
    (D.reidemeisterOne h b).edgePair.val (halfEdgeSuccEquiv n (.inl h)) =
      halfEdgeSuccEquiv n (.inr 0) := by
  simp [reidemeisterOne_edgePair_val, Equiv.permCongr_apply,
    kinkPerm_inl_self (D.edgePair.apply_ne h)]

/-- Slot `0` of the new crossing is joined to the half-edge `h`. -/
@[simp] theorem reidemeisterOne_edgePair_inr_zero :
    (D.reidemeisterOne h b).edgePair.val (halfEdgeSuccEquiv n (.inr 0)) =
      halfEdgeSuccEquiv n (.inl h) := by
  simp [reidemeisterOne_edgePair_val, Equiv.permCongr_apply,
    kinkPerm_inr_zero (D.edgePair.apply_apply h) (D.edgePair.apply_ne h)]

/-- The other end of the old arc is joined to slot `1` of the new crossing. -/
@[simp] theorem reidemeisterOne_edgePair_inl_edgePair :
    (D.reidemeisterOne h b).edgePair.val (halfEdgeSuccEquiv n (.inl (D.edgePair.val h))) =
      halfEdgeSuccEquiv n (.inr 1) := by
  simp [reidemeisterOne_edgePair_val, Equiv.permCongr_apply, kinkPerm_inl_apply_self]

/-- Slot `1` of the new crossing is joined to the other end of the old arc. -/
@[simp] theorem reidemeisterOne_edgePair_inr_one :
    (D.reidemeisterOne h b).edgePair.val (halfEdgeSuccEquiv n (.inr 1)) =
      halfEdgeSuccEquiv n (.inl (D.edgePair.val h)) := by
  simp [reidemeisterOne_edgePair_val, Equiv.permCongr_apply, kinkPerm_inr_one]

/-- Slot `2` of the new crossing is joined to slot `3`: this arc is the loop of the kink. -/
@[simp] theorem reidemeisterOne_edgePair_inr_two :
    (D.reidemeisterOne h b).edgePair.val (halfEdgeSuccEquiv n (.inr 2)) =
      halfEdgeSuccEquiv n (.inr 3) := by
  simp [reidemeisterOne_edgePair_val, Equiv.permCongr_apply, kinkPerm_inr_two]

/-- Slot `3` of the new crossing is joined to slot `2`. -/
@[simp] theorem reidemeisterOne_edgePair_inr_three :
    (D.reidemeisterOne h b).edgePair.val (halfEdgeSuccEquiv n (.inr 3)) =
      halfEdgeSuccEquiv n (.inr 2) := by
  simp [reidemeisterOne_edgePair_val, Equiv.permCongr_apply, kinkPerm_inr_three]

/-- Every half-edge off the cut arc keeps its old partner. -/
@[simp] theorem reidemeisterOne_edgePair_inl_of_ne {x : Fin (4 * n)} (hx : x ≠ h)
    (hx' : x ≠ D.edgePair.val h) :
    (D.reidemeisterOne h b).edgePair.val (halfEdgeSuccEquiv n (.inl x)) =
      halfEdgeSuccEquiv n (.inl (D.edgePair.val x)) := by
  simp [reidemeisterOne_edgePair_val, Equiv.permCongr_apply, kinkPerm_inl_of_ne hx hx']

/-- Mirroring the new code adds the mirror kink to the mirror code. -/
@[simp] theorem mirror_reidemeisterOne :
    (D.reidemeisterOne h b).mirror = D.mirror.reidemeisterOne h !b := by
  apply PDCode.ext
  · simp [reidemeisterOne]
  · simp [reidemeisterOne]
  · simp [reidemeisterOne]
  · funext i
    induction i using Fin.lastCases <;> simp

/-- Smoothing the new code has two directed traversal orbits more than smoothing the old one,
namely the loop of the kink, exactly when the state cuts that loop off. -/
private theorem orbitCount_statePerm_reidemeisterOne (s : Fin (n + 1) → Bool) :
    orbitCount ((D.reidemeisterOne h b).statePerm s) =
      orbitCount (D.statePerm (Fin.init s)) + if s (Fin.last n) = b then 2 else 0 := by
  rw [statePerm_def, statePerm_def,
    smoothingTurn_eq_permCongr_sumCongr (reidemeisterOne_halfEdge D h b),
    init_smoothingChoice_of_overPair_eq (reidemeisterOne_overPair D h b),
    smoothingChoice_last_of_overPair_eq (reidemeisterOne_overPair D h b),
    reidemeisterOne_edgePair_val, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr,
    orbitCount_sumCongr_mul_kinkPerm _ (isPerfectMatching_slotSmoothing _)]
  simp only [slotSmoothing_inj, beq_iff_eq]

/-- **Circles after the first Reidemeister move.** A state of the new code leaves one circle more
than its restriction to the old crossings when its choice at the new crossing is `b`, the
smoothing that cuts off the loop of the kink, and the same number of circles otherwise. -/
@[simp] theorem stateLoopCount_reidemeisterOne (s : Fin (n + 1) → Bool) :
    (D.reidemeisterOne h b).stateLoopCount s =
      D.stateLoopCount (Fin.init s) + if s (Fin.last n) = b then 1 else 0 := by
  rw [stateLoopCount_def, stateLoopCount_def, orbitCount_statePerm_reidemeisterOne,
    reidemeisterOne_crossinglessComponentCount]
  split_ifs <;> omega

/-- **The first Reidemeister move keeps the number of components.** -/
@[simp] theorem crossingComponentCount_reidemeisterOne :
    (D.reidemeisterOne h b).crossingComponentCount = D.crossingComponentCount := by
  rw [crossingComponentCount_def, crossingComponentCount_def, componentPerm_def,
    componentPerm_def, crossingTurn_eq_permCongr_sumCongr (reidemeisterOne_halfEdge D h b),
    reidemeisterOne_edgePair_val, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr,
    orbitCount_sumCongr_mul_kinkPerm _ isPerfectMatching_oppositeCrossingSlot]
  simp only [oppositeCrossingSlot_ne_slotSmoothing, ite_false, add_zero]

/-- The component permutation on old half-edges takes three steps across the inserted kink
and one step elsewhere. -/
theorem componentPerm_iterate_reidemeisterOne (x : Fin (4 * n)) :
    ((D.reidemeisterOne h b).componentPerm ^[
        if x = h ∨ x = D.edgePair.val h then 3 else 1])
        (halfEdgeSuccEquiv n (.inl x)) =
      halfEdgeSuccEquiv n (.inl (D.componentPerm x)) := by
  have hturn := crossingTurn_eq_permCongr_sumCongr (D.reidemeisterOne_halfEdge h b)
  rcases eq_or_ne x h with rfl | hx
  · simp [Function.iterate_succ_apply', hturn, Equiv.permCongr_apply,
      oppositeCrossingSlot_apply]
  rcases eq_or_ne x (D.edgePair.val h) with rfl | hx'
  · simp [Function.iterate_succ_apply', hturn, Equiv.permCongr_apply,
      oppositeCrossingSlot_apply]
  · simp [hx, hx', PDCode.reidemeisterOne_edgePair_inl_of_ne, hturn, Equiv.permCongr_apply]

/-- **The Kauffman bracket under the first Reidemeister move.** Adding a kink with over-pair
indicator `b` multiplies the bracket by `-a ^ 3` if `b = true` and by `-a⁻¹ ^ 3` if `b = false`. -/
@[simp] theorem kauffmanBracket_reidemeisterOne {R : Type*} [CommRing R] (a : Rˣ) :
    (D.reidemeisterOne h b).kauffmanBracket a =
      -(((bif b then a else a⁻¹ : Rˣ) : R) ^ 3) * D.kauffmanBracket a := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact h.elim0
  -- Split each state of the new code into a state of the old code and a choice at the new
  -- crossing, and compare the two resulting terms with one term of the old bracket.
  rw [kauffmanBracket_def, kauffmanBracket_def, ← (Fin.snocEquiv fun _ => Bool).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ : ∃ k, D.stateLoopCount s = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (D.one_le_stateLoopCount hn s)).symm⟩
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, stateLoopCount_reidemeisterOne, Fin.init_snoc,
    Fin.snoc_last, stateWeight_snoc, hk]
  cases b <;> simp only [Bool.cond_true, Bool.cond_false, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte, add_zero, Nat.add_sub_cancel, pow_succ, jonesDelta_def, Units.val_mul]
  · linear_combination (-((stateWeight s a : R) * (-((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) ^ k *
      (a : R))) * a.inv_mul
  · linear_combination (-((stateWeight s a : R) * (-((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)) ^ k *
      ((a⁻¹ : Rˣ) : R))) * a.mul_inv

end PDCode

end TauCeti
