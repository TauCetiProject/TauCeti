/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.GroupTheory.Perm.ActsWithin.Basic
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Two

/-!
# Toggles of a bit controlled by the other bits

A bit string on a set `W` of positions is a map `W → ZMod 2`. For a position `u` and a function `f`
of the other bits, the *toggle of `u` controlled by `f`* adds `f` to the bit at `u` and fixes every
other bit. It is an involution, because `f` does not read the bit that is changed. When `f` is the
product of the bits in a set `C` of `k` positions, the *controls*, this is the `Cᵏ`-NOT of `u`: it
flips the bit `u` when every control is `1`. The cases `k = 0, 1, 2` are the NOT gate, the CNOT gate
and the Toffoli gate of reversible circuits.

## Main definitions

* `TauCeti.controlledToggle u f`: the toggle of the bit `u` controlled by the function `f` of the
  other bits.
* `TauCeti.controlledNot u C`: the toggle of `u` controlled by the product of the bits in `C`.
* `TauCeti.toffoliGates W`: the Toffoli gates, that is the `C²`-NOT gates.
* `TauCeti.cntGates W`: the NOT, CNOT and Toffoli gates, that is the `Cᵏ`-NOT gates with `k ≤ 2`.

## Main results

* `TauCeti.controlledToggle_add`, `TauCeti.controlledToggle_injective`: the toggles of a fixed bit
  multiply by adding their controlling functions, which they determine.
* `TauCeti.actsWithin_controlledToggle`, `TauCeti.actsWithin_controlledNot`: a controlled toggle
  acts within its target and the positions its control reads.
* `TauCeti.controlledNot_subtype_apply_self`, `TauCeti.actsWithin_controlledNot_subtype`,
  `TauCeti.controlledNot_subtype_mem_toffoliGates`: the action of a `Cᵏ`-NOT, the positions it acts
  within, and the case `k = 2`, for controls given as a finite set of positions in `W`.
* `TauCeti.controlledNot_univ`: the `Cᵏ`-NOT controlled by all other positions is a transposition.
* `TauCeti.sign_controlledNot`: a `Cᵏ`-NOT is odd exactly when every other position is a control.

## References

* A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor, T. Sleator,
  J. Smolin and H. Weinfurter, *Elementary gates for quantum computation*, Phys. Rev. A 52 (1995),
  3457, arXiv:quant-ph/9503016.
* V. V. Shende, A. K. Prasad, I. L. Markov and J. P. Hayes, *Synthesis of reversible logic
  circuits*, IEEE Trans. Comput.-Aided Des. Integr. Circuits Syst. 22 (2003), 710–722,
  arXiv:quant-ph/0207001.
-/

public section

open Equiv Function

namespace TauCeti

variable {W : Type*} [DecidableEq W]

/-- The toggle of the bit `u` controlled by `f`, a function of the other bits: it adds `f` to the
bit at `u` and fixes every other bit. -/
def controlledToggle (u : W) (f : ({v // v ≠ u} → ZMod 2) → ZMod 2) : Perm (W → ZMod 2) :=
  Involutive.toPerm (fun x ↦ update x u (x u + f fun v ↦ x v)) fun x ↦ by
    have h : (fun v : {v // v ≠ u} ↦ update x u (x u + f fun v ↦ x v) (v : W)) =
        fun v : {v // v ≠ u} ↦ x v :=
      funext fun v ↦ update_of_ne v.property _ _
    simp only [h, update_self, update_idem, add_assoc, CharTwo.add_self_eq_zero, add_zero,
      update_eq_self]

section ControlledToggle

variable (u : W) (f g : ({v // v ≠ u} → ZMod 2) → ZMod 2)

/-- A controlled toggle replaces the bit at its target. -/
theorem controlledToggle_apply (x : W → ZMod 2) :
    controlledToggle u f x = update x u (x u + f fun v ↦ x v) := (rfl)

/-- A controlled toggle adds its control to the target. -/
@[simp]
theorem controlledToggle_apply_self (x : W → ZMod 2) :
    controlledToggle u f x u = x u + f fun v ↦ x v := by
  rw [controlledToggle_apply, update_self]

variable {u} in
/-- A controlled toggle fixes every bit other than its target. -/
@[simp]
theorem controlledToggle_apply_of_ne {v : W} (hv : v ≠ u) (x : W → ZMod 2) :
    controlledToggle u f x v = x v := by
  rw [controlledToggle_apply, update_of_ne hv]

/-- Toggles of the same bit multiply by adding their controls. -/
theorem controlledToggle_add :
    controlledToggle u (f + g) = controlledToggle u f * controlledToggle u g := by
  ext x v
  obtain rfl | hv := eq_or_ne v u
  · have h : (fun w : {w // w ≠ v} ↦ controlledToggle v g x w) = fun w : {w // w ≠ v} ↦ x w :=
      funext fun w ↦ controlledToggle_apply_of_ne g w.property x
    simp only [Perm.mul_apply, controlledToggle_apply_self, Pi.add_apply, h]
    ring
  · simp [hv]

/-- The toggle whose control is zero is the identity. -/
@[simp]
theorem controlledToggle_zero : controlledToggle u 0 = 1 := by
  ext x v
  simp [controlledToggle_apply]

/-- A controlled toggle is an involution. -/
@[simp]
theorem controlledToggle_mul_self : controlledToggle u f * controlledToggle u f = 1 := by
  have h : f + f = 0 := funext fun y ↦ CharTwo.add_self_eq_zero (f y)
  rw [← controlledToggle_add, h, controlledToggle_zero]

/-- A controlled toggle is its own inverse. -/
@[simp]
theorem controlledToggle_inv : (controlledToggle u f)⁻¹ = controlledToggle u f :=
  inv_eq_of_mul_eq_one_left (controlledToggle_mul_self u f)

/-- A controlled toggle determines its control. -/
theorem controlledToggle_injective : Injective (controlledToggle u) := by
  intro f g h
  funext y
  -- Evaluate both toggles at the string that extends `y` by `0` at `u`.
  let x : W → ZMod 2 := fun w ↦ if hw : w ≠ u then y ⟨w, hw⟩ else 0
  have hy : (fun v : {v // v ≠ u} ↦ x v) = y := funext fun v ↦ dite_eq_left v.property
  have hx : controlledToggle u f x u = controlledToggle u g x u := by rw [h]
  rwa [controlledToggle_apply_self, controlledToggle_apply_self, hy, add_right_inj] at hx

variable {u f g} in
/-- Two toggles of the same bit are equal exactly when their controls are. -/
@[simp]
theorem controlledToggle_inj : controlledToggle u f = controlledToggle u g ↔ f = g :=
  (controlledToggle_injective u).eq_iff

variable {u f} in
/-- If the control depends only on the bits in `V`, the toggle acts within `V` and its target. -/
theorem actsWithin_controlledToggle {V : Set {v // v ≠ u}} (hf : DependsOn f V) :
    ActsWithin (insert u (Subtype.val '' V)) (controlledToggle u f) := by
  refine actsWithin_iff.2 ⟨fun x v hv ↦ ?_, fun x y hxy v hv ↦ ?_⟩
  · exact controlledToggle_apply_of_ne f (fun h ↦ hv (.inl h)) x
  · obtain rfl | hvu := eq_or_ne v u
    · rw [controlledToggle_apply_self, controlledToggle_apply_self, hxy v hv,
        hf fun w hw ↦ hxy w (.inr ⟨w, hw, rfl⟩)]
    · simp only [controlledToggle_apply_of_ne _ hvu, hxy v hv]

end ControlledToggle

/-- The `Cᵏ`-NOT of the bit `u` with the set `C` of `k` controls: the toggle of `u` controlled by
the product of the bits in `C`. -/
def controlledNot (u : W) (C : Finset {v // v ≠ u}) : Perm (W → ZMod 2) :=
  controlledToggle u fun y ↦ ∏ v ∈ C, y v

section ControlledNot

variable (u : W) (C : Finset {v // v ≠ u})

/-- A `Cᵏ`-NOT is the toggle controlled by the product of its controls. -/
theorem controlledNot_def : controlledNot u C = controlledToggle u fun y ↦ ∏ v ∈ C, y v := (rfl)

/-- A `Cᵏ`-NOT adds the product of its controls to the target. -/
theorem controlledNot_apply (x : W → ZMod 2) :
    controlledNot u C x = update x u (x u + ∏ v ∈ C, x v) := (rfl)

/-- A `Cᵏ`-NOT adds the product of its controls to the target. -/
@[simp]
theorem controlledNot_apply_self (x : W → ZMod 2) :
    controlledNot u C x u = x u + ∏ v ∈ C, x v :=
  controlledToggle_apply_self u _ x

variable {u} in
/-- A `Cᵏ`-NOT fixes every bit other than its target. -/
@[simp]
theorem controlledNot_apply_of_ne {v : W} (hv : v ≠ u) (x : W → ZMod 2) :
    controlledNot u C x v = x v :=
  controlledToggle_apply_of_ne _ hv x

variable {u C} in
/-- A `Cᵏ`-NOT flips its target when every control is `1`. -/
theorem controlledNot_apply_of_forall_eq_one {x : W → ZMod 2} (hx : ∀ v ∈ C, x v = 1) :
    controlledNot u C x = update x u (x u + 1) := by
  rw [controlledNot_apply, Finset.prod_eq_one hx]

variable {u C} in
/-- A `Cᵏ`-NOT fixes a string with a control equal to `0`. -/
theorem controlledNot_apply_of_eq_zero {x : W → ZMod 2} {v : {v // v ≠ u}} (hv : v ∈ C)
    (hx : x v = 0) : controlledNot u C x = x := by
  rw [controlledNot_apply, Finset.prod_eq_zero hv hx, add_zero, update_eq_self]

variable {u C} in
/-- A `Cᵏ`-NOT fixes exactly the strings with a control equal to `0`. -/
@[simp]
theorem controlledNot_apply_eq_self_iff {x : W → ZMod 2} :
    controlledNot u C x = x ↔ ∃ v ∈ C, x v = 0 := by
  rw [controlledNot_apply, update_eq_self_iff, add_eq_left, Finset.prod_eq_zero_iff]

/-- A `Cᵏ`-NOT is an involution. -/
@[simp]
theorem controlledNot_mul_self : controlledNot u C * controlledNot u C = 1 :=
  controlledToggle_mul_self u _

/-- A `Cᵏ`-NOT is its own inverse. -/
@[simp]
theorem controlledNot_inv : (controlledNot u C)⁻¹ = controlledNot u C :=
  controlledToggle_inv u _

/-- A `Cᵏ`-NOT acts within its target and its controls. -/
theorem actsWithin_controlledNot :
    ActsWithin (insert u (Subtype.val '' (C : Set {v // v ≠ u}))) (controlledNot u C) :=
  actsWithin_controlledToggle fun _ _ h ↦ Finset.prod_congr rfl h

variable {u} in
/-- A `Cᵏ`-NOT whose controls are given as a set `S` of positions without the target adds the
product of the bits in `S` to the target. -/
theorem controlledNot_subtype_apply_self {S : Finset W} (hu : u ∉ S) (x : W → ZMod 2) :
    controlledNot u (S.subtype (· ≠ u)) x u = x u + ∏ v ∈ S, x v := by
  rw [controlledNot_apply_self,
    Finset.prod_subtype_of_mem (fun v ↦ x v) fun v hv ↦ ne_of_mem_of_not_mem hv hu]

/-- A `Cᵏ`-NOT whose controls are given as a set `S` of positions acts within its target
and `S`. -/
theorem actsWithin_controlledNot_subtype (S : Finset W) :
    ActsWithin (insert u (S : Set W)) (controlledNot u (S.subtype (· ≠ u))) := by
  refine (actsWithin_controlledNot u _).mono (Set.insert_subset_insert ?_)
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.mem_subtype.1 hv

end ControlledNot

section Fintype

variable [Fintype W]

/-- The `Cᵏ`-NOT of `u` controlled by all other positions exchanges the string of ones with the
string whose only `0` is at `u`. -/
theorem controlledNot_univ (u : W) :
    controlledNot u Finset.univ = swap (1 : W → ZMod 2) (update 1 u 0) := by
  ext1 x
  by_cases hx : ∀ v ≠ u, x v = 1
  · -- `x` is one of the two strings that are `1` off `u`.
    rw [controlledNot_apply_of_forall_eq_one fun v _ ↦ hx v v.property]
    obtain h | h := (ZMod.eq_zero_or_eq_one (x u)).symm
    · obtain rfl : x = 1 := funext fun v ↦ (eq_or_ne v u).elim (fun hv ↦ hv ▸ h) (hx v)
      rw [swap_apply_left, Pi.one_apply, CharTwo.add_self_eq_zero]
    · obtain rfl : x = update (1 : W → ZMod 2) u 0 := funext fun v ↦ by
        obtain rfl | hv := eq_or_ne v u
        · simpa using h
        · simpa [hv] using hx v hv
      simp
  · push Not at hx
    obtain ⟨v, hv, hxv⟩ := hx
    rw [swap_apply_of_ne_of_ne (fun h ↦ hxv (by simp [h])) (fun h ↦ hxv (by simp [h, hv]))]
    exact controlledNot_apply_of_eq_zero (v := ⟨v, hv⟩) (Finset.mem_univ _)
      (not_not.1 (mt ZMod.ne_zero_iff_eq_one.1 hxv))

/-- A `Cᵏ`-NOT is an odd permutation exactly when every position other than its target is a
control. -/
theorem sign_controlledNot (u : W) (C : Finset {v // v ≠ u}) :
    Perm.sign (controlledNot u C) = if C = Finset.univ then -1 else 1 := by
  split_ifs with hC
  · rw [hC, controlledNot_univ, Perm.sign_swap]
    exact fun h ↦ by simpa using congrFun h u
  · obtain ⟨b, hb⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 hC)
    refine (actsWithin_controlledNot u C).sign_eq_one (by simp [ZMod.card]) ?_
    exact (Set.ne_univ_iff_exists_notMem _).2 ⟨b, by simp [b.property, hb]⟩

end Fintype

variable (W) in
/-- The Toffoli gates on the positions `W`: the `C²`-NOT gates, for every target and every pair of
controls. -/
def toffoliGates : Set (Perm (W → ZMod 2)) :=
  {g | ∃ (u : W) (C : Finset {v // v ≠ u}), C.card = 2 ∧ controlledNot u C = g}

/-- A Toffoli gate is a `Cᵏ`-NOT with two controls. -/
theorem mem_toffoliGates {g : Perm (W → ZMod 2)} :
    g ∈ toffoliGates W ↔ ∃ (u : W) (C : Finset {v // v ≠ u}), C.card = 2 ∧ controlledNot u C = g :=
  Iff.rfl

/-- A `Cᵏ`-NOT with two controls is a Toffoli gate. -/
theorem controlledNot_mem_toffoliGates {u : W} {C : Finset {v // v ≠ u}} (hC : C.card = 2) :
    controlledNot u C ∈ toffoliGates W :=
  ⟨u, C, hC, rfl⟩

/-- A `Cᵏ`-NOT whose controls are given as a set of two positions without the target is a Toffoli
gate. -/
theorem controlledNot_subtype_mem_toffoliGates {u : W} {S : Finset W} (hu : u ∉ S)
    (hS : S.card = 2) : controlledNot u (S.subtype (· ≠ u)) ∈ toffoliGates W := by
  refine controlledNot_mem_toffoliGates ?_
  rw [Finset.card_subtype,
    Finset.filter_true_of_mem fun v hv ↦ ne_of_mem_of_not_mem hv hu, hS]

variable (W) in
/-- The NOT, CNOT and Toffoli gates on the positions `W`, the *CNT gates* of Shende, Prasad, Markov
and Hayes: the `Cᵏ`-NOT gates with `k ≤ 2`, for every target and every set of controls. -/
def cntGates : Set (Perm (W → ZMod 2)) :=
  {g | ∃ (u : W) (C : Finset {v // v ≠ u}), C.card ≤ 2 ∧ controlledNot u C = g}

/-- A CNT gate is a `Cᵏ`-NOT with at most two controls. -/
theorem mem_cntGates {g : Perm (W → ZMod 2)} :
    g ∈ cntGates W ↔ ∃ (u : W) (C : Finset {v // v ≠ u}), C.card ≤ 2 ∧ controlledNot u C = g :=
  Iff.rfl

/-- A `Cᵏ`-NOT with at most two controls is a CNT gate. -/
theorem controlledNot_mem_cntGates {u : W} {C : Finset {v // v ≠ u}} (hC : C.card ≤ 2) :
    controlledNot u C ∈ cntGates W :=
  ⟨u, C, hC, rfl⟩

/-- Toffoli gates are CNT gates. -/
theorem toffoliGates_subset_cntGates : toffoliGates W ⊆ cntGates W := by
  rintro _ ⟨u, C, hC, rfl⟩
  exact controlledNot_mem_cntGates hC.le

end TauCeti
