/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Totient
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.DomAct.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.GroupTheory.Coset.Periodic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount

/-!
# Counting necklaces by Burnside's lemma

A necklace of `n` beads with colours in `α` is a list of length `n` up to rotation, an element of
Mathlib's `Cycle α` of length `n`. The number of necklaces over an alphabet of `k` letters is
`(1 / n) ∑_{d ∣ n} φ(d) k ^ (n / d)`, stated here without the division
(`TauCeti.card_cycle_length_mul`). The necklaces need not be primitive; the primitive ones
correspond to the Lyndon words of `TauCeti.Combinatorics.Words.Necklace`.

## Main results

* `TauCeti.card_cycle_length_mul`: `n` times the number of cycles of length `n` over `α` is
  `∑_{d ∣ n} φ(d) (#α) ^ (n / d)`.

## Implementation notes

For `n ≥ 1` a list of length `n` is a function on `ZMod n`, and rotations of the list are
translations of the function. So the necklaces are the orbits of the translation action of `ZMod n`
on the functions `ZMod n → α`, which is Mathlib's action of `(ZMod n)ᵈᵃᵃ`. The functions fixed by
the translation by `r` are those with period `r`, and there are `(#α) ^ (n / ord r)` of them
(`Function.card_periodic`). Burnside's lemma gives the count after grouping the `r` by their order.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section I.2.2, equations (64) and (65), p. 64.
* B. Braams, `lean-COMB`, file `COMB/GeneratingFunctions/Necklace.lean`,
  <https://github.com/bjbraams/lean-COMB>, which counts weighted necklaces by the same method.
-/

public section

open Function
open scoped Nat

namespace TauCeti

variable {α : Type*} {n : ℕ}

/-- The list of the values of a function on `ZMod n`. -/
private def listOfFun (F : ZMod n → α) : List α :=
  List.ofFn fun i : Fin n ↦ F (i : ℕ)

private theorem length_listOfFun (F : ZMod n → α) : (listOfFun F).length = n := by
  simp [listOfFun]

private theorem getElem_listOfFun (F : ZMod n → α) (i : ℕ) (hi : i < (listOfFun F).length) :
    (listOfFun F)[i] = F i := by
  simp [listOfFun]

/-- Rotating the list of values is translating the function. -/
private theorem listOfFun_rotate (F : ZMod n → α) (k : ℕ) :
    (listOfFun F).rotate k = listOfFun (DomAddAct.mk (k : ZMod n) +ᵥ F) := by
  refine List.ext_getElem (by simp [length_listOfFun]) fun i _ _ ↦ ?_
  rw [List.getElem_rotate, getElem_listOfFun, getElem_listOfFun, length_listOfFun,
    ZMod.natCast_mod, DomAddAct.vadd_apply, Equiv.symm_apply_apply, vadd_eq_add, Nat.cast_add,
    add_comm]

variable [NeZero n]

private theorem listOfFun_injective : Injective (listOfFun : (ZMod n → α) → List α) := by
  intro F F' h
  ext x
  have hx (G : ZMod n → α) : x.val < (listOfFun G).length := by
    rw [length_listOfFun]
    exact x.val_lt
  simpa [getElem_listOfFun] using List.getElem_of_eq h (hx F)

/-- The lists of values of two functions are rotations of each other exactly when the functions are
translates of each other. -/
private theorem isRotated_listOfFun_iff {F F' : ZMod n → α} :
    listOfFun F ~r listOfFun F' ↔ AddAction.orbitRel (ZMod n)ᵈᵃᵃ (ZMod n → α) F' F := by
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨DomAddAct.mk (k : ZMod n), listOfFun_injective (by rw [← listOfFun_rotate, hk])⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(DomAddAct.mk.symm c).val, ?_⟩
    rw [listOfFun_rotate, ZMod.natCast_zmod_val, Equiv.apply_symm_apply]

/-- The cycles of length `n` are the orbits of the translations on functions on `ZMod n`. -/
private theorem card_cycle_length_eq_card_orbits :
    Nat.card {c : Cycle α // c.length = n} =
      Nat.card (AddAction.orbitRel.Quotient (ZMod n)ᵈᵃᵃ (ZMod n → α)) := by
  refine (Nat.card_eq_of_bijective (fun q ↦ q.lift
    (fun F ↦ (⟨listOfFun F, by rw [Cycle.length_coe, length_listOfFun]⟩ :
      {c : Cycle α // c.length = n}))
    fun F F' h ↦ Subtype.ext (Cycle.coe_eq_coe.2 (isRotated_listOfFun_iff.2 h).symm))
    ⟨fun q q' ↦ ?_, fun c ↦ ?_⟩).symm
  · refine Quotient.inductionOn₂ q q' fun F F' h ↦ (Quotient.sound ?_).symm
    exact isRotated_listOfFun_iff.1 (Cycle.coe_eq_coe.1 (congrArg Subtype.val h))
  · obtain ⟨c, hc⟩ := c
    obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Cycle α) = c := Quotient.exists_rep c
    rw [Cycle.length_coe] at hc
    have hl : listOfFun (fun x : ZMod n ↦ l[x.val]'(hc ▸ x.val_lt)) = l := by
      refine List.ext_getElem (by rw [length_listOfFun, hc]) fun i _ hi ↦ ?_
      simp only [getElem_listOfFun, ZMod.val_cast_of_lt (hi.trans_eq hc)]
    exact ⟨Quotient.mk _ _, Subtype.ext (congrArg ((↑) : List α → Cycle α) hl)⟩

/-- The functions on `ZMod n` fixed by the translation by `r` are those with period `r`. -/
private theorem card_fixedBy_translation (r : ZMod n) :
    Nat.card (AddAction.fixedBy (ZMod n → α) (DomAddAct.mk r)) =
      Nat.card α ^ (n / addOrderOf r) := by
  have h := card_periodic r α
  rw [Nat.card_zmod] at h
  rw [← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ ?_)
  simp only [AddAction.mem_fixedBy, funext_iff, DomAddAct.vadd_apply, Equiv.symm_apply_apply,
    vadd_eq_add, add_comm r, Periodic]

/-- The count of necklaces over a finite alphabet, summed over the rotations. -/
private theorem card_cycle_length_mul_eq_sum_addOrderOf [Finite α] :
    Nat.card {c : Cycle α // c.length = n} * n =
      ∑ r : ZMod n, Nat.card α ^ (n / addOrderOf r) := by
  classical
  have := Fintype.ofFinite α
  let := Fintype.ofEquiv (ZMod n) DomAddAct.mk
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod n)ᵈᵃᵃ (ZMod n → α)
  simp only [Fintype.card_eq_nat_card, ← Nat.card_congr (DomAddAct.mk (M := ZMod n)),
    Nat.card_zmod] at h
  rw [card_cycle_length_eq_card_orbits]
  refine h.symm.trans (Fintype.sum_equiv DomAddAct.mk.symm _ _ fun c ↦ ?_)
  rw [← card_fixedBy_translation, Equiv.apply_symm_apply]

/-- **Counting necklaces** (Flajolet–Sedgewick, (64)–(65)): `n` times the number of cycles of length
`n` over `α` is `∑_{d ∣ n} φ(d) (#α) ^ (n / d)`. For `n = 0`, and for an infinite `α`, both sides
are `0`. -/
theorem card_cycle_length_mul (α : Type*) (n : ℕ) :
    n * Nat.card {c : Cycle α // c.length = n} =
      ∑ d ∈ n.divisors, φ d * Nat.card α ^ (n / d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  rcases finite_or_infinite α with _ | _
  · rw [mul_comm, card_cycle_length_mul_eq_sum_addOrderOf,
      IsAddCyclic.sum_comp_addOrderOf fun d ↦ Nat.card α ^ (n / d), ZMod.card]
    simp only [smul_eq_mul]
  -- Over an infinite alphabet there are infinitely many constant necklaces.
  have hinj : Injective fun a : α ↦
      (⟨(List.replicate n a : Cycle α), List.length_replicate⟩ : {c : Cycle α // c.length = n}) :=
    fun a b h ↦ by
      have hab := (Cycle.coe_eq_coe.1 (congrArg Subtype.val h)).mem_iff (a := a)
      simpa [hn] using hab
  have := Infinite.of_injective _ hinj
  rw [Nat.card_eq_zero_of_infinite, mul_zero, Nat.card_eq_zero_of_infinite]
  refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
  rw [zero_pow (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne', mul_zero]

end TauCeti
