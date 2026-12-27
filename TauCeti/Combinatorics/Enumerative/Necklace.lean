/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Totient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Vector.Basic
import TauCeti.Data.List.Rotate.ZMod
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.GroupTheory.Perm.OrbitCount.Colouring
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount

/-!
# Counting necklaces by Burnside's lemma

A necklace of `n` beads with colours in `α` is a list of length `n` up to rotation, an element of
Mathlib's `Cycle α` of length `n`. The number of necklaces over an alphabet of `k` letters is
`(1 / n) ∑_{d ∣ n} φ(d) k ^ (n / d)`, stated here without the division
(`TauCeti.card_cycle_length_mul`). The necklaces need not be primitive; the primitive ones
correspond to the Lyndon words of `TauCeti.Combinatorics.Words.Necklace`.

## Main definitions

* `TauCeti.orbitRelQuotientEquivCycle α n`: for `n ≥ 1`, the orbits of the functions on `ZMod n`
  with values in `α` under translation are the cycles of length `n`.

## Main results

* `TauCeti.card_cycle_length_mul`: `n` times the number of cycles of length `n` over `α` is
  `∑_{d ∣ n} φ(d) (#α) ^ (n / d)`.

## Implementation notes

For `n ≥ 1` a list of length `n` is a function on `ZMod n`, and rotations of the list are
translations of the function. So the necklaces are the orbits of the translation action of `ZMod n`
on the functions `ZMod n → α`, which is Mathlib's action of `(ZMod n)ᵈᵃᵃ`.
The colouring form of Burnside's lemma counts these orbits. Translation by `r` has
`n / addOrderOf r` cycles since every point has minimal period `addOrderOf r`. Grouping the
translations by order gives the divisor sum.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  equations (64) and (65), p. 64.
* B. Braams, `lean-COMB`, file `COMB/GeneratingFunctions/Necklace.lean`,
  <https://github.com/bjbraams/lean-COMB>, which counts weighted necklaces by the same method.
-/

public section

open Function
open scoped Nat

namespace TauCeti

variable {α : Type*} {n : ℕ}

variable [NeZero n]

/-- The functions on `ZMod n` are the lists of length `n`, through their values in residue
order. -/
private def funEquivList (α : Type*) (n : ℕ) [NeZero n] :
    (ZMod n → α) ≃ {l : List α // l.length = n} :=
  (Equiv.arrowCongr (ZMod.finEquiv n).toEquiv.symm (.refl α)).trans (Equiv.vectorEquivFin α n).symm

private theorem coe_funEquivList (F : ZMod n → α) :
    (funEquivList α n F).val = List.ofFn fun i : Fin n ↦ F (i : ℕ) := by
  simp only [← ZMod.finEquiv_apply]
  exact List.Vector.toList_ofFn _

/-- The lists of values of two functions are rotations of each other exactly when the functions are
in one orbit of the translation action. -/
private theorem orbitRel_iff_isRotated (F F' : ZMod n → α) :
    AddAction.orbitRel (ZMod n)ᵈᵃᵃ (ZMod n → α) F F' ↔
      (funEquivList α n F).val ~r (funEquivList α n F').val := by
  rw [List.isRotated_comm, coe_funEquivList, coe_funEquivList, List.isRotated_ofFn_natCast_iff]
  exact DomAddAct.mk.symm.exists_congr_left.trans Iff.rfl

/-- The orbit quotient of functions on `ZMod n` under translation is the space of cycles of
length `n`. -/
def orbitRelQuotientEquivCycle (α : Type*) (n : ℕ) [NeZero n] :
    AddAction.orbitRel.Quotient (ZMod n)ᵈᵃᵃ (ZMod n → α) ≃ {c : Cycle α // c.length = n} :=
  (Quotient.congr (funEquivList α n) orbitRel_iff_isRotated).trans
    (Equiv.subtypeQuotientEquivQuotientSubtype (s₁ := List.IsRotated.setoid α)
      (s₂ := (List.IsRotated.setoid α).comap Subtype.val) (fun l : List α ↦ l.length = n)
      (fun c : Cycle α ↦ c.length = n) (fun _ ↦ Iff.rfl) fun _ _ ↦ Iff.rfl).symm

/-- The class of `F` corresponds to the cycle of its values in residue order. -/
@[simp] theorem coe_orbitRelQuotientEquivCycle_mk (F : ZMod n → α) :
    (orbitRelQuotientEquivCycle α n (Quotient.mk _ F)).val =
      (List.ofFn (fun i : Fin n ↦ F (i : ℕ)) : Cycle α) :=
  congrArg ((↑) : List α → Cycle α) (coe_funEquivList F)

/-- The cycle of a list `l` of length `n` corresponds to the class of the function on `ZMod n` whose
value at `x` is the entry of `l` at the least nonnegative representative of `x`. -/
theorem orbitRelQuotientEquivCycle_symm_coe (l : List α) (hl : l.length = n) :
    (orbitRelQuotientEquivCycle α n).symm ⟨(l : Cycle α), hl⟩ =
      Quotient.mk _ fun x : ZMod n ↦ l[x.val]'(hl ▸ x.val_lt) := by
  rw [Equiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [coe_orbitRelQuotientEquivCycle_mk]
  refine congrArg _ (List.ext_getElem (by simp [hl]) fun i hi _ ↦ ?_)
  simp [Nat.mod_eq_of_lt (hi.trans_eq hl)]

/-- The count of necklaces, summed over the rotations. -/
private theorem card_cycle_length_mul_eq_sum_addOrderOf :
    Nat.card {c : Cycle α // c.length = n} * n =
      ∑ r : ZMod n, Nat.card α ^ (n / addOrderOf r) := by
  rcases finite_or_infinite α with _ | _
  swap
  · -- Over an infinite alphabet there are infinitely many constant necklaces.
    have hinj : Injective fun a : α ↦ (⟨(List.replicate n a : Cycle α), List.length_replicate⟩ :
        {c : Cycle α // c.length = n}) := fun a b h ↦ by
      have hab := (Cycle.coe_eq_coe.1 (congrArg Subtype.val h)).mem_iff (a := a)
      simpa [NeZero.ne n] using hab
    have := Infinite.of_injective _ hinj
    rw [Nat.card_eq_zero_of_infinite, zero_mul, Nat.card_eq_zero_of_infinite]
    refine (Finset.sum_eq_zero fun r _ ↦ zero_pow ?_).symm
    have hr : addOrderOf r ∣ n := by simpa using addOrderOf_dvd_natCard r
    exact (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hr) (addOrderOf_pos r)).ne'
  rw [← Nat.card_congr (orbitRelQuotientEquivCycle α n), mul_comm]
  have h := MulAction.natCard_mul_natCard_orbitRelQuotient_colouring
    (Multiplicative (ZMod n)) (Multiplicative (ZMod n)) α
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  refine h.trans (Fintype.sum_equiv Multiplicative.toAdd _ _ fun g ↦ ?_)
  let r := g.toAdd
  change Nat.card α ^ orbitCount (Equiv.addLeft r) = _
  apply congrArg (Nat.card α ^ ·)
  have hp : ∀ x, minimalPeriod (Equiv.addLeft r) x = addOrderOf r := by
    intro x
    change minimalPeriod (r + ·) x = minimalPeriod (r + ·) 0
    simp [minimalPeriod_eq_minimalPeriod_iff, IsPeriodicPt, IsFixedPt, add_left_iterate]
  have hc := Equiv.Perm.mul_orbitCount_of_forall_minimalPeriod_eq hp
  rw [Nat.card_zmod] at hc
  simpa only [Nat.mul_div_cancel_left _ (addOrderOf_pos r)] using congrArg (· / addOrderOf r) hc

/-- **Counting necklaces** (Flajolet–Sedgewick, (64)–(65)): `n` times the number of cycles of length
`n` over `α` is `∑_{d ∣ n} φ(d) (#α) ^ (n / d)`. For `n = 0`, and for an infinite `α`, both sides
are `0`. -/
theorem card_cycle_length_mul (α : Type*) (n : ℕ) :
    n * Nat.card {c : Cycle α // c.length = n} =
      ∑ d ∈ n.divisors, φ d * Nat.card α ^ (n / d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  rw [mul_comm, card_cycle_length_mul_eq_sum_addOrderOf,
    IsAddCyclic.sum_comp_addOrderOf fun d ↦ Nat.card α ^ (n / d), ZMod.card]
  simp only [smul_eq_mul]

end TauCeti
