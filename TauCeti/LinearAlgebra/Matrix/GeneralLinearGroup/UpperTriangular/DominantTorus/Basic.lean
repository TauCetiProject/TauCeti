/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Algebra.Group.Subgroup.Finite
import TauCeti.RingTheory.Valuation.Basic

/-!
# The dominant diagonal torus submonoid for a valuation

Given a valuation `v : Valuation R Γ₀` and a preordered index type `m`, the dominant diagonal
torus `TauCeti.dominantTorus m v` is the submonoid of `m → Rˣ` consisting of diagonal tuples `t`
whose entry valuations are monotone (`i ≤ j → v (t i) ≤ v (t j)`). This submonoid `T⁺` is the
domain of the multiplicative `U_t` operator homomorphism on pro-`p` Iwahori invariants.

* `TauCeti.dominantTorus`: the submonoid `{t : m → Rˣ | Monotone fun i ↦ v (t i : R)}`.
* `TauCeti.mem_dominantTorus_iff`: membership characterization.
* `TauCeti.comp_swap_mem_dominantTorus_of_valuation_eq`: invariance under swapping equal-valuation
  entries.
* `Valuation.IsEquiv.map_mem_dominantTorus_iff`: invariance of `dominantTorus` under equivalent
  valuations.
* `Valuation.closure_dominantTorus_eq_top`: on a finite partially ordered index type, the dominant
  tuples generate `m → Rˣ` as a group.

## References

* W. Casselman, *Introduction to admissible representations of p-adic groups: `GL_n`*, notes.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` (`New.dominantTorus`).
-/

public section

namespace TauCeti

section

variable (m : Type*) [Preorder m] {R Γ₀ : Type*} [Ring R]
  [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

/-- The submonoid of diagonal tuples `t : m → Rˣ` whose valuations are monotone in the index:
`i ≤ j → v (t i : R) ≤ v (t j : R)`. -/
def dominantTorus : Submonoid (m → Rˣ) where
  carrier := {t | Monotone fun i ↦ v (t i : R)}
  one_mem' _ _ _ := le_rfl
  mul_mem' ht ht' _ _ hij := by
    simpa [map_mul] using mul_le_mul' (ht hij) (ht' hij)

@[simp]
theorem mem_dominantTorus_iff {t : m → Rˣ} :
    t ∈ dominantTorus m v ↔ Monotone fun i ↦ v (t i : R) :=
  Iff.rfl

end

/-- Swapping two equal-valuation entries preserves membership in `dominantTorus m v`. -/
theorem comp_swap_mem_dominantTorus_of_valuation_eq {m R Γ₀ : Type*} [Preorder m] [DecidableEq m]
    [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation R Γ₀} {t : m → Rˣ}
    (ht : t ∈ dominantTorus m v) {i j : m} (hv : v (t i : R) = v (t j : R)) :
    t ∘ Equiv.swap i j ∈ dominantTorus m v := by
  have hval (a : m) : v (t (Equiv.swap i j a) : R) = v (t a : R) := by
    rcases eq_or_ne a i with rfl | hai
    · simp [hv]
    · rcases eq_or_ne a j with rfl | haj
      · simp [hv]
      · simp [Equiv.swap_apply_of_ne_of_ne hai haj]
  rw [mem_dominantTorus_iff] at ht ⊢
  exact fun a b hab ↦ by simpa [Function.comp_apply, hval] using ht hab

end TauCeti

namespace Valuation.IsEquiv

variable {R S Γ₀ Γ₀' m : Type*} [Ring R] [Ring S]
  [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ₀'] [Preorder m]
  {v : Valuation R Γ₀} {w : Valuation S Γ₀'} {ι : R →+* S}

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`, `t : m → Rˣ` maps into
`TauCeti.dominantTorus m w` iff `t ∈ TauCeti.dominantTorus m v`. -/
theorem map_mem_dominantTorus_iff (hι : (w.comap ι).IsEquiv v) {t : m → Rˣ} :
    (fun i ↦ Units.map ι.toMonoidHom (t i)) ∈ TauCeti.dominantTorus m w ↔
      t ∈ TauCeti.dominantTorus m v := by
  simpa [TauCeti.mem_dominantTorus_iff] using
    hι.monotone_valuation_comp_map_iff (t := fun i ↦ (t i : R))

end Valuation.IsEquiv

namespace Valuation

open TauCeti

section Closure

variable {m : Type*} [Finite m] [PartialOrder m] {R Γ₀ : Type*} [Ring R]
  [LinearOrderedCommMonoidWithZero Γ₀]

open Classical in
/-- For any valuation `v` and any finite partially ordered index type `m`, the dominant tuples
generate the whole diagonal torus `m → Rˣ` as a group. -/
theorem closure_dominantTorus_eq_top (v : Valuation R Γ₀) :
    Subgroup.closure (dominantTorus m v : Set (m → Rˣ)) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun t ↦ Subgroup.pi_mem_of_mulSingle_mem t fun i ↦ ?_
  -- `Pi.mulSingle i (t i)` is `a * b⁻¹`, where `a` puts `t i` at the indices `j` with `P j` and
  -- `b` at those with `P j ∧ j ≠ i`; `P` is the side of `i` on which both are dominant.
  have hsingle (P Q : m → Prop) (hP : P i) (hQ : ∀ j, Q j ↔ P j ∧ j ≠ i)
      (ha : (fun j ↦ if P j then t i else 1) ∈ dominantTorus m v)
      (hb : (fun j ↦ if Q j then t i else 1) ∈ dominantTorus m v) :
      Pi.mulSingle i (t i) ∈ Subgroup.closure (dominantTorus m v : Set (m → Rˣ)) := by
    have heq : Pi.mulSingle i (t i) =
        (fun j ↦ if P j then t i else 1) * (fun j ↦ if Q j then t i else 1)⁻¹ := by
      funext j
      by_cases hj : j = i
      · subst hj
        have hQj : ¬Q j := fun h ↦ ((hQ j).1 h).2 rfl
        simp [hP, hQj]
      · by_cases hPj : P j <;> simp [hj, hPj, hQ]
    rw [heq]
    exact mul_mem (Subgroup.subset_closure ha) (inv_mem (Subgroup.subset_closure hb))
  rcases le_total (v (t i : R)) 1 with h | h
  · -- Below `i`: an indicator of a lower set, with value of valuation at most `1`, is dominant.
    have hlower (Q : m → Prop) (hQ : ∀ j j', j ≤ j' → Q j' → Q j) :
        (fun j ↦ if Q j then t i else 1) ∈ dominantTorus m v :=
      (mem_dominantTorus_iff m v).2 fun j j' hjj' ↦ by
        by_cases hj' : Q j'
        · simp [hj', hQ j j' hjj' hj']
        · by_cases hj : Q j <;> simp [hj, hj', h]
    exact hsingle (· ≤ i) (fun j ↦ j ≤ i ∧ j ≠ i) le_rfl (fun _ ↦ Iff.rfl)
      (hlower _ fun j j' hjj' hj' ↦ hjj'.trans hj') (hlower _ fun j j' hjj' ⟨hj'i, hne⟩ ↦
        ⟨hjj'.trans hj'i, fun hji ↦ hne (le_antisymm hj'i (hji ▸ hjj'))⟩)
  · -- Above `i`: an indicator of an upper set, with value of valuation at least `1`, is dominant.
    have hupper (Q : m → Prop) (hQ : ∀ j j', j ≤ j' → Q j → Q j') :
        (fun j ↦ if Q j then t i else 1) ∈ dominantTorus m v :=
      (mem_dominantTorus_iff m v).2 fun j j' hjj' ↦ by
        by_cases hj : Q j
        · simp [hj, hQ j j' hjj' hj]
        · by_cases hj' : Q j' <;> simp [hj, hj', h]
    exact hsingle (i ≤ ·) (fun j ↦ i ≤ j ∧ j ≠ i) le_rfl (fun _ ↦ Iff.rfl)
      (hupper _ fun j j' hjj' hj ↦ hj.trans hjj') (hupper _ fun j j' hjj' ⟨hij, hne⟩ ↦
        ⟨hij.trans hjj', fun hj'i ↦ hne (le_antisymm (hj'i ▸ hjj') hij)⟩)

end Closure

end Valuation
