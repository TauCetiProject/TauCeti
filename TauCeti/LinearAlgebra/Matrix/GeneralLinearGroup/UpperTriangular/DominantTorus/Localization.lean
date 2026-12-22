/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic

import Mathlib.Algebra.Group.Subgroup.Finite
import TauCeti.RingTheory.Valuation.Integers

/-!
# Localization properties of the dominant diagonal torus

For a valuation `v : Valuation R Γ₀` with multiplicatively Archimedean value group
`[MulArchimedean Γ₀ˣ]` and a strictly dominant tuple `s : m → Rˣ` (`StrictMono (fun i ↦ v (s i))`)
on a finite partially ordered index type `m`, this file proves the asymptotic membership and
localization properties of `TauCeti.dominantTorus m v`:

* `Valuation.eventually_pow_mul_mem_dominantTorus`: for every `t : m → Rˣ`, `s ^ k * t` eventually
  lies in `TauCeti.dominantTorus m v`.
* `Valuation.closure_dominantTorus_eq_top`: for any valuation `v`, the dominant tuples generate
  `m → Rˣ` as a group.
* `Valuation.dominantTorusAwayMap`: over a commutative ring `R`, the inclusion
  `dominantTorus m v →* (m → Rˣ)` is a localization map away from `s`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
  PBC): `New.eventually_pow_mul_mem_dominantTorus` in
  `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` and `New.exists_mul_powers_eq_of_strictMono` in
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean`, generalized to `[MulArchimedean Γ₀ˣ]`.
-/

public section

namespace Valuation

open Filter TauCeti

section DominantTorus

variable {m : Type*} [Finite m] [PartialOrder m] {R Γ₀ : Type*} [Ring R]
  [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ]

/-- If `s : m → Rˣ` has strictly increasing valuations on a finite partially ordered index type `m`
and `Γ₀ˣ` is multiplicatively Archimedean, then for every `t : m → Rˣ` the product `s ^ k * t`
eventually lies in `TauCeti.dominantTorus m v`. -/
theorem eventually_pow_mul_mem_dominantTorus (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) (t : m → Rˣ) :
    ∀ᶠ k : ℕ in atTop, s ^ k * t ∈ dominantTorus m v := by
  filter_upwards [v.eventually_map_mul_pow_le_one hs fun i j ↦
      (t i : R) * ((t j)⁻¹ : Rˣ).val] with k hk
  rw [mem_dominantTorus_iff]
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hmul : v ((s ^ k * t) i : R) * (v ((s ^ k * t) j : R))⁻¹ ≤ 1 := by
      rw [← map_units_inv, ← map_mul]
      simpa only [Pi.mul_apply, Pi.pow_apply, _root_.mul_inv_rev, ← inv_pow, Units.val_mul,
        Units.val_pow_eq_pow_val, mul_assoc] using hk hlt
    rw [← div_eq_mul_inv, div_le_one₀ (pos_iff_ne_zero.mpr (((s ^ k * t) j).isUnit.map v).ne_zero)]
      at hmul
    exact hmul

end DominantTorus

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

section Localization

variable {m : Type*} [Finite m] [PartialOrder m] {R Γ₀ : Type*} [CommRing R]
  [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ]

/-- Over a commutative ring `R`, the inclusion `dominantTorus m v →* (m → Rˣ)` is a localization
map away from any strictly dominant element `s : m → Rˣ` when `m` is finite and partially ordered
and `Γ₀ˣ` is multiplicatively Archimedean. In particular, every monoid homomorphism out of
`dominantTorus m v` sending `s` to a unit extends uniquely to `m → Rˣ`. -/
noncomputable def dominantTorusAwayMap (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) :
    Submonoid.LocalizationMap.AwayMap
      (⟨s, (mem_dominantTorus_iff m v).mpr hs.monotone⟩ : dominantTorus m v) (m → Rˣ) :=
  (dominantTorus m v).subtype.toLocalizationMap (fun _ ↦ Group.isUnit _)
    (fun t ↦ by
      obtain ⟨k, hk⟩ := (v.eventually_pow_mul_mem_dominantTorus hs t).exists
      refine ⟨(⟨s ^ k * t, hk⟩,
        ⟨⟨s, (mem_dominantTorus_iff m v).mpr hs.monotone⟩ ^ k, k, rfl⟩), ?_⟩
      dsimp only [Submonoid.coe_subtype]
      rw [SubmonoidClass.coe_pow, mul_comm])
    (fun _ _ h ↦ ⟨1, Subtype.ext (by simpa using h)⟩)

@[simp]
theorem dominantTorusAwayMap_apply (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) (x : dominantTorus m v) :
    v.dominantTorusAwayMap hs x = x.val := by unfold dominantTorusAwayMap; rfl

end Localization

end Valuation
