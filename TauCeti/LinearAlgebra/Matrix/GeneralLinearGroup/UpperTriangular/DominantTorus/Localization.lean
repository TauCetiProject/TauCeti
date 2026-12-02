/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Localization and contraction properties of the dominant diagonal torus

For a valuation `v : Valuation R Γ₀` with multiplicatively Archimedean value group
`[MulArchimedean Γ₀ˣ]` and a strictly dominant tuple `s : m → Rˣ` (`StrictMono (fun i ↦ v (s i))`)
on a finite ordered index type `m`, this file proves the asymptotic contraction and localization
properties of `TauCeti.dominantTorus m v`:

* `TauCeti.eventually_valuation_mul_pow_le_one`: strictly upper-triangular entries conjugated by
  `diag(s ^ k)` eventually have valuation `≤ 1`.
* `TauCeti.eventually_pow_mul_mem_dominantTorus`: for every `t : m → Rˣ`, `s ^ k * t` eventually
  lies in `TauCeti.dominantTorus m v`.
* `TauCeti.dominantTorusAwayMap`: over a commutative ring `R`, the inclusion
  `dominantTorus m v →* (m → Rˣ)` is a localization map away from `s`.
* `TauCeti.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne`: over a field `K` with a rank-one
  valuation subring `A`, conjugating an upper-triangular `u : GL m K` with diagonal entries
  congruent to `1` modulo the maximal ideal by `diagGL (s ^ k)` eventually lands in `I₁`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
  PBC): `New.eventually_v_mul_pow_le_one` and `New.eventually_pow_mul_mem_dominantTorus` in
  `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`, and `New.exists_mul_powers_eq_of_strictMono`
  and `New.IsExponent.eventually_apply_diagGL_pow_eq_zero` in
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean`, generalized to `[MulArchimedean Γ₀ˣ]`.
-/

public section

namespace TauCeti

open Filter Matrix

section Valuation

variable {m : Type*} [Finite m] {R Γ₀ : Type*} [Ring R]
  [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ]

/-- If `s : m → Rˣ` has strictly increasing valuations on a finite preordered index type `m` and
`Γ₀ˣ` is multiplicatively Archimedean, then for any `a : m → m → R` the `diag(s^k)`-conjugated
strictly upper-triangular entries `(s i)^k * a i j * (s j)⁻ᵏ` (`i < j`) eventually have valuation
at most `1`. -/
theorem eventually_valuation_mul_pow_le_one [Preorder m] (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) (a : m → m → R) :
    ∀ᶠ k : ℕ in atTop, ∀ ⦃i j : m⦄, i < j →
      v ((s i : R) ^ k * a i j * ((s j)⁻¹ : Rˣ).val ^ k) ≤ 1 := by
  simp only [eventually_all]
  intro i j hij
  have hsi : v (s i : R) ≠ 0 := ((s i).isUnit.map v).ne_zero
  have hsj : v (s j : R) ≠ 0 := ((s j).isUnit.map v).ne_zero
  have hgt : (1 : Γ₀ˣ) < Units.mk0 (v (s j : R)) hsj / Units.mk0 (v (s i : R)) hsi := by
    rw [one_lt_div']
    exact_mod_cast hs hij
  by_cases ha : v (a i j) = 0
  · refine Eventually.of_forall fun k ↦ ?_
    rw [map_mul, map_mul, ha, mul_zero, zero_mul]
    exact zero_le_one
  · obtain ⟨N, hN⟩ := MulArchimedean.arch (Units.mk0 (v (a i j)) ha) hgt
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hle_val : v (a i j) ≤ (v (s j : R) / v (s i : R)) ^ k := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0] using
        Units.val_le_val.mpr (hN.trans (pow_le_pow_right' hgt.le hk))
    rw [map_mul, map_mul, map_pow, map_pow, map_units_inv, mul_comm (v (s i : R) ^ k),
      mul_assoc, ← mul_pow, ← div_eq_mul_inv]
    calc v (a i j) * (v (s i : R) / v (s j : R)) ^ k
        ≤ (v (s j : R) / v (s i : R)) ^ k * (v (s i : R) / v (s j : R)) ^ k :=
          mul_le_mul_of_nonneg_right hle_val zero_le
      _ = 1 := by rw [← mul_pow, div_mul_div_cancel₀ hsi, div_self hsj, one_pow]

/-- If `s : m → Rˣ` has strictly increasing valuations on a finite partially ordered index type `m`
and `Γ₀ˣ` is multiplicatively Archimedean, then for every `t : m → Rˣ` the product `s ^ k * t`
eventually lies in `TauCeti.dominantTorus m v`. -/
theorem eventually_pow_mul_mem_dominantTorus [PartialOrder m] (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) (t : m → Rˣ) :
    ∀ᶠ k : ℕ in atTop, s ^ k * t ∈ dominantTorus m v := by
  filter_upwards [eventually_valuation_mul_pow_le_one v hs fun i j ↦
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

end Valuation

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
      obtain ⟨k, hk⟩ := (eventually_pow_mul_mem_dominantTorus v hs t).exists
      refine ⟨(⟨s ^ k * t, hk⟩,
        ⟨⟨s, (mem_dominantTorus_iff m v).mpr hs.monotone⟩ ^ k, k, rfl⟩), ?_⟩
      dsimp only [Submonoid.coe_subtype]
      rw [SubmonoidClass.coe_pow, mul_comm])
    (fun _ _ h ↦ ⟨1, Subtype.ext (by simpa using h)⟩)

@[simp]
theorem dominantTorusAwayMap_apply (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) (x : dominantTorus m v) :
    dominantTorusAwayMap v hs x = x.val := by unfold dominantTorusAwayMap; rfl

end Localization

section Iwahori

variable {K : Type*} [Field K] (A : ValuationSubring K) [MulArchimedean A.ValueGroupˣ]
  {m : Type*} [Fintype m] [LinearOrder m]

/-- Conjugating an upper-triangular `u : GL m K` whose diagonal entries are congruent to `1` modulo
the maximal ideal of a rank-one valuation subring `A` by powers `diagGL (s ^ k)` of a strictly
dominant diagonal matrix eventually lands in the pro-`p` Iwahori subgroup `I₁`. -/
theorem eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne {s : m → Kˣ}
    (hs : StrictMono fun i ↦ A.valuation (s i : K)) {u : GL m K}
    (hu_tri : (u : Matrix m m K).IsUpperTriangular)
    (hu_diag : ∀ i, A.valuation (u i i - 1) < 1) :
    ∀ᶠ k : ℕ in atTop,
      diagGL (s ^ k) * u * (diagGL (s ^ k))⁻¹ ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  filter_upwards [eventually_valuation_mul_pow_le_one A.valuation hs fun i j ↦ u i j] with k hk
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · rw [diagGL_mul_mul_inv_apply]
      simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, inv_pow, Units.val_inv_eq_inv_val] using
        hk hij
    · rw [diagGL_mul_mul_inv_apply_self]
      simpa only [add_sub_cancel] using (A.valuation.map_one_add_of_lt (hu_diag i)).le
    · rw [diagGL_mul_mul_inv_apply, hu_tri hji, mul_zero, zero_mul, map_zero]
      exact zero_le_one
  · rw [diagGL_mul_mul_inv_apply, hu_tri hji, mul_zero, zero_mul, map_zero]
    exact zero_lt_one
  · rw [diagGL_mul_mul_inv_apply_self]
    exact hu_diag i

end Iwahori

end TauCeti
