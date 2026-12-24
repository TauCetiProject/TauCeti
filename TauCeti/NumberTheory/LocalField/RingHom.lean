/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Ring homomorphisms of nonarchimedean local fields are continuous

A ring homomorphism into a local field sends principal units to integral units. Indeed
a principal unit has roots of arbitrarily large orders prime to the residue characteristic.
In the target the normalized valuation of its image is therefore zero.

The image of the field cannot lie in the valuation ring, as reduction would then embed
an infinite field into a finite one. This supplies an element whose image has positive
additive valuation. Scaling by its powers proves continuity at zero in either characteristic.
In particular a ring isomorphism preserves the normalized valuation.

For the argument using roots of principal units for automorphisms, see Neukirch, Schmidt
and Wingberg, _Cohomology of Number Fields_, 2nd ed., footnote to (12.2.7).
-/

public section

open TauCeti Topology ValuativeRel IsNonarchimedeanLocalField

namespace RingHom

private theorem exists_one_lt_valuation_map {K L : Type*} [Field K] [Infinite K]
    [Field L] [ValuativeRel L] [_root_.Finite 𝓀[L]] (f : K →+* L) : ∃ x, 1 < valuation L (f x) := by
  by_contra! h
  let g : K →+* 𝒪[L] := f.codRestrict 𝒪[L] fun x ↦
    (Valuation.mem_integer_iff (valuation L) _).mpr (h x)
  have := _root_.Finite.of_injective _ ((IsLocalRing.residue 𝒪[L]).comp g).injective
  exact not_finite K

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

private theorem valuation_map_le_one_of_lt_one (f : K →+* L) {x : K}
    (hx : valuation K x < 1) : valuation L (f x) ≤ 1 := by
  have hx' : 1 + x ≠ 0 := by
    rw [← (valuation K).ne_zero_iff, Valuation.map_one_add_of_lt _ hx]
    exact one_ne_zero
  let a := Units.mk0 _ hx'
  have ha : a ∈ unitFiltration K 1 := by
    rw [unitFiltration_one, ValuationSubring.mem_principalUnitGroup_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring (valuation K)).lt_one_iff_lt_one]
    simpa [a] using hx
  have hval : valuation L (f (1 + x)) = 1 := by
    let p := ringChar 𝓀[K]
    have hp : p.Prime := CharP.prime_ringChar 𝓀[K]
    refine valuation_eq_one_of_forall_exists_pow_eq (a := Units.map (f : K →* L) a)
      fun N ↦ ⟨p * N + 1, ?_, ?_⟩
    · nlinarith [hp.one_lt]
    · have hn : IsUnit ((p * N + 1 : ℕ) : 𝒪[K]) := by
        rw [IsLocalRing.isUnit_natCast_iff_not_dvd, Nat.dvd_add_right (dvd_mul_right p N)]
        exact hp.not_dvd_one
      obtain ⟨b, hb⟩ :=
        (powMonoidHom_unitFiltration_succ_bijective_of_isUnit hn 0).2 ⟨a, ha⟩
      exact ⟨Units.map (f : K →* L) b.val, by rw [← map_pow, show b.val ^ (p * N + 1) = a from
        congrArg Subtype.val hb]⟩
  rw [show f x = f (1 + x) - 1 by simp]
  exact Valuation.map_sub_le _ hval.le (by simp)

/-- Every ring homomorphism of nonarchimedean local fields is continuous. Neither a common
base field nor a choice of uniformizer is required. -/
theorem continuous_of_isNonarchimedeanLocalField (f : K →+* L) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  refine ((IsValuativeTopology.hasBasis_nhds_zero K).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero L)).mpr fun γ _ ↦ ?_
  have : Infinite Kˣ := Infinite.of_surjective _ (normalizedValuation_surjective (K := K))
  have : Infinite K := Infinite.of_injective _ Units.val_injective
  obtain ⟨a, ha⟩ := f.exists_one_lt_valuation_map
  have ha' : a ≠ 0 := by
    rintro rfl
    simp at ha
  have h : valuation L (f a⁻¹) < 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_lt_one_of_one_lt₀ ha
  obtain ⟨n, hn⟩ := exists_pow_lt₀ h γ
  let b := a⁻¹ ^ n
  have hb : b ≠ 0 := pow_ne_zero _ (inv_ne_zero ha')
  refine ⟨Units.mk0 _ ((valuation K).ne_zero_iff.mpr hb), trivial, fun x hx ↦ ?_⟩
  have hx' : valuation K (x / b) < 1 := by
    rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr ((valuation K).ne_zero_iff.mpr hb))]
    exact hx
  have hb' : valuation L (f b) < γ := by rwa [show b = a⁻¹ ^ n from rfl, map_pow, map_pow]
  rw [Set.mem_ofPred_eq, ← div_mul_cancel₀ x hb, map_mul, map_mul]
  exact (mul_le_of_le_one_left zero_le (f.valuation_map_le_one_of_lt_one hx')).trans_lt hb'

/-- An abstract ring isomorphism preserves the normalized valuation. Its induced map on
units is surjective, hence its ramification index is one. -/
@[simp]
theorem _root_.RingEquiv.normalizedValuation_unitsMap (σ : K ≃+* L) (x : Kˣ) :
    normalizedValuation L (Units.map (σ : K →* L) x) = normalizedValuation K x := by
  let := σ.toRingHom.toAlgebra
  have : ValuativeExtension K L :=
    .of_continuous_algebraMap σ.toRingHom.continuous_of_isNonarchimedeanLocalField
  have : IsUnramified K L :=
    (isUnramified_iff_normalizedValuation_comp_unitsMap_surjective K L).mpr
      ((normalizedValuation_surjective (K := L)).comp (Units.mapEquiv σ.toMulEquiv).surjective)
  exact IsUnramified.normalizedValuation_algebraMap x

end RingHom
