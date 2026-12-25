/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.Valuation.ValuativeRel.Henselian
import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Ring homomorphisms of nonarchimedean local fields are continuous

The image of the source field cannot lie in the valuation ring of the target,
since reduction would then embed an infinite field in a finite one. The pulled-back
valuation is thus nontrivial. By the Henselian comparison theorem
`RingHom.isEquiv_comap_valuation_iff_isNontrivial`, it is equivalent to the source
valuation. This comparison uses `RingHom.valuation_map_le_one_of_valuation_lt_one`
for principal units.

Powers of an element with small image give the coinitiality needed for
`TauCeti.continuous_algebraMap_of_coinitial`. In particular a ring isomorphism
preserves the normalized valuation.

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

/-- Every ring homomorphism of nonarchimedean local fields is continuous. Neither a common
base field nor a choice of uniformizer is required. -/
theorem continuous_of_isNonarchimedeanLocalField (f : K →+* L) : Continuous f := by
  have : Infinite Kˣ := Infinite.of_surjective _ (normalizedValuation_surjective (K := K))
  have : Infinite K := Infinite.of_injective _ Units.val_injective
  obtain ⟨a, ha⟩ := f.exists_one_lt_valuation_map
  have hnt : ((valuation L).comap f).IsNontrivial :=
    ⟨a, (zero_lt_one.trans ha).ne', ha.ne'⟩
  have heq := f.isEquiv_comap_valuation_iff_isNontrivial.2 hnt
  let := f.toAlgebra
  have : ValuativeExtension K L :=
    ⟨fun {x y} ↦ (valuation L).vle_iff_le.trans
      ((heq x y).trans (valuation K).vle_iff_le.symm)⟩
  refine continuous_algebraMap_of_coinitial K L fun y hy ↦ ?_
  have h : valuation L (f a⁻¹) < 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_lt_one_of_one_lt₀ ha
  obtain ⟨n, hn⟩ := exists_pow_lt₀ h (Units.mk0 _ ((valuation L).ne_zero_iff.mpr hy))
  have ha' : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine ⟨a⁻¹ ^ n, pow_ne_zero _ (inv_ne_zero ha'), (valuation L).vle_iff_le.mpr ?_⟩
  change valuation L (f (a⁻¹ ^ n)) ≤ valuation L y
  rw [map_pow, map_pow]
  exact hn.le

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
