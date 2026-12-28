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
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.ValuativeRel.Henselian
import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Ring homomorphisms of nonarchimedean local fields

Every ring homomorphism of nonarchimedean local fields is continuous
(`RingHom.continuous_of_isNonarchimedeanLocalField`). This gives compatibility of
valuations via `ValuativeExtension.of_continuous_algebraMap`. A ring isomorphism
preserves normalized valuations (`RingEquiv.normalizedValuation_unitsMap`).

Finiteness of the residue field and infinitude of the source imply that the pulled-back
valuation is nontrivial. Henselian comparison identifies it up to equivalence with the
source valuation. The comparison uses `RingHom.valuation_map_le_one_of_valuation_lt_one`
to bound images of elements of valuation strictly less than one. Powers of such an
element with small image supply coinitiality. For exact preservation of normalized
valuations we also use surjectivity on units.

For the argument using roots of principal units for automorphisms, see Neukirch, Schmidt
and Wingberg, _Cohomology of Number Fields_, 2nd ed., footnote to (12.2.7).
-/

public section

open TauCeti Topology ValuativeRel IsNonarchimedeanLocalField

namespace RingHom

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Every ring homomorphism of nonarchimedean local fields is continuous. Neither a common
base field nor a choice of uniformizer is required. -/
theorem continuous_of_isNonarchimedeanLocalField (f : K →+* L) : Continuous f := by
  have : Infinite Kˣ := Infinite.of_surjective _ (normalizedValuation_surjective (K := K))
  have : Infinite K := Infinite.of_injective _ Units.val_injective
  have hnt := (valuation L).isNontrivial_comap_of_finite_residueField f
  obtain ⟨a, ha⟩ := hnt.exists_one_lt
  rw [Valuation.comap_apply] at ha
  have heq := f.isEquiv_comap_valuation_iff_isNontrivial.2 hnt
  let := f.toAlgebra
  have : ValuativeExtension K L :=
    ⟨fun {x y} ↦ by
      rw [RingHom.algebraMap_toAlgebra, (valuation L).vle_iff_le, (valuation K).vle_iff_le]
      exact heq x y⟩
  refine continuous_algebraMap_of_coinitial K L fun y hy ↦ ?_
  have h : valuation L (f a⁻¹) < 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_lt_one_of_one_lt₀ ha
  obtain ⟨n, hn⟩ := exists_pow_lt₀ h (Units.mk0 _ ((valuation L).ne_zero_iff.mpr hy))
  have ha' : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine ⟨a⁻¹ ^ n, pow_ne_zero _ (inv_ne_zero ha'), (valuation L).vle_iff_le.mpr ?_⟩
  rw [RingHom.algebraMap_toAlgebra, map_pow, map_pow]
  exact hn.le

/-- An isomorphism of nonarchimedean local fields preserves the normalized
valuation of each unit. No continuity hypothesis is required. -/
@[simp]
theorem _root_.RingEquiv.normalizedValuation_unitsMap (σ : K ≃+* L) (x : Kˣ) :
    normalizedValuation L (Units.map (σ : K →* L) x) = normalizedValuation K x := by
  let := σ.toRingHom.toAlgebra
  have : ValuativeExtension K L :=
    .of_continuous_algebraMap σ.toRingHom.continuous_of_isNonarchimedeanLocalField
  have hmap : Units.map (algebraMap K L : K →* L) = Units.map (σ : K →* L) := by
    ext
    simp [RingHom.algebraMap_toAlgebra]
  have : IsUnramified K L := by
    apply (isUnramified_iff_normalizedValuation_comp_unitsMap_surjective K L).mpr
    rw [hmap]
    exact (normalizedValuation_surjective (K := L)).comp (Units.mapEquiv σ.toMulEquiv).surjective
  rw [← hmap]
  exact IsUnramified.normalizedValuation_algebraMap x

end RingHom
