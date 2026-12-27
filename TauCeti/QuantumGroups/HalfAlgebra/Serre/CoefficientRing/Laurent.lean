/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Algebra.Algebra.Hom

/-!
# The Serre coefficient ring over the Laurent polynomials

Write `A = ℤ[v, v⁻¹]` and `R = ℤ[v, v⁻¹, (vⁿ − 1)⁻¹ : n > 0]`. The construction of
`SerreCoefficientRing` localizes the polynomial ring in one step. To compare integral
forms defined over `A` with forms over `R`, we exhibit `R` as a localization of `A`.
For a field over `A`, a generic image of `v` gives a compatible action of `R`.
-/

public section

noncomputable section

open LaurentPolynomial Polynomial

namespace TauCeti.SerreCoefficientRing

local notation "𝓐" => ℤ[T;T⁻¹]
local notation "𝓡" => SerreCoefficientRing

/-- The Laurent polynomial action on the Serre coefficient ring, sending `T 1` to `v`. -/
instance : Algebra 𝓐 𝓡 :=
  IsLocalization.localizationAlgebraOfSubmonoidLe 𝓐 𝓡 _ _
    (Submonoid.powers_le.mpr X_mem_serreCoefficientDenominators)

instance : IsScalarTower ℤ[X] 𝓐 𝓡 :=
  IsLocalization.localization_isScalarTower_of_submonoid_le 𝓐 𝓡 _ _
    (Submonoid.powers_le.mpr X_mem_serreCoefficientDenominators)

/-- After inverting the variable, localizing at the images of the Serre denominators gives
the same coefficient ring. -/
instance : IsLocalization (Algebra.algebraMapSubmonoid 𝓐 serreCoefficientDenominators) 𝓡 :=
  IsLocalization.isLocalization_of_submonoid_le 𝓐 𝓡 _ _
    (Submonoid.powers_le.mpr X_mem_serreCoefficientDenominators)

@[simp]
theorem algebraMap_T (n : ℤ) : algebraMap 𝓐 𝓡 (T n) = ((parameter ^ n : 𝓡ˣ) : 𝓡) := by
  rw [← RingHom.coe_toIntAlgHom' (algebraMap 𝓐 𝓡)]
  apply AlgHom.apply_laurentPolynomial_T_of_apply_T_one
  rw [RingHom.coe_toIntAlgHom', coe_parameter, IsScalarTower.algebraMap_apply ℤ[X] 𝓐 𝓡,
    algebraMap_eq_toLaurent, toLaurent_X]

theorem algebraMap_T_one : algebraMap 𝓐 𝓡 (T 1) = (parameter : 𝓡) := by
  rw [algebraMap_T, zpow_one]

variable (K : Type*) [Field K] [Algebra 𝓐 K]

/-- In a compatible field the polynomial and Laurent constructions give the same parameter. -/
@[simp]
theorem algebraMap_parameter_eq_laurentParameter [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K] :
    algebraMap 𝓡 K (parameter : 𝓡) = laurentParameter K := by
  rw [laurentParameter_def, IsScalarTower.algebraMap_apply 𝓐 𝓡 K, algebraMap_T_one]

/-- An action of the Serre coefficient ring extending the Laurent action forces the
Laurent parameter to be generic. -/
theorem isGenericQuantumParameter_laurentParameter_of_tower
    [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K] :
    IsGenericQuantumParameter (laurentParameter K) := by
  simpa using isGenericQuantumParameter_apply_parameter (algebraMap 𝓡 K)

/-- The action of the Serre coefficient ring on a field with generic Laurent parameter. -/
abbrev laurentAlgebra (hq : IsGenericQuantumParameter (laurentParameter K)) : Algebra 𝓡 K :=
  (specialize hq).toRingHom.toAlgebra

/-- Specialization at the Laurent parameter extends the given Laurent polynomial action. -/
theorem isScalarTower_laurentAlgebra (hq : IsGenericQuantumParameter (laurentParameter K)) :
    let := laurentAlgebra K hq
    IsScalarTower 𝓐 𝓡 K := by
  let := laurentAlgebra K hq
  apply IsScalarTower.of_algebraMap_eq'
  apply LaurentPolynomial.ringHom_ext' (RingHom.ext_int _ _)
  rw [RingHom.comp_apply, algebraMap_T_one, ← laurentParameter_def]
  exact (specialize_parameter hq).symm

/-- The canonical embedding of the Serre coefficient ring into the field of fractions
of the Laurent polynomials. -/
instance : Algebra 𝓡 (FractionRing 𝓐) :=
  laurentAlgebra _ (isGenericQuantumParameter_laurentParameter _)

instance : IsScalarTower 𝓐 𝓡 (FractionRing 𝓐) :=
  isScalarTower_laurentAlgebra _ (isGenericQuantumParameter_laurentParameter _)

/-- The fraction field of the Laurent ring is also the fraction field of its localization. -/
instance : IsFractionRing 𝓡 (FractionRing 𝓐) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Algebra.algebraMapSubmonoid 𝓐 serreCoefficientDenominators) 𝓡 _

end TauCeti.SerreCoefficientRing
