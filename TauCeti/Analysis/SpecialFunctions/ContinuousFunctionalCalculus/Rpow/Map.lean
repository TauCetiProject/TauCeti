/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Real powers under injective `⋆`-homomorphisms of `C⋆`-algebras

An injective unital `⋆`-homomorphism `φ : A → B` of unital `C⋆`-algebras commutes with the
continuous functional calculus, so it commutes with real powers: `φ (a ^ y) = φ a ^ y` for every
`a` (`StarAlgHomClass.map_rpow`). No hypothesis on `a` is needed: when `a` is not positive, or the
power is not continuous on its spectrum, both sides are the junk value `0`, since `φ` preserves and
reflects the order (`NonUnitalStarAlgHom.map_le_map_iff`) and preserves the spectrum of
self-adjoint elements (`IsSelfAdjoint.map_spectrum_real`). Likewise `φ a` is strictly positive
exactly when `a` is (`StarAlgHomClass.isStrictlyPositive_map_iff`).

The typical example is conjugation `T ↦ U T U⁻¹` by a unitary `U : H ≃ₗᵢ[ℂ] K` between Hilbert
spaces (`LinearIsometryEquiv.conjStarAlgEquiv`), which reads an operator on `H` in an orthonormal
frame of `K`.
-/

public section

open scoped NNReal CStarAlgebra

namespace StarAlgHomClass

variable {F A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [FunLike F A B]
  [AlgHomClass F ℂ A B] [StarHomClass F A B] (φ : F) (hφ : Function.Injective φ)
include hφ

/-- An injective unital `⋆`-homomorphism of unital `C⋆`-algebras reflects nonnegativity. -/
private theorem nonneg_of_map_nonneg {a : A} (h : 0 ≤ φ a) : 0 ≤ a :=
  (NonUnitalStarAlgHom.map_le_map_iff φ hφ).mp (by rwa [map_zero])

/-- An injective unital `⋆`-homomorphism of unital `C⋆`-algebras commutes with real powers. -/
theorem map_rpow (a : A) (y : ℝ) : φ (a ^ y) = φ a ^ y := by
  rw [CFC.rpow_def, CFC.rpow_def]
  by_cases ha : 0 ≤ a
  · have hspec : spectrum ℝ≥0 (φ a) = spectrum ℝ≥0 a := by
      rw [← spectrum.preimage_algebraMap ℝ, ← spectrum.preimage_algebraMap ℝ (a := a),
        ha.isSelfAdjoint.map_spectrum_real φ hφ]
    by_cases hf : ContinuousOn (fun x : ℝ≥0 ↦ x ^ y) (spectrum ℝ≥0 a)
    · exact StarAlgHomClass.map_cfc (S := ℂ) φ _ a hf (map_continuous φ) ha (map_nonneg φ ha)
    · rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn _ (hspec ▸ hf),
        map_zero]
  · have hφa : ¬ 0 ≤ φ a := fun h ↦ ha (nonneg_of_map_nonneg φ hφ h)
    rw [cfc_apply_of_not_predicate a ha, cfc_apply_of_not_predicate _ hφa, map_zero]

/-- An injective unital `⋆`-homomorphism of unital `C⋆`-algebras preserves and reflects strict
positivity. -/
theorem isStrictlyPositive_map_iff {a : A} : IsStrictlyPositive (φ a) ↔ IsStrictlyPositive a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ha := nonneg_of_map_nonneg φ hφ h.nonneg
    refine IsStrictlyPositive.iff_of_unital.mpr ⟨ha, ?_⟩
    rw [← spectrum.zero_notMem_iff ℝ, ← ha.isSelfAdjoint.map_spectrum_real φ hφ,
      spectrum.zero_notMem_iff]
    exact h.isUnit
  · exact IsStrictlyPositive.iff_of_unital.mpr ⟨map_nonneg φ h.nonneg, h.isUnit.map φ⟩

end StarAlgHomClass
