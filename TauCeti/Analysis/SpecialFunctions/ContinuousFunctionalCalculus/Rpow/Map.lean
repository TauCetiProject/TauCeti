/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Real powers under isomorphisms of `C⋆`-algebras

A `⋆`-algebra isomorphism `φ : A ≃⋆ₐ[ℂ] B` of unital `C⋆`-algebras commutes with the continuous
functional calculus, so it commutes with real powers: `φ (a ^ y) = φ a ^ y` for every `a`
(`StarAlgEquiv.map_rpow`). No hypothesis on `a` is needed: when `a` is not positive, or the power
is not continuous on its spectrum, both sides are the junk value `0`, since `φ` preserves the order
and the spectrum. Likewise `φ a` is strictly positive exactly when `a` is
(`StarAlgEquiv.isStrictlyPositive_map_iff`).

The typical isomorphism is conjugation `T ↦ U T U⁻¹` by a unitary `U : H ≃ₗᵢ[ℂ] K` between Hilbert
spaces (`LinearIsometryEquiv.conjStarAlgEquiv`), which reads an operator on `H` in an orthonormal
frame of `K`.
-/

public section

open scoped NNReal CStarAlgebra

namespace StarAlgEquiv

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A `⋆`-algebra isomorphism of unital `C⋆`-algebras commutes with real powers. -/
theorem map_rpow (φ : A ≃⋆ₐ[ℂ] B) (a : A) (y : ℝ) : φ (a ^ y) = φ a ^ y := by
  have hspec : spectrum ℝ≥0 (φ a) = spectrum ℝ≥0 a :=
    AlgEquiv.spectrum_eq ((φ.toAlgEquiv.restrictScalars ℝ).restrictScalars ℝ≥0) a
  rw [CFC.rpow_def, CFC.rpow_def]
  by_cases ha : 0 ≤ a
  · by_cases hf : ContinuousOn (fun x : ℝ≥0 ↦ x ^ y) (spectrum ℝ≥0 a)
    · exact StarAlgHomClass.map_cfc (S := ℂ) φ _ a hf (map_continuous φ) ha (map_nonneg φ ha)
    · rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn _ (hspec ▸ hf),
        map_zero]
  · have hφa : ¬ 0 ≤ φ a := fun h ↦ ha (by simpa using map_nonneg φ.symm h)
    rw [cfc_apply_of_not_predicate a ha, cfc_apply_of_not_predicate _ hφa, map_zero]

/-- A `⋆`-algebra isomorphism of unital `C⋆`-algebras preserves and reflects strict
positivity. -/
theorem isStrictlyPositive_map_iff (φ : A ≃⋆ₐ[ℂ] B) {a : A} :
    IsStrictlyPositive (φ a) ↔ IsStrictlyPositive a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using (IsStrictlyPositive.iff_of_unital.mpr
      ⟨map_nonneg φ.symm h.nonneg, h.isUnit.map φ.symm⟩ : IsStrictlyPositive (φ.symm (φ a)))
  · exact IsStrictlyPositive.iff_of_unital.mpr ⟨map_nonneg φ h.nonneg, h.isUnit.map φ⟩

end StarAlgEquiv
