/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.CompactPerturbation
public import TauCeti.Examples.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Weyl's theorem on `ℓ²`: compact and noncompact perturbations of zero

The zero operator on `ℓ²(ℕ, ℂ)` has essential spectrum `{0}`
(`TauCeti.Examples.EssentialSpectrum.essentialSpectrum_zero`).

* Adding the orthogonal projection onto a line, a compact self-adjoint operator, keeps the
  essential spectrum `{0}` (`essentialSpectrum_starProjection_span_singleton_vadd_zero`), by
  Weyl's theorem.
* Adding the identity moves it to `{1}` (`essentialSpectrum_one_vadd_zero`): `1` is an eigenvalue
  of infinite multiplicity of the identity. So the compactness hypothesis of Weyl's theorem cannot
  be dropped, and Weyl's theorem shows that the identity of `ℓ²(ℕ, ℂ)` is not a compact operator
  (`not_isCompactOperator_one`).
-/

public section

open scoped lp

namespace TauCeti.Examples.CompactPerturbation

open EssentialSpectrum

/-- **Check.** Adding to the zero operator on `ℓ²(ℕ, ℂ)` the orthogonal projection onto the line
spanned by a vector `v` does not change its essential spectrum `{0}`. -/
theorem essentialSpectrum_starProjection_span_singleton_vadd_zero (v : ℓ²(ℕ, ℂ)) :
    (((ℂ ∙ v).starProjection : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) +ᵥ
      (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ))).essentialSpectrum = {0} := by
  rw [(LinearPMap.isSelfAdjoint_zero : IsSelfAdjoint (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)))
    |>.essentialSpectrum_vadd_of_isCompactOperator (isSelfAdjoint_starProjection _) ?_,
    essentialSpectrum_zero]
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  have hR : LinearMap.range ((ℂ ∙ v).starProjection : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) = ℂ ∙ v :=
    Submodule.range_starProjection _
  rw [LinearMap.HasFiniteRange, hR]
  exact Submodule.fg_span_singleton v

/-- The zero operator on `ℓ²(ℕ, ℂ)` is not Fredholm: its kernel is infinite-dimensional. -/
private theorem not_isFredholm_zero : ¬(0 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)).IsFredholm := by
  have h : (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)) =
      ((0 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)).toPMap ⊤ := by
    ext <;> simp [LinearPMap.zero_apply]
  have h0 : (0 : ℂ) ∈ (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)).essentialSpectrum := by
    rw [essentialSpectrum_zero]
    rfl
  rw [h, (IsSelfAdjoint.zero (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).mem_essentialSpectrum_toPMap_top_iff,
    map_zero, sub_zero] at h0
  exact h0

/-- **Check.** Adding the identity to the zero operator on `ℓ²(ℕ, ℂ)` moves its essential spectrum
from `{0}` to `{1}`. -/
theorem essentialSpectrum_one_vadd_zero :
    (((1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) +ᵥ
      (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ))).essentialSpectrum = {1} := by
  have h : ((1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) +ᵥ
      (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)) =
      ((1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)).toPMap ⊤ := by
    ext <;> simp [LinearPMap.vadd_apply, LinearPMap.zero_apply]
  have hshift (z : ℂ) : 1 - algebraMap ℂ (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) z =
      (1 - z) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) := by
    rw [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
  ext z
  rw [h, (IsSelfAdjoint.one (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).mem_essentialSpectrum_toPMap_top_iff,
    Set.mem_singleton_iff, hshift]
  refine ⟨fun hF ↦ by_contra fun hz ↦ hF ?_, ?_⟩
  · exact ContinuousLinearMap.IsFredholm.id.smul (sub_ne_zero.2 (Ne.symm hz))
  · rintro rfl
    rw [sub_self, zero_smul]
    exact not_isFredholm_zero

/-- **Check.** The identity of `ℓ²(ℕ, ℂ)` is not a compact operator: otherwise, by Weyl's theorem,
adding it to the zero operator would not change the essential spectrum `{0}`. -/
theorem not_isCompactOperator_one : ¬IsCompactOperator (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) := fun h ↦ by
  have hW := (LinearPMap.isSelfAdjoint_zero : IsSelfAdjoint (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)))
    |>.essentialSpectrum_vadd_of_isCompactOperator (IsSelfAdjoint.one _) h
  rw [essentialSpectrum_one_vadd_zero, essentialSpectrum_zero, Set.singleton_eq_singleton_iff] at hW
  exact one_ne_zero hW

end TauCeti.Examples.CompactPerturbation
