/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Tempered.Embedding
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.NumberTheory.LocalField.Unramified.Character
import TauCeti.NumberTheory.WeilNumber.Embedding

/-!
# Examples of temperedness at a complex embedding

The trivial representation of `GL₂` is not tempered. An unramified character of `GL₁` with values in
an algebraic closure of `ℚ` is tempered at an embedding `ι` exactly when its value `ζ` at a
uniformizer satisfies `|ι ζ| = 1`. If `ζ` is a root of unity, this holds for every `ι`. If `ζ` is a
root of `X⁴ - X³ - X² - X + 1`, it holds for one embedding and fails for another, since the quartic
has a root on the unit circle and a real root greater than `1`.
-/

public section

open Matrix Polynomial Representation

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/- The trivial representation of `GL₂` is not tempered. -/
example : ¬IsTempered (trivial ℂ (GL (Fin 2) F) ℂ) :=
  not_isTempered_of_isTrivial

/-- The unramified character of `GL₁` with value `ζ` at a uniformizer is tempered at `ι` exactly
when `|ι ζ| = 1`. -/
theorem isIotaTempered_unramified_iff {E : Type*} [Field E] (ι : E →+* ℂ) (ζ : Eˣ) :
    IsIotaTempered ι (ofLinearCharacter (((zpowersHom Eˣ ζ).comp (normalizedValuation F)).comp
      (GeneralLinearGroup.det (n := Fin 1)))) ↔ ‖ι ζ‖ = 1 := by
  let : TopologicalSpace Eˣ := ⊥
  have hsm : IsSmoothCharacter ((zpowersHom Eˣ ζ).comp (normalizedValuation F)) := by
    convert isSmoothCharacter_unramifiedCharacter F ζ
    exact MonoidHom.ext fun x ↦ (unramifiedCharacter_apply ζ x).symm
  rw [isIotaTempered_ofLinearCharacter_iff,
    and_iff_right (hsm.comp GeneralLinearGroup.continuous_det)]
  simp only [MonoidHom.comp_apply, GeneralLinearGroup.det_scalar, Fintype.card_unique, pow_one,
    zpowersHom_apply, Units.val_zpow_eq_zpow_val, map_zpow₀, norm_zpow]
  refine ⟨fun h ↦ ?_, fun h z ↦ by rw [h, _root_.one_zpow]⟩
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  simpa [(isUniformizer_def π).1 hπ] using h π

/- A character of `GL₁` whose value at a uniformizer is a root of unity is absolutely tempered. -/
example {E : Type*} [Field E] {ζ : Eˣ} (hζ : IsOfFinOrder ζ) :
    IsAbsolutelyTempered (ofLinearCharacter (((zpowersHom Eˣ ζ).comp (normalizedValuation F)).comp
      (GeneralLinearGroup.det (n := Fin 1)))) := by
  refine isAbsolutelyTempered_def.2 fun ι ↦ ?_
  rw [isIotaTempered_unramified_iff]
  exact ((ι : E →* ℂ).isOfFinOrder ((Units.coeHom E).isOfFinOrder hζ)).norm_eq_one

/- **Temperedness depends on the embedding.** The unramified character of `GL₁` whose value at a
uniformizer is a root of `X⁴ - X³ - X² - X + 1` is tempered at one embedding of the algebraic
closure of `ℚ` and not at another. -/
example : ∃ (χ : GL (Fin 1) F →* (AlgebraicClosure ℚ)ˣ) (ι ι' : AlgebraicClosure ℚ →+* ℂ),
    IsIotaTempered ι (ofLinearCharacter χ) ∧ ¬IsIotaTempered ι' (ofLinearCharacter χ) := by
  have hroot (z : ℂ) (hz : aeval z (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℚ[X]) = 0)
      (ζ : AlgebraicClosure ℚ) (hζ : aeval ζ (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℚ[X]) = 0) :
      ∃ ι : AlgebraicClosure ℚ →+* ℂ, ι ζ = z := by
    have hmin : X ^ 4 - X ^ 3 - X ^ 2 - X + 1 = minpoly ℚ ζ :=
      minpoly.eq_of_irreducible_of_monic
        irreducible_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one hζ (by monicity!)
    have hz' : z ∈ (minpoly ℚ ζ).rootSet ℂ :=
      mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), hmin ▸ hz⟩
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hz'
    obtain ⟨ψ, hψ⟩ := hz'
    exact ⟨ψ, hψ⟩
  obtain ⟨z, hz, hz1⟩ :=
    exists_aeval_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one_eq_zero_and_norm_eq_one
  obtain ⟨r, hr1, hr⟩ :=
    exists_one_lt_and_aeval_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one_eq_zero
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℚ[X])
    irreducible_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one.degree_pos.ne'
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  obtain ⟨ι, hι⟩ := hroot z hz ζ hζ
  obtain ⟨ι', hι'⟩ := hroot r hr ζ hζ
  refine ⟨_, ι, ι', (isIotaTempered_unramified_iff ι (Units.mk0 ζ hζ0)).2 (by simpa [hι] using hz1),
    fun h ↦ hr1.ne' ?_⟩
  have := (isIotaTempered_unramified_iff ι' (Units.mk0 ζ hζ0)).1 h
  rwa [Units.val_mk0, hι', Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this

end TauCeti
