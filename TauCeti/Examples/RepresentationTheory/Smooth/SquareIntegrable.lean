/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.BaseChange
import TauCeti.NumberTheory.WeilNumber.Embedding

/-!
# Examples of square-integrable smooth representations

Let `F` be a nonarchimedean local field. The quotient of `Fˣ` by its centre is trivial, so a
character of `Fˣ` is square-integrable modulo the centre at a complex embedding `ι` of its
coefficient field exactly when it is smooth and unitary at `ι`. For the unramified character with
value `ζ` at a uniformizer this says that `|ι ζ| = 1`. If `ζ` is a root of unity, for instance a
primitive cube root of unity for `F = 𝔽₄((t))`, this holds for every `ι`. If `ζ` is a root of
`X⁴ - X³ - X² - X + 1`, it holds for one embedding and fails for another.
-/

public section

open MeasureTheory Representation

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace Fˣ] [OpensMeasurableSpace (Fˣ ⧸ Subgroup.center Fˣ)]
  {μ : Measure (Fˣ ⧸ Subgroup.center Fˣ)} [IsFiniteMeasureOnCompacts μ]

/-- The unramified character of `Fˣ` with value `ζ` at a uniformizer is square-integrable modulo the
centre at `ι` exactly when `|ι ζ| = 1`. -/
theorem isIotaSquareIntegrableMod_unramifiedCharacter_iff {E : Type*} [Field E]
    [TopologicalSpace Eˣ] (ι : E →+* ℂ) (ζ : Eˣ) :
    IsIotaSquareIntegrableMod ι (ofLinearCharacter (unramifiedCharacter F ζ : Fˣ →* Eˣ))
      (Subgroup.center Fˣ) μ ↔ ‖ι ζ‖ = 1 := by
  have : Subsingleton (Fˣ ⧸ Subgroup.center Fˣ) :=
    QuotientGroup.subsingleton_iff.2 CommGroup.center_eq_top
  have := isSmooth_ofLinearCharacter_iff.2 (isSmoothCharacter_unramifiedCharacter F ζ)
  rw [isIotaSquareIntegrableMod_iff_of_compactSpace, and_iff_right IsAdmissible.of_isNoetherian,
    hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff]
  refine ⟨fun h ↦ ?_, fun h z ↦ by simp [h]⟩
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  simpa [unramifiedCharacter_apply_of_isUniformizer ζ hπ] using
    h ⟨π, by simp [CommGroup.center_eq_top]⟩

/- A character of `Fˣ` whose value at a uniformizer is a root of unity is absolutely
square-integrable modulo the centre. -/
example {E : Type*} [Field E] [TopologicalSpace Eˣ] {ζ : Eˣ} (hζ : IsOfFinOrder ζ) :
    IsAbsolutelySquareIntegrableMod (ofLinearCharacter (unramifiedCharacter F ζ : Fˣ →* Eˣ))
      (Subgroup.center Fˣ) μ :=
  isAbsolutelySquareIntegrableMod_def.2 fun ι ↦
    (isIotaSquareIntegrableMod_unramifiedCharacter_iff ι ζ).2
      ((ι : E →* ℂ).isOfFinOrder ((Units.coeHom E).isOfFinOrder hζ)).norm_eq_one

/- **Square-integrability depends on the embedding.** The unramified character of `Fˣ` whose value
at a uniformizer is a root of `X⁴ - X³ - X² - X + 1` is square-integrable modulo the centre at one
embedding of the algebraic closure of `ℚ` and not at another. -/
example : ∃ (χ : Fˣ →* (AlgebraicClosure ℚ)ˣ) (ι ι' : AlgebraicClosure ℚ →+* ℂ),
    IsIotaSquareIntegrableMod ι (ofLinearCharacter χ) (Subgroup.center Fˣ) μ ∧
      ¬IsIotaSquareIntegrableMod ι' (ofLinearCharacter χ) (Subgroup.center Fˣ) μ := by
  let : TopologicalSpace (AlgebraicClosure ℚ)ˣ := ⊥
  obtain ⟨ζ, ι, ι', hι, hι'⟩ := exists_norm_apply_eq_one_and_one_lt_norm_apply
  exact ⟨_, ι, ι', (isIotaSquareIntegrableMod_unramifiedCharacter_iff ι ζ).2 hι,
    fun h ↦ hι'.ne' ((isIotaSquareIntegrableMod_unramifiedCharacter_iff ι' ζ).1 h)⟩

end TauCeti
