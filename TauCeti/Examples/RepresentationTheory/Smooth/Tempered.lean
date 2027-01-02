/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.RepresentationTheory.Smooth.Tempered.Embedding
import Mathlib.Topology.Algebra.Group.Matrix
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
theorem isIotaTempered_unramifiedCharacter_iff {E : Type*} [Field E] [TopologicalSpace Eˣ]
    (ι : E →+* ℂ) (ζ : Eˣ) :
    IsIotaTempered ι (ofLinearCharacter ((unramifiedCharacter F ζ : Fˣ →* Eˣ).comp
      (GeneralLinearGroup.det (n := Fin 1)))) ↔ ‖ι ζ‖ = 1 := by
  rw [isIotaTempered_ofLinearCharacter_iff, and_iff_right
    ((isSmoothCharacter_unramifiedCharacter F ζ).comp GeneralLinearGroup.continuous_det)]
  simp only [MonoidHom.comp_apply, GeneralLinearGroup.det_scalar, Fintype.card_unique, pow_one,
    MonoidHom.coe_ofClass]
  refine ⟨fun h ↦ ?_, fun h z ↦ by simp [h]⟩
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  simpa only [unramifiedCharacter_apply_of_isUniformizer ζ hπ] using h π

/- A character of `GL₁` whose value at a uniformizer is a root of unity is absolutely tempered. -/
example {E : Type*} [Field E] [TopologicalSpace Eˣ] {ζ : Eˣ} (hζ : IsOfFinOrder ζ) :
    IsAbsolutelyTempered (ofLinearCharacter ((unramifiedCharacter F ζ : Fˣ →* Eˣ).comp
      (GeneralLinearGroup.det (n := Fin 1)))) := by
  refine isAbsolutelyTempered_def.2 fun ι ↦ ?_
  rw [isIotaTempered_unramifiedCharacter_iff]
  exact ((ι : E →* ℂ).isOfFinOrder ((Units.coeHom E).isOfFinOrder hζ)).norm_eq_one

/- **Temperedness depends on the embedding.** The unramified character of `GL₁` whose value at a
uniformizer is a root of `X⁴ - X³ - X² - X + 1` is tempered at one embedding of the algebraic
closure of `ℚ` and not at another. -/
example : ∃ (χ : GL (Fin 1) F →* (AlgebraicClosure ℚ)ˣ) (ι ι' : AlgebraicClosure ℚ →+* ℂ),
    IsIotaTempered ι (ofLinearCharacter χ) ∧ ¬IsIotaTempered ι' (ofLinearCharacter χ) := by
  let : TopologicalSpace (AlgebraicClosure ℚ)ˣ := ⊥
  obtain ⟨ζ, ι, ι', -, hι, hι'⟩ := exists_norm_apply_eq_one_and_one_lt_norm_apply
  exact ⟨_, ι, ι', (isIotaTempered_unramifiedCharacter_iff ι ζ).2 hι,
    fun h ↦ hι'.ne' ((isIotaTempered_unramifiedCharacter_iff ι' ζ).1 h)⟩

end TauCeti
