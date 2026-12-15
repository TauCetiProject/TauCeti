/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Nebentypus
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField

/-!
# Realization of embeddings of newform coefficient fields

Every embedding of the coefficient field into ℂ determines a unique newform of the same level
and weight. The embedding transports all positive-index Fourier coefficients and every value of
the nebentypus. This follows by extending the embedding to a complex automorphism and applying
uniqueness of the Fourier expansion. The newform realizing an embedding `φ` of the coefficient
field of `f` is the Galois conjugate `f^φ` of `f`.

The realization and uniqueness statements also appear in David Kurniadi Angdinata's LeanBridge,
commit `ac7c63720660`, in `Newform/GaloisActionOnNewforms.lean` and `Newform/Embedding.lean`.

## Main definitions

* `HeckeRing.GL2.Newform.galoisConjugate f φ`: the conjugate `f^φ` of a newform `f` by an
  embedding `φ` of its coefficient field into `ℂ`.

## Main results

* `HeckeRing.GL2.Newform.existsUnique_qExpansion_coeff_eq_map`: every embedding of the
  coefficient field is realized by a unique newform of the same level and weight.
* `HeckeRing.GL2.Newform.qExpansion_coeff_galoisConjugate`: `aₙ(f^φ) = φ(aₙ(f))` for `n ≥ 1`.
* `HeckeRing.GL2.Newform.galoisConjugate_eq_iff`: `f^φ` is the only newform with these
  coefficients.
* `HeckeRing.GL2.Newform.galoisConjugate_injective`: distinct embeddings give distinct conjugates.
* `HeckeRing.GL2.Newform.CoefficientField_galoisConjugate`: the coefficient field of `f^φ` is
  `φ(K_f)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
-/

public section

open UpperHalfPlane TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Every embedding of the coefficient field is realized by a unique newform at the same
level and weight, with the transported nebentypus. -/
theorem existsUnique_qExpansion_coeff_eq_map (f : Newform N k) (φ : CoefficientField f →+* ℂ) :
    ∃! g : Newform N k,
      (∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
        φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩) ∧
      ∀ u : (ZMod N)ˣ, (g.χ u : ℂ) = φ ⟨(f.χ u : ℂ), char_mem_CoefficientField f u⟩ := by
  obtain ⟨σ, hσ⟩ :=
    IntermediateField.exists_ringEquiv_apply_eq_of_isAlgebraic (CoefficientField f) φ
  obtain ⟨g, hg⟩ := f.exists_newform_qExpansion_coeff_eq_map σ
  have hc (n : ℕ+) := (hg n).trans (hσ ⟨_, coeff_mem_CoefficientField f n⟩)
  refine ⟨g, ⟨hc, χ_apply_eq_map_of_qExpansion_coeff_eq_map φ (S := ∅) (fun n _ _ ↦ hc n)⟩,
    fun g' hg' ↦ ?_⟩
  exact injective_qExpansion_coeff_pnat (funext fun n ↦ (hg'.1 n).trans (hc n).symm)

/-- The **Galois conjugate** `f^φ` of a newform `f` by an embedding `φ` of its coefficient field
into `ℂ`: the unique newform of the same level and weight whose Fourier coefficients `aₙ`,
`n ≥ 1`, are the images under `φ` of those of `f` (`existsUnique_qExpansion_coeff_eq_map`). -/
noncomputable def galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ) :
    Newform N k :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose

/-- The coefficient `aₙ(f^φ)`, `n ≥ 1`, is `φ(aₙ(f))`. -/
@[simp]
theorem qExpansion_coeff_galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ)
    (n : ℕ+) : (qExpansion 1 (f.galoisConjugate φ).toCuspForm).coeff n =
      φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩ :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose_spec.1 n

/-- The nebentypus of `f^φ` is that of `f` transported by `φ`. -/
@[simp]
theorem coe_χ_galoisConjugate_apply (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ)
    (u : (ZMod N)ˣ) :
    ((f.galoisConjugate φ).χ u : ℂ) = φ ⟨(f.χ u : ℂ), char_mem_CoefficientField f u⟩ :=
  (f.existsUnique_qExpansion_coeff_eq_map φ).exists.choose_spec.2 u

/-- `f^φ` is the only newform whose coefficients `aₙ`, `n ≥ 1`, are the images under `φ` of those
of `f`. -/
theorem galoisConjugate_eq_iff {f g : Newform N k} {φ : CoefficientField f →ₐ[ℚ] ℂ} :
    f.galoisConjugate φ = g ↔ ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
      φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩ := by
  refine ⟨by rintro rfl; exact f.qExpansion_coeff_galoisConjugate φ, fun h ↦ ?_⟩
  exact injective_qExpansion_coeff_pnat
    (funext fun n ↦ (f.qExpansion_coeff_galoisConjugate φ n).trans (h n).symm)

/-- The conjugate of `f` by the inclusion of its coefficient field is `f`. -/
@[simp]
theorem galoisConjugate_val (f : Newform N k) :
    f.galoisConjugate (CoefficientField f).val = f :=
  galoisConjugate_eq_iff.mpr fun _ ↦ rfl

/-- **Distinct embeddings give distinct conjugates**: `φ ↦ f^φ` is injective, since the
coefficients `aₙ(f)`, `n ≥ 1`, generate the coefficient field `K_f`. -/
theorem galoisConjugate_injective (f : Newform N k) : Function.Injective f.galoisConjugate :=
  fun φ ψ h ↦ IntermediateField.algHom_ext_of_eq_adjoin ℚ (CoefficientField_def f) <| by
    rintro _ ⟨n, rfl⟩
    rw [← f.qExpansion_coeff_galoisConjugate φ n, h, f.qExpansion_coeff_galoisConjugate ψ n]

/-- The coefficient field of `f^φ` is the image `φ(K_f)` of that of `f`: it is generated by the
coefficients `φ(aₙ(f))`. -/
theorem CoefficientField_galoisConjugate (f : Newform N k) (φ : CoefficientField f →ₐ[ℚ] ℂ) :
    CoefficientField (f.galoisConjugate φ) = φ.fieldRange := by
  -- `φ` is the restriction of an automorphism `τ` of `ℂ`, so `φ(K_f) = τ(K_f)`
  obtain ⟨τ, hτ⟩ := IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic _ φ
  have hφ : φ.fieldRange = (CoefficientField f).map (τ : ℂ →ₐ[ℚ] ℂ) := by
    ext y
    simp only [AlgHom.mem_fieldRange, IntermediateField.mem_map, AlgEquiv.coe_toAlgHom]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.property, (hτ x).trans hx⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, (hτ ⟨x, hx⟩).symm.trans hxy⟩⟩
  -- `τ(K_f)` is generated by the images `τ(aₙ(f))`
  have hτK : (CoefficientField f).map (τ : ℂ →ₐ[ℚ] ℂ) = IntermediateField.adjoin ℚ
      ((τ : ℂ →ₐ[ℚ] ℂ) '' Set.range fun n : ℕ+ ↦ (qExpansion 1 f.toCuspForm).coeff n) := by
    rw [← IntermediateField.adjoin_map, ← CoefficientField_def]
  rw [CoefficientField_def (f.galoisConjugate φ), hφ, hτK, ← Set.range_comp]
  congr 2
  funext n
  exact (f.qExpansion_coeff_galoisConjugate φ n).trans (hτ ⟨_, coeff_mem_CoefficientField f n⟩).symm

end HeckeRing.GL2.Newform
