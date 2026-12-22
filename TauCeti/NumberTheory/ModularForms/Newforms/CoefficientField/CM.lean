/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.CoefficientField.Conjugation
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Realization
import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.SelfDual

/-!
# Totally real and CM coefficient fields of newforms

Every ring endomorphism of ℂ commutes with complex conjugation on the Fourier coefficients of
a newform (`apply_conj_qExpansion_coeff_eq_conj_apply`) and on the field they generate
(`apply_conj_eq_conj_apply_of_mem_coefficientField`). The coefficient identity uses the
compatibility of the dual with transport from `Newform.eq_conj_of_qExpansion_coeff_eq_map`.

Under every complex embedding of the coefficient field, its canonical involution acts as complex
conjugation (`isConj_coefficientFieldConj`). Thus the coefficient field is totally real exactly
when the newform is self-dual (`isTotallyReal_coefficientField_iff`) and is CM exactly when
the newform is not self-dual (`isCMField_coefficientField_iff`).

## Provenance

David Kurniadi Angdinata proved commutation for automorphisms of ℂ and both signature
criteria in [LeanBridge](https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/CoefficientFieldCM.lean#L144-L230)
(Apache-2.0). Xiangmiao Yin adapted the criteria to Tau Ceti and proved commutation for
arbitrary ring endomorphisms of ℂ.

## References

* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Proposition 3.2.
-/

public section

open UpperHalfPlane TauCeti NumberField NumberField.ComplexEmbedding
open scoped ComplexConjugate

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)

/-- Every ring endomorphism of `ℂ` commutes with complex conjugation on all Fourier coefficients
of a newform. -/
theorem apply_conj_qExpansion_coeff_eq_conj_apply (σ : ℂ →+* ℂ) (n : ℕ) :
    σ (conj ((qExpansion 1 f.toCuspForm).coeff n)) =
      conj (σ ((qExpansion 1 f.toCuspForm).coeff n)) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  obtain ⟨g, hg, _⟩ := (f.existsUnique_qExpansion_coeff_eq_map
    (σ.comp (CoefficientField f).val.toRingHom)).exists
  obtain ⟨g', hg', _⟩ := (f.conj.existsUnique_qExpansion_coeff_eq_map
    (σ.comp (CoefficientField f.conj).val.toRingHom)).exists
  calc
    _ = σ ((qExpansion 1 f.conj.toCuspForm).coeff n) := by rw [qExpansion_coeff_conj]
    _ = (qExpansion 1 g'.toCuspForm).coeff n := (hg' ⟨n, hn⟩).symm
    _ = conj ((qExpansion 1 g.toCuspForm).coeff n) := by
      rw [eq_conj_of_qExpansion_coeff_eq_map σ hg hg', qExpansion_coeff_conj]
    _ = _ := congrArg conj (hg ⟨n, hn⟩)

/-- Every ring endomorphism of `ℂ` commutes with complex conjugation on the coefficient field
of a newform. -/
theorem apply_conj_eq_conj_apply_of_mem_coefficientField (σ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ CoefficientField f) : σ (conj x) = conj (σ x) := by
  rw [CoefficientField_def] at hx
  refine IntermediateField.apply_conj_eq_conj_apply_of_mem_adjoin σ ?_ hx
  rintro _ ⟨n, rfl⟩
  exact f.apply_conj_qExpansion_coeff_eq_conj_apply σ n

/-- Under every embedding of the coefficient field into `ℂ`, its canonical involution acts as
complex conjugation. -/
theorem isConj_coefficientFieldConj (φ : CoefficientField f →+* ℂ) :
    IsConj φ f.coefficientFieldConj :=
  (CoefficientField f).isConj_of_forall_map_conj f.coe_coefficientFieldConj_apply
    (fun σ _ hx ↦ f.apply_conj_eq_conj_apply_of_mem_coefficientField σ.toRingHom hx) φ

/-- The coefficient field is totally real exactly when the newform is self-dual. -/
theorem isTotallyReal_coefficientField_iff :
    NumberField.IsTotallyReal (CoefficientField f) ↔ f.IsSelfDual :=
  (TauCeti.NumberField.isTotallyReal_iff_eq_one_of_forall_isConj
    f.isConj_coefficientFieldConj).trans f.coefficientFieldConj_eq_one_iff

/-- The coefficient field is CM exactly when the newform is not self-dual. -/
theorem isCMField_coefficientField_iff :
    NumberField.IsCMField (CoefficientField f) ↔ ¬ f.IsSelfDual :=
  (TauCeti.NumberField.isCMField_iff_ne_one_of_forall_isConj
    f.isConj_coefficientFieldConj).trans f.coefficientFieldConj_eq_one_iff.not

end HeckeRing.GL2.Newform
