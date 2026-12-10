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
uniqueness of the Fourier expansion.

The realization and uniqueness statements also appear in David Kurniadi Angdinata's LeanBridge,
commit `ac7c63720660`, in `Newform/GaloisActionOnNewforms.lean` and `Newform/Embedding.lean`.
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

end HeckeRing.GL2.Newform
