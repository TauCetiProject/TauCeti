/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Conjugations above real embeddings

In a Galois extension a conjugation above a specified complex embedding exists precisely
when the embedding is real on the base. Restricting the automorphism to a normal subextension
gives the conjugation for the restricted embedding.
-/

public section

namespace NumberField.ComplexEmbedding

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- A complex embedding of a Galois extension admits a conjugation over the base exactly
when its restriction to the base is real. -/
theorem exists_isConj_iff_isReal_comp [IsGalois F L] (φ : L →+* ℂ) :
    (∃ c : Gal(L/F), IsConj φ c) ↔ IsReal (φ.comp (algebraMap F L)) := by
  refine ⟨fun ⟨_, hc⟩ ↦ hc.isReal_comp, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_comp_symm_eq_of_comp_eq (k := F) φ (conjugate φ)
    (by rw [conjugate_comp, isReal_iff.mp h])
  exact ⟨c.symm, hc.symm⟩

/-- Restriction to a normal subextension preserves conjugation of embeddings. -/
theorem IsConj.restrictNormal {φ : L →+* ℂ} {c : Gal(L/F)} (hc : IsConj φ c)
    (K : Type*) [Field K] [Algebra F K] [Algebra K L] [IsScalarTower F K L] [Normal F K] :
    IsConj (φ.comp (algebraMap K L)) (c.restrictNormal K) := by
  apply RingHom.ext
  intro x
  exact (hc.eq (algebraMap K L x)).symm.trans
    (congrArg φ (c.restrictNormal_commutes K x)).symm

end NumberField.ComplexEmbedding
