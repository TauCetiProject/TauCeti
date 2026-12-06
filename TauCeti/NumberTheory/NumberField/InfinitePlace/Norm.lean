/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The signed norm over the real places

For a totally real number field the product of the real embeddings is the field
norm, including its sign. This is useful for scalar transformation laws, where
the absolute-value product formula would discard the action of norm-negative units.
The proof uses Mathlib's expression of the norm as a product over embeddings.
-/

public section

namespace NumberField

open InfinitePlace

/-- The product of the real embeddings of a totally real number field is the signed norm. -/
theorem prod_realEmbedding_eq_norm {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    (x : F) : ∏ w : InfinitePlace F, w.realEmbedding x = (Algebra.norm ℚ x : ℝ) := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod, Complex.ofReal_ratCast,
    ← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings ℚ ℂ]
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
    (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun _ ↦ rfl)]
  have hbij : Function.Bijective (InfinitePlace.embedding (K := F)) := by
    refine ⟨embedding_injective F, fun φ ↦ ⟨InfinitePlace.mk φ, ?_⟩⟩
    rcases embedding_mk_eq φ with h | h
    · exact h
    · exact h.trans (ComplexEmbedding.isReal_iff.mp
        (IsTotallyReal.complexEmbedding_isReal φ))
  exact Fintype.prod_bijective _ hbij _ _ fun w ↦
    embedding_of_isReal_apply (IsTotallyReal.isReal w) x

end NumberField
