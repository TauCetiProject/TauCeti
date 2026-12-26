/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic

/-!
# Complex local factors of an embedding monomial

For a totally complex number field, grouping embeddings by infinite place expresses
the monomial on global elements in terms of the continuous characters of `ℂˣ`.
This is the local factorization used to recognize algebraic infinity types from
principal ideal values. The grouping follows the conjugate pairs in
`HeckeCharacter.coe_prod_infiniteComponent_eq_embeddingCharacter_mul_sign`.
-/

open NumberField NumberField.InfinitePlace

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

/-- Over a totally complex field, the embedding monomial is the product of the local
characters of its continuous infinity type. -/
public theorem AlgebraicInfinityType.embeddingCharacter_eq_prod_complexUnitsCharacter
    (n : AlgebraicInfinityType K) (x : Kˣ) :
    n.embeddingCharacter x = ∏ w : InfinitePlace K,
      complexUnitsCharacter (n.toContinuous.complexExponent ⟨w, IsTotallyComplex.isComplex w⟩)
        (n.toContinuous.complexAngularFrequency ⟨w, IsTotallyComplex.isComplex w⟩)
        (Units.map w.embedding.toMonoidHom x) := by
  classical
  apply Units.ext
  rw [coe_embeddingCharacter_apply, ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk,
    Units.coe_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hne : ComplexEmbedding.conjugate w.embedding ≠ w.embedding :=
    ComplexEmbedding.isReal_iff.not.mp (IsTotallyComplex.complexEmbedding_not_isReal _)
  have hf : (Finset.univ.filter fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    simpa only [mk_embedding, eq_comm] using
      (mk_eq_iff (φ := w.embedding) (ψ := σ))
  rw [hf, Finset.prod_pair hne.symm, toContinuous_complexExponent,
    toContinuous_complexAngularFrequency, ← Int.cast_add, coe_complexUnitsCharacter_intCast]
  simp [ComplexEmbedding.conjugate_coe_eq]

end TauCeti.GlobalNumberFields
