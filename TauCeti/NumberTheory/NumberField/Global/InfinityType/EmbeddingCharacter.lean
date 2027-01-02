/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Local factors of an embedding monomial

Grouping embeddings by infinite place expresses the monomial on global elements
as a product of real and complex characters. This gives the local factors used
both to compare signs on global units and to recover an algebraic infinity type
from principal ideal values.
-/

open NumberField NumberField.InfinitePlace

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The embedding monomial is the product of the real and complex characters of its
continuous infinity type. Each complex place contributes a pair of conjugate embeddings. -/
public theorem AlgebraicInfinityType.embeddingCharacter_eq_prod_real_mul_prod_complex
    (n : AlgebraicInfinityType K) (x : Kˣ) :
    n.embeddingCharacter x =
      (∏ w : {w : InfinitePlace K // w.IsReal},
        realUnitsCharacter (n.toContinuous.realExponent w) (n.toContinuous.realParity w)
          (Units.map (embedding_of_isReal w.property).toMonoidHom x)) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        complexUnitsCharacter (n.toContinuous.complexExponent w)
          (n.toContinuous.complexAngularFrequency w) (Units.map w.val.embedding.toMonoidHom x) := by
  have hf (w : InfinitePlace K) :
      (Finset.univ.filter fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = w) =
        {w.embedding, ComplexEmbedding.conjugate w.embedding} :=
    Finset.coe_injective (by simpa using w.setOf_mk_eq)
  apply Units.ext
  rw [coe_embeddingCharacter_apply, ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk,
    prod_eq_prod_mul_prod, Units.val_mul, Units.coe_prod, Units.coe_prod]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ ↦ ?_)
    (Finset.prod_congr rfl fun w _ ↦ ?_)
  · rw [hf, conjugate_embedding_eq_of_isReal w.property, Finset.insert_eq_of_mem
      (Finset.mem_singleton_self _), Finset.prod_singleton, toContinuous_realExponent,
      toContinuous_realParity, coe_realUnitsCharacter_intCast]
    simp [embedding_of_isReal_apply]
  · have hne : w.val.embedding ≠ ComplexEmbedding.conjugate w.val.embedding :=
      fun h ↦ isComplex_iff.mp w.property (ComplexEmbedding.isReal_iff.mpr h.symm)
    rw [hf, Finset.prod_pair hne, toContinuous_complexExponent,
      toContinuous_complexAngularFrequency, ← Int.cast_add, coe_complexUnitsCharacter_intCast]
    simp [ComplexEmbedding.conjugate_coe_eq]

end TauCeti.GlobalNumberFields
