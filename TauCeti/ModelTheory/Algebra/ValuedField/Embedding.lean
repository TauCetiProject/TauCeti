/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.ValuedField.Language

/-!
# Embeddings of valued fields

An embedding in the language of valued fields is exactly a field embedding whose inverse
image of the target valuation subring is the source valuation subring. The constructions
`RingHom.toValuedFieldEmbedding` and `FirstOrder.Language.Embedding.toValuedFieldRingHom`
give the two directions; `ValuationSubring.valEmbeddingEquiv` packages their equivalence.
Thus algebraic extensions preserving the valuation subring can be used as first-order
embeddings, including preservation and reflection of valuation divisibility.

We follow the divisibility convention of van den Dries, *Lectures on the model theory of
valued fields*, Definition 3.26: the divisor is the first argument.
-/

public section

open FirstOrder FirstOrder.Language TauCeti

namespace RingHom

variable {K L : Type*} [Field K] [Field L]

/-- A field embedding pulling back the target valuation subring to the source is an
embedding in the language of valued fields. -/
def toValuedFieldEmbedding (f : K →+* L) (V : ValuationSubring K)
    (W : ValuationSubring L) (h : W.comap f = V) :
    @Embedding valLang K L V.valStructure W.valStructure := by
  letI := V.valStructure
  letI := W.valStructure
  exact {
    toEmbedding := ⟨f, f.injective⟩
    map_fun' := by
      intro n s x
      cases s with
      | inl s =>
        rw [V.valStructure_funMap s, W.valStructure_funMap s]
        cases s <;> simp [Function.comp_def]
      | inr s => exact isEmptyElim s
    map_rel' := by
      intro n r x
      cases r with
      | inl r => exact isEmptyElim r
      | inr r =>
        cases r
        rw [W.valStructure_relMap_valDvd_iff, V.valStructure_relMap_valDvd_iff]
        have hmem (a : K) : f a ∈ W ↔ a ∈ V := by
          rw [← ValuationSubring.mem_comap, h]
        simp only [Function.comp_apply, map_eq_zero_iff f f.injective]
        exact and_congr Iff.rfl (by simpa only [map_div₀] using hmem (x 1 / x 0)) }

/-- The valued-field embedding induced by a field embedding has the same underlying map. -/
@[simp]
theorem toValuedFieldEmbedding_apply (f : K →+* L) (V : ValuationSubring K)
    (W : ValuationSubring L) (h : W.comap f = V) (x : K) :
    f.toValuedFieldEmbedding V W h x = f x := (rfl)

end RingHom

namespace FirstOrder.Language.Embedding

variable {K L : Type*} [Field K] [Field L]
variable {V : ValuationSubring K} {W : ValuationSubring L}

/-- Forget valuation divisibility in a valued-field embedding to obtain a field embedding. -/
def toValuedFieldRingHom (f : @Embedding valLang K L V.valStructure W.valStructure) :
    K →+* L := by
  letI := V.valStructure
  letI := W.valStructure
  exact {
    toFun := f
    map_one' := by
      have hf := f.map_fun (.inl FirstOrder.Ring.oneFunc) ![]
      rw [V.valStructure_funMap, W.valStructure_funMap] at hf
      simpa [FirstOrder.Ring.compatibleRingOfRing] using hf
    map_zero' := by
      have hf := f.map_fun (.inl FirstOrder.Ring.zeroFunc) ![]
      rw [V.valStructure_funMap, W.valStructure_funMap] at hf
      simpa [FirstOrder.Ring.compatibleRingOfRing] using hf
    map_add' := by
      intro x y
      have hf := f.map_fun (.inl FirstOrder.Ring.addFunc) ![x, y]
      rw [V.valStructure_funMap, W.valStructure_funMap] at hf
      simpa [FirstOrder.Ring.compatibleRingOfRing] using hf
    map_mul' := by
      intro x y
      have hf := f.map_fun (.inl FirstOrder.Ring.mulFunc) ![x, y]
      rw [V.valStructure_funMap, W.valStructure_funMap] at hf
      simpa [FirstOrder.Ring.compatibleRingOfRing] using hf }

/-- Forgetting valuation divisibility preserves the underlying map. -/
@[simp]
theorem toValuedFieldRingHom_apply
    (f : @Embedding valLang K L V.valStructure W.valStructure) (x : K) :
    f.toValuedFieldRingHom x = f x := (rfl)

/-- A valued-field embedding pulls the target valuation subring back to the source. -/
@[simp]
theorem comap_toValuedFieldRingHom
    (f : @Embedding valLang K L V.valStructure W.valStructure) :
    W.comap f.toValuedFieldRingHom = V := by
  let := V.valStructure
  let := W.valStructure
  ext x
  have hf := f.map_rel valDvd ![1, x]
  have hone : f 1 = 1 := f.toValuedFieldRingHom.map_one
  simpa [Function.comp_def, hone] using hf

end FirstOrder.Language.Embedding

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L]

/-- Embeddings in the language of valued fields correspond to field embeddings with the
specified inverse image of the target valuation subring. -/
def valEmbeddingEquiv (V : ValuationSubring K) (W : ValuationSubring L) :
    @Embedding valLang K L V.valStructure W.valStructure ≃
      {f : K →+* L // W.comap f = V} where
  toFun f := ⟨f.toValuedFieldRingHom, f.comap_toValuedFieldRingHom⟩
  invFun f := f.val.toValuedFieldEmbedding V W f.property
  left_inv f := by
    let := V.valStructure
    let := W.valStructure
    apply FirstOrder.Language.Embedding.ext
    intro x
    rfl
  right_inv f := by ext; rfl

/-- The field embedding corresponding to a valued-field embedding has the same values. -/
@[simp]
theorem valEmbeddingEquiv_apply (V : ValuationSubring K) (W : ValuationSubring L)
    (f : @Embedding valLang K L V.valStructure W.valStructure) :
    (V.valEmbeddingEquiv W f).val = f.toValuedFieldRingHom := (rfl)

/-- The inverse correspondence equips a field embedding with its valued-field structure. -/
@[simp]
theorem valEmbeddingEquiv_symm_apply (V : ValuationSubring K) (W : ValuationSubring L)
    (f : {f : K →+* L // W.comap f = V}) :
    (V.valEmbeddingEquiv W).symm f = f.val.toValuedFieldEmbedding V W f.property := (rfl)

end ValuationSubring
