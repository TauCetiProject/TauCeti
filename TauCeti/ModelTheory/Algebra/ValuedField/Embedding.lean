/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.ValuedField.Language
public import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Data.Fin.VecNotation
import TauCeti.ModelTheory.Algebra.Ring.Hom

/-!
# Embeddings of valued fields

For the divisibility language of van den Dries, *Lectures on the model theory of valued
fields*, Definition 3.26, preserving and reflecting divisibility amounts to pulling back the
target valuation ring to the source valuation ring. Thus `ValuationSubring.valEmbeddingEquiv`
lets one use the same map as a first-order embedding and as a field homomorphism in the
algebraic theory of extensions.

The statement and choice of equivalence are informed by TauCeti PR #55181
(commit cf2d4cb588dc68ffd1b4b9c7a76caa2abf081560, statement reference only).
The ring reduct uses the approach of `FirstOrder.Ring.languageEquivEquivRingEquiv`.
-/

public section

namespace ValuationSubring

open TauCeti FirstOrder FirstOrder.Language

variable {K L M : Type*} [Field K] [Field L] [Field M]
  (V : ValuationSubring K) (W : ValuationSubring L) (U : ValuationSubring M)

/-- Embeddings in the valued-field language are exactly field maps whose pullback of
the target valuation ring is the source valuation ring. Both directions keep the function. -/
def valEmbeddingEquiv :
    @Language.Embedding valLang K L V.valStructure W.valStructure ≃
      {f : K →+* L // W.comap f = V} where
  toFun e := by
    letI := Ring.compatibleRingOfRing K
    letI := Ring.compatibleRingOfRing L
    letI := V.valStructure
    letI := W.valStructure
    have ops {n} (g : Language.ring.Functions n) (x : Fin n → K) :
        e (Structure.funMap g x) = Structure.funMap g (e ∘ x) := by
      have h := e.map_fun (.inl g) x
      rw [V.valStructure_funMap, W.valStructure_funMap] at h
      exact h
    let f : K →+* L :=
      { toFun := e
        map_zero' := by simpa using ops Ring.zeroFunc ![]
        map_one' := by simpa using ops Ring.oneFunc ![]
        map_add' := fun x y ↦ by simpa using ops Ring.addFunc ![x, y]
        map_mul' := fun x y ↦ by simpa using ops Ring.mulFunc ![x, y] }
    refine ⟨f, ?_⟩
    ext x
    rw [mem_comap, ← W.valStructure_relMap_valDvd_one_iff,
      ← V.valStructure_relMap_valDvd_one_iff]
    have h : e ∘ ![1, x] = ![1, f x] := by
      -- Since f was defined with toFun := e, both coercions reduce to the same function.
      change f ∘ ![1, x] = ![1, f x]
      rw [Matrix.comp_vec2, map_one]
    rw [← h, e.map_rel]
  invFun f := by
    letI := Ring.compatibleRingOfRing K
    letI := Ring.compatibleRingOfRing L
    letI := V.valStructure
    letI := W.valStructure
    refine { toFun := f.val, inj' := f.val.injective, map_fun' := ?_, map_rel' := ?_ }
    · rintro n (g | g) x
      · rw [V.valStructure_funMap, W.valStructure_funMap]
        exact HomClass.map_fun f.val g x
      · exact isEmptyElim g
    · rintro n (r | r) x
      · exact isEmptyElim r
      cases r
      rw [W.valStructure_relMap_valDvd_iff, V.valStructure_relMap_valDvd_iff]
      -- The implication in the quotient criterion ensures that zero divides only zero.
      simp only [Function.comp_apply, map_eq_zero, ← map_div₀, ← mem_comap, f.property]
  left_inv _ := by
    let := V.valStructure
    let := W.valStructure
    exact Language.Embedding.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (RingHom.ext fun _ ↦ rfl)

@[simp]
theorem valEmbeddingEquiv_apply_val_apply
    (e : @Language.Embedding valLang K L V.valStructure W.valStructure) (x : K) :
    (V.valEmbeddingEquiv W e).val x = e x := (rfl)

@[simp]
theorem valEmbeddingEquiv_symm_apply_apply (f : {f : K →+* L // W.comap f = V}) (x : K) :
    (V.valEmbeddingEquiv W).symm f x = f.val x := (rfl)

/-- A valued-field embedding preserves and reflects membership in the valuation ring. -/
@[simp]
theorem embedding_mem_iff
    (e : @Language.Embedding valLang K L V.valStructure W.valStructure) (x : K) :
    e x ∈ W ↔ x ∈ V := by
  rw [← V.valEmbeddingEquiv_apply_val_apply W e, ← mem_comap, (V.valEmbeddingEquiv W e).property]

@[simp]
theorem comap_valEmbeddingEquiv
    (e : @Language.Embedding valLang K L V.valStructure W.valStructure) :
    W.comap (V.valEmbeddingEquiv W e).val = V :=
  (V.valEmbeddingEquiv W e).property

@[simp]
theorem valEmbeddingEquiv_refl :
    (V.valEmbeddingEquiv V (@Language.Embedding.refl valLang K V.valStructure)) =
      ⟨RingHom.id K, V.comap_id⟩ := by
  apply Subtype.ext
  ext
  simp

@[simp]
theorem valEmbeddingEquiv_comp
    (g : @Language.Embedding valLang L M W.valStructure U.valStructure)
    (f : @Language.Embedding valLang K L V.valStructure W.valStructure) :
    (V.valEmbeddingEquiv U
      (@Language.Embedding.comp valLang K L V.valStructure W.valStructure M U.valStructure g f)) =
      ⟨(W.valEmbeddingEquiv U g).val.comp (V.valEmbeddingEquiv W f).val, by
        rw [← comap_comap, comap_valEmbeddingEquiv, comap_valEmbeddingEquiv]⟩ := by
  apply Subtype.ext
  ext
  simp

end ValuationSubring
