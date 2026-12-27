/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ComplexConjugation

/-!
# Embeddings over a real place with a prescribed complex conjugation

At a real place, the same embedding of the ground field is needed to
base change an algebraic group to ℝ and to identify its real points
with its points over the completion. On the algebraic closure we also
record which element of the absolute Galois group acts by conjugation.

An embedding with the prescribed conjugation exists precisely for the
algebra structure determined by the place. Two such extensions, possibly
giving different complex conjugations, differ by a unique element of
the absolute Galois group.
-/

public noncomputable section

open Field NumberField InfinitePlace

namespace TauCeti.GaloisRep

variable {K : Type*} [Field K] {w : InfinitePlace K} {c : absoluteGaloisGroup K}
  {hc : IsComplexConjugation w c}

/-- An extension to the algebraic closure of the real embedding at `w`, with
the given element of the absolute Galois group acting by complex conjugation. -/
@[ext]
structure RealPlaceEmbedding [Algebra K ℝ] (hc : IsComplexConjugation w c) where
  /-- The embedding of the algebraic closure. -/
  embedding : AlgebraicClosure K →+* ℂ
  /-- This embedding carries the specified element to complex conjugation. -/
  isConj : ComplexEmbedding.IsConj embedding c
  /-- Its restriction to the ground field is the given real algebra structure. -/
  embedding_algebraMap : ∀ x,
    embedding (algebraMap K (AlgebraicClosure K) x) = (algebraMap K ℝ x : ℂ)
  /-- The given algebra structure belongs to the specified real place. -/
  algebraMap_eq : algebraMap K ℝ = embedding_of_isReal hc.isReal

attribute [simp] RealPlaceEmbedding.embedding_algebraMap

namespace RealPlaceEmbedding

variable [Algebra K ℝ] (h : RealPlaceEmbedding hc)

/-- The restriction of the embedding to the ground field induces `w`. -/
@[simp]
theorem mk_embedding_comp_algebraMap :
    InfinitePlace.mk (h.embedding.comp (algebraMap K _)) = w := by
  have he : h.embedding.comp (algebraMap K _) = w.embedding := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, h.embedding_algebraMap, h.algebraMap_eq, embedding_of_isReal_apply]
  rw [he, mk_embedding]

/-- An embedding of the algebraic closure occurs with the given algebra structure
and conjugation precisely when its restriction induces `w`, it carries `c` to
complex conjugation, and the algebra map to `ℝ` is the real embedding at `w`. -/
theorem exists_embedding_eq_iff (ι : AlgebraicClosure K →+* ℂ) :
    (∃ l : RealPlaceEmbedding hc, l.embedding = ι) ↔
      InfinitePlace.mk (ι.comp (algebraMap K _)) = w ∧ ComplexEmbedding.IsConj ι c ∧
        algebraMap K ℝ = embedding_of_isReal hc.isReal := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l.mk_embedding_comp_algebraMap, l.isConj, l.algebraMap_eq⟩
  rintro ⟨hw, hι, he⟩
  refine ⟨⟨ι, hι, fun x ↦ ?_, he⟩, rfl⟩
  rw [he, embedding_of_isReal_apply, ← hw, embedding_mk_eq_of_isReal hι.isReal_comp,
    RingHom.comp_apply]

/-- An extension with conjugation `c` exists if and only if the given algebra map
to `ℝ` is the real embedding attached to `w`. -/
theorem nonempty_iff :
    Nonempty (RealPlaceEmbedding hc) ↔ algebraMap K ℝ = embedding_of_isReal hc.isReal := by
  refine ⟨fun ⟨l⟩ ↦ l.algebraMap_eq, fun he ↦ ?_⟩
  obtain ⟨ι, hw, hι⟩ := isComplexConjugation_iff.mp hc
  obtain ⟨l, _⟩ := (exists_embedding_eq_iff (hc := hc) ι).mpr ⟨hw, hι, he⟩
  exact ⟨l⟩

omit [Algebra K ℝ] in
/-- Every complex conjugation at `w` is realized by an embedding extending the
real embedding of the ground field at `w`. -/
theorem nonempty (hc : IsComplexConjugation w c) :
    letI := (embedding_of_isReal hc.isReal).toAlgebra
    Nonempty (RealPlaceEmbedding hc) := by
  let := (embedding_of_isReal hc.isReal).toAlgebra
  exact nonempty_iff.mpr (RingHom.algebraMap_toAlgebra _)

/-- Precompose the extension by a Galois automorphism over the ground field. -/
def comp (σ : absoluteGaloisGroup K) : RealPlaceEmbedding (hc.inv_mul_mul σ) where
  embedding := h.embedding.comp (absoluteGaloisGroup.toAlgEquiv σ)
  isConj := h.isConj.comp σ
  embedding_algebraMap x := by
    rw [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes, h.embedding_algebraMap]
  algebraMap_eq := h.algebraMap_eq

theorem comp_embedding (σ : absoluteGaloisGroup K) :
    (h.comp σ).embedding = h.embedding.comp (absoluteGaloisGroup.toAlgEquiv σ) :=
  (rfl)

@[simp]
theorem comp_embedding_apply (σ : absoluteGaloisGroup K) (x : AlgebraicClosure K) :
    (h.comp σ).embedding x = h.embedding (absoluteGaloisGroup.toAlgEquiv σ x) := by
  rw [comp_embedding, RingHom.comp_apply, RingHom.coe_coe]

variable {d : absoluteGaloisGroup K} {hd : IsComplexConjugation w d}

/-- Two embeddings above the same real place differ by a unique automorphism
of the algebraic closure over the ground field. -/
theorem existsUnique_comp (h' : RealPlaceEmbedding hd) :
    ∃! σ : absoluteGaloisGroup K, (h.comp σ).embedding = h'.embedding := by
  have : CharZero K := w.embedding.charZero
  have he : h.embedding.comp (algebraMap K _) = h'.embedding.comp (algebraMap K _) := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, h.embedding_algebraMap, h'.embedding_algebraMap]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (k := K) h.embedding h'.embedding he
  let g := absoluteGaloisGroup.toAlgEquiv.symm σ.symm
  have hg : absoluteGaloisGroup.toAlgEquiv g = σ.symm :=
    MulEquiv.apply_symm_apply _ _
  have e : (h.comp g).embedding = h'.embedding := by
    rw [comp_embedding, hg, hσ]
  refine ⟨g, e, fun τ hτ ↦ ?_⟩
  apply absoluteGaloisGroup.toAlgEquiv.injective
  apply AlgEquiv.ext
  intro x
  apply h.embedding.injective
  simpa only [comp_embedding_apply] using DFunLike.congr_fun (hτ.trans e.symm) x

/-- The change of embedding carries the first complex conjugation to the second. -/
theorem inv_mul_mul_eq_of_comp (h' : RealPlaceEmbedding hd) {σ : absoluteGaloisGroup K}
    (he : (h.comp σ).embedding = h'.embedding) : σ⁻¹ * c * σ = d := by
  have hσ := (h.comp σ).isConj
  rw [he] at hσ
  exact hσ.ext h'.isConj

end RealPlaceEmbedding

end TauCeti.GaloisRep
