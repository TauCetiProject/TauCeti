/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ComplexConjugation
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Embedding

/-!
# Embeddings over a real place with a prescribed complex conjugation

At a real place, the same embedding of the ground field is needed to
base change an algebraic group to ℝ and to identify its real points
with its points over the completion. On the algebraic closure we also
record which element of the absolute Galois group acts by conjugation.

A label exists exactly when the given real algebra structure is the
one specified by the place. Precomposition by a Galois automorphism
changes the complex conjugation and keeps the identification of
the completion fixed. Every pair of labels for this place is related
by a unique such change of embedding.
-/

public noncomputable section

open Field NumberField InfinitePlace InfinitePlace.Completion

namespace TauCeti.GaloisRep

variable {K : Type*} [Field K] {w : InfinitePlace K} {c : absoluteGaloisGroup K}
  {hc : IsComplexConjugation w c}

/-- An extension to the algebraic closure of the real embedding at `w`, with
the given element of the absolute Galois group acting by complex conjugation. -/
@[ext]
structure RealLabel [Algebra K ℝ] (hc : IsComplexConjugation w c) where
  /-- The embedding of the algebraic closure. -/
  extendsTo : AlgebraicClosure K →+* ℂ
  /-- This embedding carries the specified element to complex conjugation. -/
  conjugation : ComplexEmbedding.IsConj extendsTo c
  /-- Its restriction to the ground field is the given real algebra structure. -/
  restricts : ∀ x, extendsTo (algebraMap K (AlgebraicClosure K) x) = (algebraMap K ℝ x : ℂ)
  /-- The given algebra structure belongs to the specified real place. -/
  canonical : algebraMap K ℝ = embedding_of_isReal hc.isReal

namespace RealLabel

variable [Algebra K ℝ] (h : RealLabel hc)

/-- The real place determines the algebra structure for which labels exist. -/
theorem nonempty_iff :
    Nonempty (RealLabel hc) ↔ algebraMap K ℝ = embedding_of_isReal hc.isReal := by
  refine ⟨fun ⟨l⟩ ↦ l.canonical, fun he ↦ ?_⟩
  obtain ⟨ι, hw, hι⟩ := isComplexConjugation_iff.mp hc
  refine ⟨ι, hι, fun x ↦ ?_, he⟩
  rw [he, embedding_of_isReal_apply, ← hw, embedding_mk_eq_of_isReal hι.isReal_comp,
    RingHom.comp_apply]

omit [Algebra K ℝ] in
/-- Use the algebra structure given by the real place. -/
theorem nonempty (hc : IsComplexConjugation w c) :
    letI := (embedding_of_isReal hc.isReal).toAlgebra
    Nonempty (RealLabel hc) := by
  let := (embedding_of_isReal hc.isReal).toAlgebra
  exact nonempty_iff.mpr rfl

/-- The real field and the completion as topological algebras over the same ground field. -/
def fromReal : ℝ ≃A[K] w.Completion where
  __ := AlgEquiv.ofCommutes (R := K) (ringEquivRealOfIsReal hc.isReal).symm fun x ↦ by
    apply (ringEquivRealOfIsReal hc.isReal).injective
    rw [RingEquiv.apply_symm_apply, h.canonical]
    apply Complex.ofReal_injective
    rw [embedding_of_isReal_apply, ringEquivRealOfIsReal_apply,
      extensionEmbeddingOfIsReal_apply, ← extensionEmbeddingOf_embedding,
      extensionEmbeddingOf_algebraMap (mk_embedding w)]
  continuous_toFun := (isometryEquivRealOfIsReal hc.isReal).symm.continuous
  continuous_invFun := (isometryEquivRealOfIsReal hc.isReal).continuous

@[simp]
theorem fromReal_apply (x : ℝ) : h.fromReal x = ofReal w x := by
  rw [eq_ofReal_iff, ← extensionEmbeddingOfIsReal_apply hc.isReal,
    ← ringEquivRealOfIsReal_apply]
  exact congrArg Complex.ofReal ((ringEquivRealOfIsReal hc.isReal).apply_symm_apply x)

@[simp]
theorem fromReal_symm_apply (x : w.Completion) :
    h.fromReal.symm x = extensionEmbeddingOfIsReal hc.isReal x := by
  rw [ContinuousAlgEquiv.symm_apply_eq, fromReal_apply, eq_ofReal_iff,
    extensionEmbeddingOfIsReal_apply]

/-- Precompose the extension by a Galois automorphism over the ground field. -/
def comp (σ : absoluteGaloisGroup K) : RealLabel (hc.inv_mul_mul σ) where
  extendsTo := h.extendsTo.comp σ.toRingEquiv.toRingHom
  conjugation := h.conjugation.comp σ
  restricts x := by
    rw [RingHom.comp_apply]
    exact (congrArg h.extendsTo (AlgEquiv.commutes σ x)).trans (h.restricts x)
  canonical := h.canonical

@[simp]
theorem comp_extendsTo (σ : absoluteGaloisGroup K) (x : AlgebraicClosure K) :
    (h.comp σ).extendsTo x = h.extendsTo (σ.toRingEquiv x) := by
  rw [comp]
  exact RingHom.comp_apply _ _ x

variable {d : absoluteGaloisGroup K} {hd : IsComplexConjugation w d}

/-- The identification with the completion depends only on the real place. -/
theorem fromReal_eq (h' : RealLabel hd) : h.fromReal = h'.fromReal :=
  ContinuousAlgEquiv.ext <| funext fun _ ↦ by simp

@[simp]
theorem comp_fromReal (σ : absoluteGaloisGroup K) :
    (h.comp σ).fromReal = h.fromReal :=
  (h.comp σ).fromReal_eq h

/-- Any two labels differ by a unique automorphism of the algebraic closure
over the ground field. -/
theorem existsUnique_comp (h' : RealLabel hd) :
    ∃! σ : absoluteGaloisGroup K, (h.comp σ).extendsTo = h'.extendsTo := by
  have : CharZero K := w.embedding.charZero
  have he : h.extendsTo.comp (algebraMap K _) = h'.extendsTo.comp (algebraMap K _) :=
    RingHom.ext fun x ↦ (h.restricts x).trans (h'.restricts x).symm
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (k := K) h.extendsTo h'.extendsTo he
  have e : (h.comp σ.symm).extendsTo = h'.extendsTo := hσ
  refine ⟨σ.symm, e, fun τ hτ ↦ ?_⟩
  apply AlgEquiv.ext
  intro x
  exact h.extendsTo.injective (DFunLike.congr_fun (hτ.trans e.symm) x)

/-- The change of embedding carries the first complex conjugation to the second. -/
theorem inv_mul_mul_eq_of_comp (h' : RealLabel hd) {σ : absoluteGaloisGroup K}
    (he : (h.comp σ).extendsTo = h'.extendsTo) : σ⁻¹ * c * σ = d := by
  have hσ := (h.comp σ).conjugation
  rw [he] at hσ
  exact hσ.ext h'.conjugation

end RealLabel

end TauCeti.GaloisRep
