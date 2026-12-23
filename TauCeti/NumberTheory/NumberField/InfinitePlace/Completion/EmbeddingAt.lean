/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Embedding
import Mathlib.Data.Set.Card
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The embeddings belonging to an infinite place

An infinite place remembers an embedding only up to complex conjugation. The
infinitesimal weights at a complex place are indexed by the two embeddings,
which can carry different weights [Buzzard–Gee, arXiv:1009.0785, §3.2].

Restriction identifies the continuous complex embeddings of the completion at
`w` with the embeddings of the ground field inducing `w`. On the completion each
is the distinguished embedding followed by the identity or complex conjugation.
-/

public section

noncomputable section

namespace NumberField.InfinitePlace

open Completion

variable {K : Type*} [Field K] (w : InfinitePlace K)

/-- The complex embeddings inducing a given infinite place. -/
abbrev EmbeddingAt := {σ : K →+* ℂ // mk σ = w}

/-- One embedding for a real place and two for a complex place. -/
theorem natCard_embeddingAt : Nat.card w.EmbeddingAt = w.mult := by
  change Nat.card ↥{σ : K →+* ℂ | mk σ = w} = w.mult
  rw [Nat.card_coe_set_eq, setOf_mk_eq]
  rcases w.isReal_or_isComplex with hw | hw
  · rw [conjugate_embedding_eq_of_isReal hw, Set.pair_eq_singleton, Set.ncard_singleton,
      hw.mult_eq_one]
  · rw [Set.ncard_pair fun h ↦ isComplex_iff.mp hw (ComplexEmbedding.isReal_iff.mpr h.symm),
      hw.mult_eq_two]

/-- Every continuous complex embedding of an archimedean completion preserves the norm. -/
theorem Completion.isometry_of_continuous {f : w.Completion →+* ℂ} (hf : Continuous f) :
    Isometry f := by
  rcases w.isReal_or_isComplex with hw | hw
  · let e := ringEquivRealOfIsReal hw
    have h : f.comp e.symm.toRingHom = Complex.ofRealHom :=
      Complex.ringHom_eq_ofReal_of_continuous
        (hf.comp (isometryEquivRealOfIsReal hw).symm.continuous)
    have he : f = Complex.ofRealHom.comp e.toRingHom := by
      ext x : 1
      simpa [RingHom.comp_apply] using DFunLike.congr_fun h (e x)
    rw [he]
    exact Complex.isometry_ofReal.comp (isometry_extensionEmbeddingOfIsReal hw)
  · let e := ringEquivComplexOfIsComplex hw
    have h : Continuous (f.comp e.symm.toRingHom) :=
      hf.comp (isometryEquivComplexOfIsComplex hw).symm.continuous
    have he : Isometry (f.comp e.symm.toRingHom) := by
      rcases Complex.ringHom_eq_id_or_conj_of_continuous h with he | he
      · rw [he]
        exact isometry_id
      · rw [he]
        exact Complex.isometry_conj
    have hcomp : (f.comp e.symm.toRingHom).comp e.toRingHom = f := by
      ext x : 1
      simp
    rw [← hcomp]
    exact he.comp (isometry_extensionEmbedding w)

/-- Restricting a continuous complex embedding to the ground field induces this place. -/
theorem Completion.mk_comp_algebraMap {f : w.Completion →+* ℂ} (hf : Continuous f) :
    mk (f.comp (algebraMap K w.Completion)) = w := by
  apply InfinitePlace.ext
  intro a
  rw [InfinitePlace.apply, RingHom.comp_apply,
    (isometry_of_continuous w hf).norm_map_of_map_zero (map_zero f), Completion.norm_algebraMap]

namespace EmbeddingAt

variable {w} (σ : w.EmbeddingAt)

/-- The label corresponding to the conjugate embedding. -/
def conjugate : w.EmbeddingAt :=
  ⟨ComplexEmbedding.conjugate σ.val, (mk_conjugate_eq _).trans σ.property⟩

@[simp] theorem conjugate_val : σ.conjugate.val = ComplexEmbedding.conjugate σ.val := (rfl)

@[simp] theorem conjugate_conjugate : σ.conjugate.conjugate = σ := by
  apply Subtype.ext
  rw [conjugate_val, conjugate_val]
  exact star_star _

@[simp] theorem conjugate_eq_self_iff : σ.conjugate = σ ↔ w.IsReal := by
  have h := isReal_mk_iff (φ := σ.val)
  rw [σ.property, ComplexEmbedding.isReal_iff] at h
  rw [Subtype.ext_iff, conjugate_val, h]

/-- Whether to conjugate the chosen embedding to obtain the given one.
At a real place take the identity. -/
def change : ℂ ≃A[ℝ] ℂ := open Classical in
  if σ.val = w.embedding then ContinuousAlgEquiv.refl ℝ ℂ else Complex.conjCAE

/-- Each extension is obtained by a continuous real algebra automorphism of the target. -/
theorem extensionEmbeddingOf_apply (x : w.Completion) :
    extensionEmbeddingOf w σ.val x = σ.change (extensionEmbedding w x) := by
  rw [change]
  split
  · rename_i h
    rw [h, extensionEmbeddingOf_embedding]
    rfl
  · rename_i h
    rw [extensionEmbeddingOf_of_ne w h]
    rfl

variable (w) in
/-- Embeddings inducing a place correspond to continuous embeddings of its completion. -/
def completionEquiv : w.EmbeddingAt ≃ {f : w.Completion →+* ℂ // Continuous f} where
  toFun σ := ⟨extensionEmbeddingOf w σ.val, continuous_extensionEmbeddingOf w σ.val⟩
  invFun f := ⟨f.val.comp (algebraMap K w.Completion),
    mk_comp_algebraMap w f.property⟩
  left_inv σ := Subtype.ext (RingHom.ext (extensionEmbeddingOf_algebraMap σ.property))
  right_inv f :=
    Subtype.ext (eq_extensionEmbeddingOf (mk_comp_algebraMap w f.property) f.property
      fun _ ↦ rfl).symm

@[simp] theorem completionEquiv_apply (σ : w.EmbeddingAt) :
    (completionEquiv w σ).val = extensionEmbeddingOf w σ.val := (rfl)

@[simp] theorem completionEquiv_symm_apply (f : {f : w.Completion →+* ℂ // Continuous f}) :
    ((completionEquiv w).symm f).val = f.val.comp (algebraMap K w.Completion) := (rfl)

end EmbeddingAt

end NumberField.InfinitePlace
