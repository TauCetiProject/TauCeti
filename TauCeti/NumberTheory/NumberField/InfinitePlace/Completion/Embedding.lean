/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# Extending a complex embedding to an archimedean completion

An infinite place `v` of a field `K` is induced by one complex embedding when it is real and by a
pair of complex conjugate embeddings when it is complex. Mathlib extends the distinguished
embedding `v.embedding` to the completion `K_v`
(`NumberField.InfinitePlace.Completion.extensionEmbedding`). This file extends every complex
embedding `σ` inducing `v`: the extension is `extensionEmbedding v` when `σ = v.embedding` and its
complex conjugate otherwise. It is the unique continuous extension of `σ` to `K_v`.

An algebraic representation of the archimedean group `∏_v SL₂(K_v)` lets the completion at a
complex place act on `ℂ²` through both of its embeddings, one factor through each; the extension
of `σ` is the map through which the factor indexed by `σ` sees `K_v`.

## Main definitions

* `NumberField.InfinitePlace.Completion.extensionEmbeddingOf v σ`: the extension of `σ` to the
  completion `K_v`, when `σ` induces `v`.

## Main results

* `NumberField.InfinitePlace.Completion.extensionEmbeddingOf_algebraMap`: if `σ` induces `v`, then
  `extensionEmbeddingOf v σ` extends `σ`.
* `NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOf`: it is an isometry.
* `NumberField.InfinitePlace.Completion.eq_extensionEmbeddingOf`: it is the unique continuous ring
  homomorphism `K_v →+* ℂ` extending `σ`.
* `NumberField.InfinitePlace.Completion.extensionEmbeddingOf_conjugate`: the extension of the
  conjugate embedding is the conjugate of the extension.
* `NumberField.InfinitePlace.eq_embedding_of_isReal`: a real place is induced by its embedding
  alone.
-/

public section
noncomputable section

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K]

/-- At a real place `v`, the distinguished embedding `v.embedding` is the only complex embedding
inducing `v`. -/
theorem eq_embedding_of_isReal {v : InfinitePlace K} (hv : v.IsReal) {σ : K →+* ℂ}
    (h : mk σ = v) : σ = v.embedding := by
  have hσ : ComplexEmbedding.IsReal σ := isReal_mk_iff.1 (h ▸ hv)
  rcases mk_eq_iff.1 (h.trans (mk_embedding v).symm) with h' | h'
  · exact h'
  · rwa [ComplexEmbedding.isReal_iff.1 hσ] at h'

/-- At a real place `v`, at most one complex embedding induces `v`. -/
theorem subsingleton_of_isReal {v : InfinitePlace K} (hv : v.IsReal) :
    Subsingleton {σ : K →+* ℂ // mk σ = v} :=
  ⟨fun σ τ ↦ Subtype.ext <| (eq_embedding_of_isReal hv σ.property).trans
    (eq_embedding_of_isReal hv τ.property).symm⟩

end NumberField.InfinitePlace

namespace NumberField.InfinitePlace.Completion

open NumberField NumberField.ComplexEmbedding
open scoped ComplexConjugate

variable {K : Type*} [Field K] (v : InfinitePlace K)

open scoped Classical in
/-- The extension to the completion `K_v` of a complex embedding `σ` of `K` inducing the place
`v`: Mathlib's extension `extensionEmbedding v` of `v.embedding` when `σ = v.embedding`, and its
complex conjugate otherwise. When `σ` induces `v` it extends `σ`
(`NumberField.InfinitePlace.Completion.extensionEmbeddingOf_algebraMap`); otherwise its value is
not meaningful. -/
def extensionEmbeddingOf (σ : K →+* ℂ) : v.Completion →+* ℂ :=
  if σ = v.embedding then extensionEmbedding v else (starRingEnd ℂ).comp (extensionEmbedding v)

/-- The extension of the distinguished embedding `v.embedding` is Mathlib's
`extensionEmbedding v`. -/
@[simp]
theorem extensionEmbeddingOf_embedding :
    extensionEmbeddingOf v v.embedding = extensionEmbedding v :=
  ite_eq_left rfl

/-- The extension of an embedding other than `v.embedding` is the complex conjugate of
`extensionEmbedding v`. -/
theorem extensionEmbeddingOf_of_ne {σ : K →+* ℂ} (h : σ ≠ v.embedding) :
    extensionEmbeddingOf v σ = (starRingEnd ℂ).comp (extensionEmbedding v) :=
  ite_eq_right h

/-- The extension of an embedding is an isometry: `extensionEmbedding v` is one, and so is its
complex conjugate. -/
theorem isometry_extensionEmbeddingOf (σ : K →+* ℂ) : Isometry (extensionEmbeddingOf v σ) := by
  by_cases h : σ = v.embedding
  · rw [h, extensionEmbeddingOf_embedding]
    exact isometry_extensionEmbedding v
  · rw [extensionEmbeddingOf_of_ne v h]
    exact Complex.isometry_conj.comp (isometry_extensionEmbedding v)

/-- The extension of an embedding preserves the norm. -/
@[simp]
theorem norm_extensionEmbeddingOf (σ : K →+* ℂ) (z : v.Completion) :
    ‖extensionEmbeddingOf v σ z‖ = ‖z‖ := by
  simpa using (isometry_extensionEmbeddingOf v σ).norm_map_of_map_zero (map_zero _) z

/-- The extension of an embedding is continuous. -/
@[fun_prop, continuity]
theorem continuous_extensionEmbeddingOf (σ : K →+* ℂ) :
    Continuous (extensionEmbeddingOf v σ) :=
  (isometry_extensionEmbeddingOf v σ).continuous

variable {v}

/-- **`extensionEmbeddingOf v σ` extends `σ`**: on the image of `K` in `K_v` it is `σ`, for every
complex embedding `σ` inducing `v`. -/
@[simp]
theorem extensionEmbeddingOf_algebraMap {σ : K →+* ℂ} (h : mk σ = v) (x : K) :
    extensionEmbeddingOf v σ (algebraMap K v.Completion x) = σ x := by
  rw [algebraMap_apply_eq_coe]
  by_cases hσ : σ = v.embedding
  · subst hσ
    simp
  · -- an embedding inducing `v` other than `v.embedding` is its conjugate
    have hc : conjugate v.embedding = σ :=
      (mk_eq_iff.1 ((mk_embedding v).trans h.symm)).resolve_left (Ne.symm hσ)
    rw [extensionEmbeddingOf_of_ne v hσ, ← hc]
    simp [conjugate_coe_eq]

/-- **Uniqueness of the extension**: a continuous ring homomorphism `K_v →+* ℂ` extending an
embedding `σ` inducing `v` is `extensionEmbeddingOf v σ`, since `K` is dense in `K_v`. -/
theorem eq_extensionEmbeddingOf {σ : K →+* ℂ} (h : mk σ = v) {f : v.Completion →+* ℂ}
    (hf : Continuous f) (hfσ : ∀ x : K, f (algebraMap K v.Completion x) = σ x) :
    f = extensionEmbeddingOf v σ :=
  DFunLike.coe_injective <| funext_of_continuous hf (continuous_extensionEmbeddingOf v σ)
    fun x ↦ by rw [hfσ, extensionEmbeddingOf_algebraMap h]

/-- The extension of the conjugate of an embedding `σ` inducing `v` is the complex conjugate of
the extension of `σ`. -/
theorem extensionEmbeddingOf_conjugate {σ : K →+* ℂ} (h : mk σ = v) :
    extensionEmbeddingOf v (conjugate σ) = (starRingEnd ℂ).comp (extensionEmbeddingOf v σ) :=
  (eq_extensionEmbeddingOf ((mk_conjugate_eq σ).trans h)
    (Complex.continuous_conj.comp (continuous_extensionEmbeddingOf v σ))
    fun x ↦ by simp [extensionEmbeddingOf_algebraMap h, conjugate_coe_eq]).symm

end NumberField.InfinitePlace.Completion
