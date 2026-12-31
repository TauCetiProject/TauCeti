/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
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

The two embeddings at a complex place can carry different infinitesimal weights
[Buzzard–Gee, arXiv:1009.0785, §3.2]. The type `v.EmbeddingAt` keeps both labels.
Restriction identifies the continuous complex embeddings of the completion with this fibre.

## Main definitions

* `NumberField.InfinitePlace.Completion.extensionEmbeddingOf v σ`: the extension of `σ` to the
  completion `K_v`, when `σ` induces `v`.
* `NumberField.InfinitePlace.EmbeddingAt.completionEquiv` identifies the embeddings inducing
  the place with the continuous embeddings of the completion.

## Main results

* `NumberField.InfinitePlace.Completion.extensionEmbeddingOf_algebraMap`: if `σ` induces `v`, then
  `extensionEmbeddingOf v σ` extends `σ`.
* `NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOf`: it is an isometry.
* `NumberField.InfinitePlace.Completion.eq_extensionEmbeddingOf`: it is the unique continuous ring
  homomorphism `K_v →+* ℂ` extending `σ`.
* `NumberField.InfinitePlace.Completion.extensionEmbeddingOf_algebraMap_completion`: compatibility
  with the maps `K_v → L_w` of an extension `L/K`.
* `NumberField.InfinitePlace.Completion.extensionEmbeddingOf_conjugate`: the extension of the
  conjugate embedding is the conjugate of the extension.
* `NumberField.InfinitePlace.Completion.extensionEmbeddingOf_of_isReal`,
  `NumberField.InfinitePlace.Completion.surjective_extensionEmbeddingOf_of_isComplex`: at a real
  place it is the real embedding of the completion; at a complex place it is surjective.
-/

public section
noncomputable section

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

section Extension

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable {L : Type*} [Field L] [Algebra K L] {w : InfinitePlace L} [w.LiesOver v] {τ : L →+* ℂ}

/-- For `w` above `v`, the extension to `L_w` of an embedding `τ` of `L` restricts on `K_v` to the
extension of the restriction of `τ` to `K`. -/
theorem extensionEmbeddingOf_algebraMap_completion (h : mk τ = w) (x : v.Completion) :
    extensionEmbeddingOf w τ (algebraMap v.Completion w.Completion x) =
      extensionEmbeddingOf v (τ.comp (algebraMap K L)) x := by
  have hv : mk (τ.comp (algebraMap K L)) = v := by
    rw [← comap_mk, h, LiesOver.comap_eq w v]
  rw [← eq_extensionEmbeddingOf hv
    (f := (extensionEmbeddingOf w τ).comp (algebraMap v.Completion w.Completion))
    ((continuous_extensionEmbeddingOf w τ).comp (continuous_algebraMap _ _)) fun y ↦ ?_,
    RingHom.comp_apply]
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K v.Completion w.Completion,
    IsScalarTower.algebraMap_apply K L w.Completion, extensionEmbeddingOf_algebraMap h,
    RingHom.comp_apply]

end Extension

/-- At a complex place every extension `extensionEmbeddingOf v σ` is surjective. -/
theorem surjective_extensionEmbeddingOf_of_isComplex (σ : K →+* ℂ) (hv : v.IsComplex) :
    Function.Surjective (extensionEmbeddingOf v σ) := by
  by_cases h : σ = v.embedding
  · rw [h, extensionEmbeddingOf_embedding]
    exact surjective_extensionEmbedding_of_isComplex hv
  · rw [extensionEmbeddingOf_of_ne v h]
    exact (starRingEnd ℂ).surjective.comp (surjective_extensionEmbedding_of_isComplex hv)

/-- At a real place every extension `extensionEmbeddingOf v σ` is the real embedding of `K_v`. -/
theorem extensionEmbeddingOf_of_isReal (σ : K →+* ℂ) (hv : v.IsReal)
    (x : v.Completion) :
    extensionEmbeddingOf v σ x = extensionEmbeddingOfIsReal hv x := by
  by_cases h : σ = v.embedding
  · rw [h, extensionEmbeddingOf_embedding, extensionEmbeddingOfIsReal_apply]
  · rw [extensionEmbeddingOf_of_ne v h, RingHom.comp_apply, ← extensionEmbeddingOfIsReal_apply hv,
      Complex.conj_ofReal]

/-- The extension of the conjugate of an embedding `σ` inducing `v` is the complex conjugate of
the extension of `σ`. -/
theorem extensionEmbeddingOf_conjugate {σ : K →+* ℂ} (h : mk σ = v) :
    extensionEmbeddingOf v (conjugate σ) = (starRingEnd ℂ).comp (extensionEmbeddingOf v σ) :=
  (eq_extensionEmbeddingOf ((mk_conjugate_eq σ).trans h)
    (Complex.continuous_conj.comp (continuous_extensionEmbeddingOf v σ))
    fun x ↦ by simp [extensionEmbeddingOf_algebraMap h, conjugate_coe_eq]).symm

end NumberField.InfinitePlace.Completion

namespace NumberField.InfinitePlace

open Completion

variable {K : Type*} [Field K] (w : InfinitePlace K)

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

/-- Each extension is obtained by a continuous real algebra automorphism of the target. -/
theorem extensionEmbeddingOf_apply (x : w.Completion) :
    extensionEmbeddingOf w σ.val x = σ.continuousAlgEquiv (extensionEmbedding w x) := by
  by_cases h : σ.val = w.embedding
  · rw [σ.continuousAlgEquiv_of_eq h, ContinuousAlgEquiv.refl_apply, h,
      extensionEmbeddingOf_embedding]
  · rw [σ.continuousAlgEquiv_of_ne h, extensionEmbeddingOf_of_ne w h, RingHom.comp_apply,
      Complex.conjCAE_apply]

variable (w) in
/-- Embeddings inducing a place correspond to continuous embeddings of its completion. -/
def completionEquiv : w.EmbeddingAt ≃ {f : w.Completion →+* ℂ // Continuous f} where
  toFun σ := ⟨extensionEmbeddingOf w σ.val, continuous_extensionEmbeddingOf w σ.val⟩
  invFun f := ⟨f.val.comp (algebraMap K w.Completion),
    mk_comp_algebraMap w f.property⟩
  left_inv σ := Subtype.ext (RingHom.ext (extensionEmbeddingOf_algebraMap σ.property))
  right_inv f :=
    Subtype.ext (eq_extensionEmbeddingOf (mk_comp_algebraMap w f.property) f.property
      fun x ↦ (RingHom.comp_apply _ _ x).symm).symm

@[simp] theorem completionEquiv_apply (σ : w.EmbeddingAt) :
    (completionEquiv w σ).val = extensionEmbeddingOf w σ.val := (rfl)

@[simp] theorem completionEquiv_symm_apply (f : {f : w.Completion →+* ℂ // Continuous f}) :
    ((completionEquiv w).symm f).val = f.val.comp (algebraMap K w.Completion) := (rfl)

end EmbeddingAt

end NumberField.InfinitePlace
