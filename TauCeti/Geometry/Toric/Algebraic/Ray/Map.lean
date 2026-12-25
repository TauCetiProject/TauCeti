/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Face.Map
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic

/-!
# Mapping rays along linear face embeddings

An injective linear map onto a face induces an embedding of rays by restricting
the face order isomorphism to faces of dimension one.
-/

public section

namespace PointedCone.IsFaceOf

open TauCeti.Toric

variable {V V' V'' : Type*} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V'']
  [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'} {υ : PointedCone ℝ V''}
  {F : V →ₗ[ℝ] V'} {G : V' →ₗ[ℝ] V''}

/-- An injective linear map onto a face embeds the rays of the source into the target. -/
noncomputable def rayEmbedding (h : (σ.map F).IsFaceOf τ) (hf : Function.Injective F) :
    ToricRay σ ↪ ToricRay τ :=
  ((h.faceOrderIso hf).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)).subtypeMap
    fun {ρ} hρ ↦ (h.finrank_span_faceOrderIso hf ρ).trans hρ

@[simp]
theorem toPointedCone_rayEmbedding (h : (σ.map F).IsFaceOf τ) (hf : Function.Injective F)
    (ρ : ToricRay σ) : (h.rayEmbedding hf ρ).toPointedCone = ρ.toPointedCone.map F :=
  h.toPointedCone_faceOrderIso hf _

@[simp]
theorem mem_rayEmbedding (h : (σ.map F).IsFaceOf τ) (hf : Function.Injective F)
    (ρ : ToricRay σ) {y : V'} :
    y ∈ h.rayEmbedding hf ρ ↔ ∃ x ∈ ρ, F x = y :=
  h.mem_faceOrderIso hf ρ.val

/-- The image rays are precisely the rays lying in the image face. -/
@[simp]
theorem range_rayEmbedding (h : (σ.map F).IsFaceOf τ) (hf : Function.Injective F) :
    Set.range (h.rayEmbedding hf) =
      {ρ : ToricRay τ | ρ.toPointedCone ≤ σ.map F} := by
  let e := h.faceOrderIso hf
  ext ρ
  constructor
  · rintro ⟨ν, rfl⟩
    simp only [Set.mem_ofPred_eq, toPointedCone_rayEmbedding]
    exact (ν.val.isFaceOf.map F hf).le
  · intro hρ
    obtain ⟨ν, hν⟩ := e.surjective ⟨ρ.val, PointedCone.Face.toPointedCone_le_toPointedCone.mp hρ⟩
    have hdim := h.finrank_span_faceOrderIso hf ν
    rw [hν] at hdim
    refine ⟨⟨ν, hdim.symm.trans ρ.property⟩, ToricRay.toPointedCone_injective ?_⟩
    rw [toPointedCone_rayEmbedding, ← h.toPointedCone_faceOrderIso hf ν, hν]

/-- Equal linear maps induce equal ray embeddings, independently of the witnesses. -/
theorem rayEmbedding_congr {F' : V →ₗ[ℝ] V'} (e : F = F')
    {h : (σ.map F).IsFaceOf τ} {h' : (σ.map F').IsFaceOf τ}
    {hf : Function.Injective F} {hf' : Function.Injective F'} :
    h.rayEmbedding hf = h'.rayEmbedding hf' := by
  subst F'
  rfl

/-- The identity fixes every ray. -/
@[simp]
theorem rayEmbedding_id (h : (σ.map LinearMap.id).IsFaceOf σ) :
    h.rayEmbedding Function.injective_id = Function.Embedding.refl (ToricRay σ) := by
  apply Function.Embedding.ext
  intro ρ
  apply ToricRay.toPointedCone_injective
  simp

/-- Ray transport respects composition through an intermediate face. -/
theorem rayEmbedding_comp (hg : (τ.map G).IsFaceOf υ) (hf : (σ.map F).IsFaceOf τ)
    (hG : Function.Injective G) (hF : Function.Injective F) :
    (hg.map_comp hf hG).rayEmbedding (hG.comp hF) =
      (hf.rayEmbedding hF).trans (hg.rayEmbedding hG) := by
  apply Function.Embedding.ext
  intro ρ
  apply ToricRay.toPointedCone_injective
  simp [PointedCone.map_map]

end PointedCone.IsFaceOf
