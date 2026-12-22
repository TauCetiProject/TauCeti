/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Character
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Automatic holomorphy of algebra homomorphisms between rings of holomorphic functions

Let `X` and `Y` be complex manifolds and `φ : 𝒪_Y(Y) →ₐ[ℂ] 𝒪_X(X)` a unital `ℂ`-algebra
homomorphism between their rings of global holomorphic functions. No continuity of `φ` is assumed,
and no topology on the rings is used.

For every `x : X` the composite of `φ` with evaluation at `x` is a character of `𝒪_Y(Y)`. If every
character of `𝒪_Y(Y)` is evaluation at a point, choosing such a point for each `x` gives a map
`f : X → Y` with `φ s = s ∘ f` for every `s`
(`exists_forall_apply_eq_of_surjective_evalTopAlgHom`). If moreover `Y` admits a holomorphic
embedding `G : Y → F` into a finite-dimensional complex normed space, then `f` is holomorphic: each
coordinate of `G ∘ f` is `φ` applied to the corresponding coordinate of `G`, hence holomorphic, and
a map into an embedded manifold is holomorphic as soon as its composite with the embedding is.
Since the coordinates of `G` separate the points of `Y`, the map `f` is unique. This is
`existsUnique_contMDiff_eq_precompTop_of_isSmoothEmbedding`: **`φ` is the pullback
`precompTop I X f hf` along a unique holomorphic map `f : X → Y`.**

For a Stein manifold `Y` the two hypotheses are the character theorem and the existence of a proper
holomorphic embedding into some `ℂ^N`, so this is the reduction of automatic holomorphy for Stein
targets to those two results. The source `X` is arbitrary: it need not be Stein, nor Hausdorff.

Both hypotheses hold for a finite-dimensional complex normed space `F`, by the character theorem
`evalTopAlgHom_surjective` and the identity embedding. Hence every unital `ℂ`-algebra homomorphism
`𝒪_F(F) →ₐ[ℂ] 𝒪_X(X)` is the pullback along a unique holomorphic map `X → F`
(`existsUnique_contMDiff_eq_precompTop`). Two special cases:

* if `X` is compact, connected and without boundary, the map is constant
  (`existsUnique_eq_precompTop_const_of_compactSpace`), which exhibits a source that is not Stein;
* every `ℂ`-algebra endomorphism of the ring of entire functions on `ℂ` is composition with a
  unique entire function (`existsUnique_differentiable_forall_apply_eq_complex`).

## Main results

* `TauCeti.holomorphicStructureSheaf.exists_forall_apply_eq_of_surjective_evalTopAlgHom`: if every
  character of `𝒪_Y(Y)` is a point evaluation, every `ℂ`-algebra homomorphism `𝒪_Y(Y) → 𝒪_X(X)` is
  composition with a map `X → Y`.
* `TauCeti.holomorphicStructureSheaf.existsUnique_contMDiff_eq_precompTop_of_isSmoothEmbedding`:
  automatic holomorphy for a target that embeds holomorphically into a finite-dimensional complex
  normed space and whose characters are point evaluations.
* `TauCeti.holomorphicStructureSheaf.existsUnique_contMDiff_eq_precompTop`: automatic holomorphy
  for a finite-dimensional complex normed space as target.

## References

* Olivier Benoist, *Stein spaces and Stein algebras*, arXiv:2410.05521, Proposition 3.4.
* Hans Grauert and Reinhold Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

section Embedding

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- If every character of the ring `𝒪_Y(Y)` of global holomorphic functions is evaluation at a
point of `Y`, then every unital `ℂ`-algebra homomorphism `φ : 𝒪_Y(Y) →ₐ[ℂ] 𝒪_X(X)` is composition
with a map `f : X → Y` of the underlying sets: `f x` is a point at which the character
`s ↦ φ s x` evaluates. -/
theorem exists_forall_apply_eq_of_surjective_evalTopAlgHom
    (hY : Function.Surjective (evalTopAlgHom J Y))
    (φ : (holomorphicStructureSheaf J Y).obj.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    ∃ f : X → Y, ∀ (s : (holomorphicStructureSheaf J Y).obj.obj (op ⊤)) (x : X),
      φ s ⟨x, trivial⟩ = s ⟨f x, trivial⟩ := by
  choose f hf using fun x ↦ hY ((evalTopAlgHom I X x).comp φ)
  refine ⟨f, fun s x ↦ ?_⟩
  have h := congrArg (fun ψ ↦ ψ s) (hf x)
  rw [AlgHom.comp_apply, evalTopAlgHom_apply, evalTopAlgHom_apply] at h
  exact h.symm

/-- **Automatic holomorphy.** Let `Y` be a complex manifold with a holomorphic embedding
`G : Y → F` into a finite-dimensional complex normed space, and suppose that every character of
`𝒪_Y(Y)` is evaluation at a point of `Y`. Then every unital `ℂ`-algebra homomorphism
`φ : 𝒪_Y(Y) →ₐ[ℂ] 𝒪_X(X)`, for an arbitrary complex manifold `X`, is the pullback along a unique
holomorphic map `f : X → Y`. No continuity of `φ` is assumed. -/
theorem existsUnique_contMDiff_eq_precompTop_of_isSmoothEmbedding {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {G : Y → F}
    (hG : Manifold.IsSmoothEmbedding J 𝓘(ℂ, F) ω G)
    (hY : Function.Surjective (evalTopAlgHom J Y))
    (φ : (holomorphicStructureSheaf J Y).obj.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    ∃! f : X → Y, ∃ hf : ContMDiff I J ω f,
      (φ : (holomorphicStructureSheaf J Y).obj.obj (op ⊤) →+*
        (holomorphicStructureSheaf I X).obj.obj (op ⊤)) = precompTop I X f hf := by
  -- The global holomorphic function `ℓ ∘ G` on `Y`, for a continuous linear functional `ℓ`.
  let coordSec (ℓ : F →L[ℂ] ℂ) : (holomorphicStructureSheaf J Y).obj.obj (op ⊤) :=
    ofContMDiff (fun y : (⊤ : Opens Y) ↦ ℓ (G y.val))
      (ℓ.contMDiff.comp (hG.isImmersion.contMDiff.comp contMDiff_subtypeVal))
  have hcoordSec (ℓ : F →L[ℂ] ℂ) (y : Y) : coordSec ℓ ⟨y, trivial⟩ = ℓ (G y) :=
    ofContMDiff_apply _ _ _
  obtain ⟨f, hf⟩ := exists_forall_apply_eq_of_surjective_evalTopAlgHom I X hY φ
  -- Every coordinate of `G ∘ f` is `φ` applied to a coordinate of `G`, hence holomorphic.
  have hcoord (ℓ : F →L[ℂ] ℂ) : ContMDiff I 𝓘(ℂ) ω fun x ↦ ℓ (G (f x)) := by
    have h : (fun x ↦ ℓ (G (f x))) = fun x : X ↦ φ (coordSec ℓ) ⟨x, trivial⟩ :=
      funext fun x ↦ ((hf (coordSec ℓ) x).trans (hcoordSec ℓ (f x))).symm
    rw [h]
    exact (contMDiff (φ (coordSec ℓ))).comp
      ((TauCeti.ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)
  have hGf : ContMDiff I 𝓘(ℂ, F) ω (G ∘ f) := by
    let b := Module.finBasis ℂ F
    have h : ContMDiff I 𝓘(ℂ, Fin (Module.finrank ℂ F) → ℂ) ω fun x ↦ b.equivFunL (G (f x)) :=
      contMDiff_pi_module_iff.2 fun j ↦
        hcoord ((ContinuousLinearMap.proj j).comp b.equivFunL.toContinuousLinearMap)
    exact (b.equivFunL.symm.toContinuousLinearMap.contMDiff.comp h).congr fun x ↦ by simp
  have hfω : ContMDiff I J ω f := hG.contMDiff_iff_comp.2 hGf
  refine ⟨f, ⟨hfω, RingHom.ext fun s ↦ ext fun x ↦ ?_⟩, fun g ⟨hg, hφg⟩ ↦ funext fun x ↦ ?_⟩
  · exact (hf s x.val).trans (precompTop_apply I X f hfω s x).symm
  · -- The coordinates of `G` separate `g x` from `f x`.
    refine hG.isEmbedding.injective ((SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_)
    have h := congrArg (fun ψ ↦ ψ (coordSec ℓ) ⟨x, trivial⟩) hφg
    rw [RingHom.coe_coe, hf, hcoordSec] at h
    rw [h]
    exact ((precompTop_apply I X g hg (coordSec ℓ) ⟨x, trivial⟩).trans (hcoordSec ℓ (g x))).symm

end Embedding

section NormedSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Automatic holomorphy for normed space targets.** Let `F` be a finite-dimensional complex
normed space and `X` an arbitrary complex manifold. Every unital `ℂ`-algebra homomorphism
`φ : 𝒪_F(F) →ₐ[ℂ] 𝒪_X(X)` is the pullback along a unique holomorphic map `f : X → F`. No continuity
of `φ` is assumed. -/
theorem existsUnique_contMDiff_eq_precompTop
    (φ : (holomorphicStructureSheaf 𝓘(ℂ, F) F).obj.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    ∃! f : X → F, ∃ hf : ContMDiff I 𝓘(ℂ, F) ω f,
      (φ : (holomorphicStructureSheaf 𝓘(ℂ, F) F).obj.obj (op ⊤) →+*
        (holomorphicStructureSheaf I X).obj.obj (op ⊤)) = precompTop I X f hf :=
  existsUnique_contMDiff_eq_precompTop_of_isSmoothEmbedding I X .id evalTopAlgHom_surjective φ

/-- On a nonempty compact connected complex manifold `X` without boundary, every unital
`ℂ`-algebra homomorphism `𝒪_F(F) →ₐ[ℂ] 𝒪_X(X)` from the entire functions on a finite-dimensional
complex normed space `F` is the pullback along a unique constant map. The source `X` is not Stein
unless it is a point, so automatic holomorphy needs no Stein hypothesis on the source. -/
theorem existsUnique_eq_precompTop_const_of_compactSpace [I.Boundaryless] [IsManifold I 1 X]
    [CompactSpace X] [PreconnectedSpace X] [Nonempty X]
    (φ : (holomorphicStructureSheaf 𝓘(ℂ, F) F).obj.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    ∃! a : F, (φ : (holomorphicStructureSheaf 𝓘(ℂ, F) F).obj.obj (op ⊤) →+*
      (holomorphicStructureSheaf I X).obj.obj (op ⊤)) =
        precompTop I X (fun _ ↦ a) contMDiff_const := by
  obtain ⟨f, ⟨hf, hφ⟩, huniq⟩ := existsUnique_contMDiff_eq_precompTop I X φ
  obtain ⟨a, rfl⟩ := (hf.mdifferentiable (by simp)).exists_eq_const_of_compactSpace
  exact ⟨a, hφ, fun b hb ↦
    congrFun (huniq (fun _ ↦ b) ⟨contMDiff_const, hb⟩) (Classical.arbitrary X)⟩

end NormedSpace

/-- Every unital `ℂ`-algebra endomorphism `φ` of the ring of entire functions on `ℂ` is
composition with a unique entire function `g`: `φ s = s ∘ g` for every entire function `s`. -/
theorem existsUnique_differentiable_forall_apply_eq_complex
    (φ : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤)) :
    ∃! g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤)) (z : ℂ),
        φ s ⟨z, trivial⟩ = s ⟨g z, trivial⟩ := by
  obtain ⟨g, ⟨hg, hφ⟩, huniq⟩ := existsUnique_contMDiff_eq_precompTop 𝓘(ℂ) ℂ φ
  refine ⟨g, ⟨(contMDiff_iff_contDiff.1 hg).differentiable (by simp), fun s z ↦ ?_⟩,
    fun g' ⟨hg', hφ'⟩ ↦ huniq g' ⟨contMDiff_iff_contDiff.2 hg'.contDiff, ?_⟩⟩
  · exact (congrArg (fun ψ ↦ ψ s ⟨z, trivial⟩) hφ).trans (precompTop_apply 𝓘(ℂ) ℂ g hg s _)
  · exact RingHom.ext fun s ↦ ext fun z ↦
      (hφ' s z.val).trans (precompTop_apply 𝓘(ℂ) ℂ g' _ s z).symm

end TauCeti.holomorphicStructureSheaf
