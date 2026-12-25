/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Pulling back and transporting inner-product cores

A positive-definite Hermitian form over an `RCLike` field pulls back along any injective linear
map (`InnerProductSpace.Core.comap`); this covers restriction to a subspace. As a special case it
can be transported along an arbitrary linear equivalence (`InnerProductSpace.Core.transport`),
which is not required to be unitary with respect to the source form.

An inner-product core invariant under a function stays invariant under the semiconjugate
function after pullback or transport (`InnerProductSpace.Core.comap_invariant` and
`InnerProductSpace.Core.transport_invariant`).

The constructions use Mathlib's `NormedAddCommGroup.induced` and `InnerProductSpace.induced`.
-/

public section

namespace InnerProductSpace.Core

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- Pull back a positive-definite Hermitian form along an injective linear map. -/
@[instance_reducible]
noncomputable def comap (H : InnerProductSpace.Core 𝕜 V) (f : W →ₗ[𝕜] V)
    (hf : Function.Injective f) : InnerProductSpace.Core 𝕜 W :=
  letI := H.toNormedAddCommGroup
  letI : InnerProductSpace 𝕜 V := .ofCore H.toCore
  letI := NormedAddCommGroup.induced W V f hf
  letI : InnerProductSpace 𝕜 W := .induced f
  InnerProductSpace.toCore

@[simp]
theorem comap_inner (H : InnerProductSpace.Core 𝕜 V) (f : W →ₗ[𝕜] V)
    (hf : Function.Injective f) (x y : W) :
    (H.comap f hf).inner x y = H.inner (f x) (f y) :=
  (rfl)

/-- Transport a positive-definite Hermitian form along a linear equivalence: the pullback along
its inverse. -/
@[instance_reducible]
noncomputable def transport (H : InnerProductSpace.Core 𝕜 V) (P : V ≃ₗ[𝕜] W) :
    InnerProductSpace.Core 𝕜 W :=
  H.comap P.symm.toLinearMap P.symm.injective

/-- The transported inner product is the original one evaluated along `P.symm`. -/
@[simp high]
theorem transport_inner (H : InnerProductSpace.Core 𝕜 V) (P : V ≃ₗ[𝕜] W) (x y : W) :
    (H.transport P).inner x y = H.inner (P.symm x) (P.symm y) :=
  (rfl)

/-- If an injective linear map `f` semiconjugates the function `B` to the function `A` and `H` is
invariant under `A`, then the pullback of `H` along `f` is invariant under `B`. -/
theorem comap_invariant (H : InnerProductSpace.Core 𝕜 V) (f : W →ₗ[𝕜] V)
    (hf : Function.Injective f) (A : V → V) (B : W → W)
    (hf' : Function.Semiconj f B A) (hH : ∀ v₁ v₂, H.inner (A v₁) (A v₂) = H.inner v₁ v₂)
    (w₁ w₂ : W) :
    (H.comap f hf).inner (B w₁) (B w₂) = (H.comap f hf).inner w₁ w₂ := by
  rw [comap_inner, comap_inner, hf' w₁, hf' w₂]
  exact hH (f w₁) (f w₂)

/-- If a linear equivalence `P` semiconjugates the functions `A` and `B` and `H` is invariant
under `A`, then the inner-product core transported along `P` is invariant under `B`. -/
theorem transport_invariant (H : InnerProductSpace.Core 𝕜 V) (P : V ≃ₗ[𝕜] W)
    (A : V → V) (B : W → W) (hP : Function.Semiconj P A B)
    (hH : ∀ v₁ v₂, H.inner (A v₁) (A v₂) = H.inner v₁ v₂) (w₁ w₂ : W) :
    (H.transport P).inner (B w₁) (B w₂) = (H.transport P).inner w₁ w₂ := by
  simpa only [comap_inner, transport_inner, LinearEquiv.coe_toLinearMap] using
    H.comap_invariant P.symm.toLinearMap P.symm.injective A B
      (hP.inverse_left P.symm_apply_apply P.apply_symm_apply) hH w₁ w₂

end InnerProductSpace.Core
