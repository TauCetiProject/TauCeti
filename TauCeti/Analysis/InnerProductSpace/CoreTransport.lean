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

Both are built from Mathlib's `NormedAddCommGroup.induced` and `InnerProductSpace.induced`.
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

/-- The transported inner product is the original one evaluated along `P.symm`. Not `@[simp]`:
`simp` already reduces this through `comap_inner`. -/
theorem transport_inner (H : InnerProductSpace.Core 𝕜 V) (P : V ≃ₗ[𝕜] W) (x y : W) :
    (H.transport P).inner x y = H.inner (P.symm x) (P.symm y) :=
  (rfl)

end InnerProductSpace.Core
