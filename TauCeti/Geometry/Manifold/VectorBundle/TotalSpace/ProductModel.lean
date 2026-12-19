/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# The total space of a fibre bundle charted over a product

Mathlib charts the total space of a fibre bundle with model fibre `F`, over a base charted over
`HB`, over the model `ModelProd HB F` (`FiberBundle.chartedSpace`). This type is the product
`HB × F`, but it is not reducibly so, and the charted space structure is not found by instance
search when the product itself is the model. Results stated for manifolds modelled on a product of
normed spaces, with the model with corners `𝓘(𝕜, EB × F)`, need it there.

This file packages the same charts with the product as model
(`FiberBundle.chartedSpaceProd`), as a definition to be installed locally rather than an instance,
and shows that the total space of a `C^n` vector bundle over a `C^n` manifold modelled on `EB` is a
`C^n` manifold modelled on `EB × F` for them (`FiberBundle.isManifold_chartedSpaceProd`), since
`𝓘(𝕜, EB × F) = 𝓘(𝕜, EB).prod 𝓘(𝕜, F)` (`modelWithCornersSelf_prod`).

## Main definitions

* `FiberBundle.chartedSpaceProd`: the charts of the total space with model `HB × F`.

## Main results

* `FiberBundle.isManifold_chartedSpaceProd`: the total space of a `C^n` vector bundle is a `C^n`
  manifold modelled on `EB × F`.
-/

public section

open Bundle
open scoped Manifold

/-- The total space of a fibre bundle with model fibre `F`, over a base charted over `HB`, as a
charted space over the product `HB × F`. Its charts are those of `FiberBundle.chartedSpace`, whose
model `ModelProd HB F` is this product. -/
abbrev FiberBundle.chartedSpaceProd (HB : Type*) [TopologicalSpace HB] {B : Type*}
    [TopologicalSpace B] [ChartedSpace HB B] (F : Type*) [TopologicalSpace F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] :
    ChartedSpace (HB × F) (TotalSpace F E) :=
  FiberBundle.chartedSpace (HB := HB)

/-- The total space of a `C^n` vector bundle over a `C^n` manifold modelled on a normed space `EB`
is a `C^n` manifold modelled on `EB × F` for the charts of `FiberBundle.chartedSpaceProd`. -/
theorem FiberBundle.isManifold_chartedSpaceProd {𝕜 EB F B : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace B] [ChartedSpace EB B] {n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, EB) n B]
    (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)]
    [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
    [ContMDiffVectorBundle n F E 𝓘(𝕜, EB)] :
    letI := FiberBundle.chartedSpaceProd EB F E
    IsManifold 𝓘(𝕜, EB × F) n (TotalSpace F E) := by
  have h : IsManifold (𝓘(𝕜, EB).prod 𝓘(𝕜, F)) n (TotalSpace F E) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
