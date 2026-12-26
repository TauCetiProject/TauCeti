/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth maps into the model space of a model with corners

A model with corners `I` embeds its model space `H` in the model vector space `E`. A map into `H`
is `C^n` exactly when its composition with this embedding is `C^n` as a map into `E`. For instance,
a map into a Euclidean half-space is `C^n` when it is `C^n` as a map into the ambient space.

## Main results

* `ModelWithCorners.comp_contMDiff_iff`: `I ∘ f` is `C^n` if and only if `f` is.
-/

public section

open Set
open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {n : ℕ∞ω}

/-- A map into the model space of `I` is `C^n` if and only if its composition with `I` is `C^n` as
a map into the model vector space. -/
theorem ModelWithCorners.comp_contMDiff_iff {f : M → H} :
    ContMDiff J 𝓘(𝕜, E) n (I ∘ f) ↔ ContMDiff J I n f :=
  ⟨fun hf ↦ (I.contMDiffOn_symm.comp_contMDiff hf fun x ↦ mem_range_self (f x)).congr fun x ↦
    (I.left_inv (f x)).symm, fun hf ↦ I.contMDiff.comp hf⟩
