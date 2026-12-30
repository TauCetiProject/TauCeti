/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Smooth lifts through injective local diffeomorphisms

An injective local diffeomorphism `f : M → N` is a diffeomorphism onto an open subset of `N`. So a
map `σ` into `N` lifts through `f` wherever its values are in the range of `f`, and the lift is as
smooth as `σ`. For lifts through covering maps, which need not be injective, see
`TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering`.

## Main results

* `IsLocalDiffeomorph.exists_contMDiffOn_lift`: smooth lifts of maps through an injective local
  diffeomorphism.
-/

public section

open Function Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H G H' : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {K : ModelWithCorners 𝕜 E' H'}
  {M N X : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [TopologicalSpace X] [ChartedSpace H' X]
  {n : WithTop ℕ∞} {f : M → N}

/-- **Smooth lifts through an injective local diffeomorphism** `f : M → N`. A map `σ` into `N` which
is `C^n` on a set `U` has a lift through `f` which is `C^n` on the part of `U` where the values of
`σ` are in the range of `f`. -/
theorem IsLocalDiffeomorph.exists_contMDiffOn_lift [Nonempty M] (hf : IsLocalDiffeomorph I J n f)
    (hinj : Injective f) {U : Set X} {σ : X → N} (hσ : ContMDiffOn K J n σ U) :
    ∃ τ : X → M, (∀ x, σ x ∈ range f → f (τ x) = σ x) ∧
      ContMDiffOn K I n τ (U ∩ σ ⁻¹' range f) := by
  have hs := (hf.isLocalDiffeomorphOn univ).contMDiffOn_invFunOn isOpen_univ hinj.injOn
  rw [image_univ] at hs
  exact ⟨invFunOn f univ ∘ σ, fun x hx ↦ invFunOn_eq (by simpa using hx),
    hs.comp (hσ.mono inter_subset_left) inter_subset_right⟩
