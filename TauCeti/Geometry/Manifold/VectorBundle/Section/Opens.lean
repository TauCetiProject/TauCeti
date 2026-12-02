/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Regularity of sections over an open set

A section `s : (x : U) → V x` of a fibre bundle `V` over an open set `U` of a manifold `M` is
`C^n` at a point of `U` exactly when any section `σ` of `V` over all of `M` that agrees with `s` on
`U` is `C^n` there (`TauCeti.contMDiffAt_mk_subtype_iff`), since `U` is an open submanifold. This
reads regularity of sections over open sets, for instance the sections of a sheaf, from lemmas
about sections over the whole base, applied to an extension of `s` such as its extension by zero.
-/

public section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- A section over an open set is `C^n` at a point exactly when any section of the whole bundle
that agrees with it on the open set is `C^n` there. -/
theorem contMDiffAt_mk_subtype_iff {U : Opens M} (s : (x : U) → V x) (σ : ∀ x, V x)
    (hσ : ∀ x : U, σ x = s x) (x : U) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y : U ↦ TotalSpace.mk' F (y : M) (s y)) x ↔
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) x := by
  have : (fun y : U ↦ TotalSpace.mk' F (y : M) (s y)) =
      fun y : U ↦ TotalSpace.mk' F (y : M) (σ y) :=
    funext fun y ↦ by rw [hσ]
  rw [this]
  exact contMDiffAt_subtype_iff (f := fun y ↦ TotalSpace.mk' F y (σ y))

end TauCeti
