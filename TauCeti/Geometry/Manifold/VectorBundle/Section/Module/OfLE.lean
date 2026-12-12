/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# Lowering the regularity of sections is injective

For `m ≤ n`, the linear map `ContMDiffSection.ofLE` regards a `Cⁿ` section as a `Cᵐ` section
without changing the underlying function, so it is injective (`ContMDiffSection.ofLE_injective`).

This lemma belongs with `ContMDiffSection.ofLE` in
`TauCeti.Geometry.Manifold.VectorBundle.Section.Module`. It has its own leaf module because that
module has thousands of transitive importers, and all of them would be rebuilt by an edit to it.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- Regarding a `Cⁿ` section as a `Cᵐ` section, for `m ≤ n`, is injective. -/
theorem ofLE_injective {m : ℕ∞ω} (hmn : m ≤ n) :
    Function.Injective (ofLE (I := I) (F := F) (V := V) (𝕜 := 𝕜) hmn) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using DFunLike.congr_fun h x

end ContMDiffSection
