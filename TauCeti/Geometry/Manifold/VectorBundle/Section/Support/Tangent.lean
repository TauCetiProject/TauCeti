/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

/-!
# The support of a compactly supported vector field

Every tangent space of a manifold modelled on `E` is definitionally equal to `E`, so a vector field
is also a function into `E`. Compact support as a section of the tangent bundle
(`ContMDiffSection.compactlySupported`) gives compact support of this function
(`ContMDiffSection.hasCompactSupport_of_mem_compactlySupported`), which is the hypothesis of
results such as the divergence theorem.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {n : ℕ∞ω}

/-- A compactly supported vector field has compact support as a function into the model space `E`,
to which every tangent space is definitionally equal. -/
theorem hasCompactSupport_of_mem_compactlySupported
    {X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : X ∈ compactlySupported I E n (TangentSpace I : M → Type _)) :
    HasCompactSupport (β := E) X := by
  rwa [mem_compactlySupported, tsupport_def] at hX

end ContMDiffSection
