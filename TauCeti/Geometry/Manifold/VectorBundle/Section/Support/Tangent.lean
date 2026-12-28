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
(`ContMDiffSection.compactlySupported`) is the same as compact support of this function
(`ContMDiffSection.mem_compactlySupported_iff_hasCompactSupport`), which is the hypothesis of
results such as the divergence theorem.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {n : ℕ∞ω}

/-- A vector field is compactly supported as a section of the tangent bundle exactly when it has
compact support as a function into the model space `E`, to which every tangent space is
definitionally equal. -/
theorem mem_compactlySupported_iff_hasCompactSupport
    {X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯} :
    X ∈ compactlySupported I E n (TangentSpace I : M → Type _) ↔
      HasCompactSupport (β := E) X := by
  rw [mem_compactlySupported, tsupport_def]
  -- Both sides say that the closure of `{x | X x ≠ 0}` is compact. On the left `0` is the zero of
  -- `TangentSpace I x`, on the right the zero of `E`; they agree since `TangentSpace I x` is `E`
  -- by definition.
  exact Iff.rfl

/-- A compactly supported vector field has compact support as a function into the model space `E`,
to which every tangent space is definitionally equal. -/
theorem hasCompactSupport_of_mem_compactlySupported
    {X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : X ∈ compactlySupported I E n (TangentSpace I : M → Type _)) :
    HasCompactSupport (β := E) X :=
  mem_compactlySupported_iff_hasCompactSupport.1 hX

end ContMDiffSection
