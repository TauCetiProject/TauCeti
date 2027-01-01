/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple

/-!
# Restriction of a compatible couple to subspaces

A subspace `S` of `X₀` and a subspace `T` of `X₁` form a compatible couple inside the ambient space
of a couple `(X₀, X₁)`, `TauCeti.CompatibleCouple.restrict`. Its intersection consists of the pairs
in `S × T` that lie in `X₀ ∩ X₁` (`TauCeti.CompatibleCouple.mem_restrict_inter_iff`).
-/

public noncomputable section

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (S : Submodule 𝕜 X₀) (T : Submodule 𝕜 X₁)

/-- The couple of a subspace `S` of the first space and a subspace `T` of the second space of a
compatible couple, both embedded in the same ambient space. -/
def restrict : CompatibleCouple 𝕜 S T V where
  embed₀ := C.embed₀.comp S.subtypeL
  embed₁ := C.embed₁.comp T.subtypeL
  embed₀_injective := C.embed₀_injective.comp Subtype.val_injective
  embed₁_injective := C.embed₁_injective.comp Subtype.val_injective

@[simp]
theorem restrict_embed₀ : (C.restrict S T).embed₀ = C.embed₀.comp S.subtypeL :=
  (rfl)

@[simp]
theorem restrict_embed₁ : (C.restrict S T).embed₁ = C.embed₁.comp T.subtypeL :=
  (rfl)

variable {C S T}

/-- A pair in `S × T` lies in the intersection of the restricted couple exactly when it lies in the
intersection of the couple. -/
theorem mem_restrict_inter_iff {x : S × T} :
    x ∈ (C.restrict S T).inter ↔ ((x.1 : X₀), (x.2 : X₁)) ∈ C.inter := by
  simp

end TauCeti.CompatibleCouple
