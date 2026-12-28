/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal projections that are scalars

If the orthogonal projection onto a subspace `K` is multiplication by a scalar, then `K` is zero or
the whole space (`Submodule.eq_bot_or_eq_top_of_starProjection_eq_smul`). This is the last step of
the arguments which deduce irreducibility of a unitary representation from the statement that the
projections onto invariant subspaces are scalars.
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {K : Submodule 𝕜 E} [K.HasOrthogonalProjection]

/-- A subspace whose orthogonal projection is multiplication by a scalar is zero or the whole
space. -/
theorem eq_bot_or_eq_top_of_starProjection_eq_smul {c : 𝕜}
    (h : ∀ x, K.starProjection x = c • x) : K = ⊥ ∨ K = ⊤ := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine Or.inl ((Submodule.eq_bot_iff K).2 fun x hx ↦ ?_)
    rw [← K.starProjection_eq_self_iff.2 hx, h, zero_smul]
  · exact Or.inr (Submodule.eq_top_iff'.2 fun x ↦
      (K.smul_mem_iff hc).1 (h x ▸ K.starProjection_apply_mem x))

end Submodule
