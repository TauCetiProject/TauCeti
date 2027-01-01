/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Orthonormal families and the rank of an inner product space

The rank of an inner product space is at most a natural number `n` exactly when no finite
orthonormal family has more than `n` members. In particular a uniform bound on the size of finite
orthonormal families shows that the space is finite-dimensional.

## Main declarations

* `InnerProductSpace.rank_le_iff_forall_orthonormal`: the rank is at most `n` exactly when every
  finite orthonormal family has at most `n` members.
-/

public section

namespace InnerProductSpace

/-- An inner product space over `ℝ` or `ℂ` has rank at most a natural number `n` exactly when every
finite orthonormal family in it has at most `n` members. The space is not assumed to be complete or
finite-dimensional. -/
theorem rank_le_iff_forall_orthonormal {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} :
    Module.rank 𝕜 E ≤ n ↔ ∀ (m : ℕ) (v : Fin m → E), Orthonormal 𝕜 v → m ≤ n := by
  refine ⟨fun h m v hv ↦ ?_, fun h ↦ rank_le fun s hs ↦ ?_⟩
  · have := hv.linearIndependent.cardinal_lift_le_rank.trans (Cardinal.lift_le.2 h)
    simpa using this
  · exact h _ _ (gramSchmidtNormed_orthonormal (hs.comp _ s.equivFin.symm.injective))

end InnerProductSpace
