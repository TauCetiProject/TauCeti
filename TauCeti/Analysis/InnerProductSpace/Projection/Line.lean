/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Pairings of projections onto a line

Pairing two projections onto the span of a vector extracts the product of the two
pairings with that vector, divided by its squared norm. The cleared identity also
holds for the zero vector.
-/

public section

open Submodule
open scoped InnerProductSpace

namespace TauCeti

/-- The pairing of two projections onto the span of `v`, multiplied by `⟪v, v⟫`, is the
product of the corresponding pairings with `v`. -/
theorem inner_mul_inner_eq_inner_self_mul_inner_starProjection {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (v x y : E) :
    ⟪x, v⟫_𝕜 * ⟪v, y⟫_𝕜 =
      ⟪v, v⟫_𝕜 * ⟪(𝕜 ∙ v).starProjection x, (𝕜 ∙ v).starProjection y⟫_𝕜 := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : (↑‖v‖ : 𝕜) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hv
  rw [starProjection_singleton, starProjection_singleton, inner_smul_left, inner_smul_right,
    map_div₀, RCLike.conj_ofReal, inner_conj_symm, inner_self_eq_norm_sq_to_K]
  push_cast
  field_simp

end TauCeti
