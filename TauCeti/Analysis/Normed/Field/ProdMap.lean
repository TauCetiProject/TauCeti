/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Iterates of diagonal multiplication maps on products of normed division rings

The diagonal map `(u, v) ↦ (α u, β v)` of a product `𝕜 × 𝕜'` of normed division rings scales the
two coordinates of a difference by `‖α‖` and `‖β‖`. For the maximum distance on the product, the
distance between the `n`-th iterates of two points is therefore
`max (‖α‖ ^ n * dist p.1 q.1) (‖β‖ ^ n * dist p.2 q.2)`
(`TauCeti.dist_iterate_prodMap_mul_left`). Linear saddles such as `(u, v) ↦ (2 u, v / 2)` of
`ℝ × ℝ` are of this form.
-/

public section

namespace TauCeti

variable {𝕜 𝕜' : Type*} [NormedDivisionRing 𝕜] [NormedDivisionRing 𝕜']

/-- The distance between the `n`-th iterates of two points under the diagonal map
`(u, v) ↦ (α u, β v)` of `𝕜 × 𝕜'`, for the maximum distance. -/
theorem dist_iterate_prodMap_mul_left (α : 𝕜) (β : 𝕜') (n : ℕ) (p q : 𝕜 × 𝕜') :
    dist ((Prod.map (α * ·) (β * ·))^[n] p) ((Prod.map (α * ·) (β * ·))^[n] q) =
      max (‖α‖ ^ n * dist p.1 q.1) (‖β‖ ^ n * dist p.2 q.2) := by
  rw [Prod.map_iterate, mul_left_iterate, mul_left_iterate, Prod.dist_eq]
  simp only [Prod.map_fst, Prod.map_snd, dist_eq_norm, ← mul_sub, norm_mul, norm_pow]

end TauCeti
