/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import TauCeti.Algebra.Ring.Idempotent.Pair
import Mathlib.Tactic.NoncommRing

/-!
# Pairs of star projections

Let `p` and `q` be star projections in a star ring. Their intertwiner
`z = TauCeti.intertwiner p q = q * p + (1 - q) * (1 - p)` satisfies `z * p = q * z`
(`IsIdempotentElem.intertwiner_mul`), `star z = intertwiner q p`, and

`star z * z = z * star z = 1 - (p - q) ^ 2` and `z + star z = 2 * (1 - (p - q) ^ 2)`,

where `(p - q) ^ 2` commutes with `p` and `q` (`IsIdempotentElem.commute_sub_sq_left`). In a
C⋆-algebra these identities show that `z` is invertible when `‖p - q‖ < 1`, and that the unitary
part `z * (1 - (p - q) ^ 2) ^ (-1 / 2)` of its polar decomposition conjugates `p` to `q`
(`IsStarProjection.exists_mem_unitary_mul_mul_star_eq_of_norm_sub_lt_one`).

If `p` and `q` are idempotents self-adjoint relative to `J` instead, their intertwiner satisfies
`star z * J * z = J * (1 - (p - q) ^ 2)`, even when `J` is not invertible.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Section 2.2.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Chapter I, §4.6.
-/

public section

open TauCeti

/-- If two idempotents are self-adjoint relative to `J`, their intertwiner `z` satisfies
`star z * J * z = J * (1 - (p - q) ^ 2)`. The element `J` need not be invertible. -/
theorem IsIdempotentElem.star_intertwiner_mul_mul_intertwiner {R : Type*} [Ring R] [StarRing R]
    {p q J : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpJ : star p * J = J * p) (hqJ : star q * J = J * q) :
    star (intertwiner p q) * J * intertwiner p q = J * (1 - (p - q) ^ 2) := by
  have hp' : star (1 - p) * J = J * (1 - p) := by simp [sub_mul, mul_sub, hpJ]
  have hq' : star (1 - q) * J = J * (1 - q) := by simp [sub_mul, mul_sub, hqJ]
  have hrev : star (intertwiner p q) * J = J * intertwiner q p := by
    simp only [intertwiner_def, star_add, star_mul, add_mul, mul_add, mul_assoc,
      hqJ, hq', ← mul_assoc _ J, hpJ, hp']
  rw [hrev, mul_assoc, hp.intertwiner_swap_mul_intertwiner hq]

namespace IsStarProjection

variable {R : Type*} [Ring R] [StarRing R] {p q : R}

/-- The star of the intertwiner `q * p + (1 - q) * (1 - p)` is the intertwiner
`p * q + (1 - p) * (1 - q)` in the opposite direction. -/
theorem star_intertwiner (hp : IsStarProjection p) (hq : IsStarProjection q) :
    star (intertwiner p q) = intertwiner q p := by
  simp [intertwiner_def, star_sub, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]

/-- For the intertwiner `z = q * p + (1 - q) * (1 - p)`, `star z * z = 1 - (p - q) ^ 2`. -/
theorem star_intertwiner_mul_intertwiner (hp : IsStarProjection p) (hq : IsStarProjection q) :
    star (intertwiner p q) * intertwiner p q = 1 - (p - q) ^ 2 := by
  rw [hp.star_intertwiner hq]
  exact hp.isIdempotentElem.intertwiner_swap_mul_intertwiner hq.isIdempotentElem

/-- For the intertwiner `z = q * p + (1 - q) * (1 - p)`, `z * star z = 1 - (p - q) ^ 2`. -/
theorem intertwiner_mul_star_intertwiner (hp : IsStarProjection p) (hq : IsStarProjection q) :
    intertwiner p q * star (intertwiner p q) = 1 - (p - q) ^ 2 := by
  have h := hq.star_intertwiner_mul_intertwiner hp
  rw [hq.star_intertwiner hp, ← neg_sub p q, neg_sq] at h
  rw [hp.star_intertwiner hq]
  exact h

/-- For the intertwiner `z = q * p + (1 - q) * (1 - p)`, `z + star z = 2 * (1 - (p - q) ^ 2)`. -/
theorem intertwiner_add_star_intertwiner (hp : IsStarProjection p) (hq : IsStarProjection q) :
    intertwiner p q + star (intertwiner p q) = 2 * (1 - (p - q) ^ 2) := by
  rw [hp.star_intertwiner hq, intertwiner_def, intertwiner_def,
    hp.isIdempotentElem.sub_sq hq.isIdempotentElem]
  noncomm_ring

end IsStarProjection
