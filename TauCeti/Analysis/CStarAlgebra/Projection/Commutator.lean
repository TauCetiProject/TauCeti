/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# The commutator with a projection in a C⋆-algebra

For a star projection `p` of a unital C⋆-algebra and any element `a`, the commutator `p a - a p`
is the difference `p a (1 - p) - (1 - p) a p` of its two off-diagonal corners. These corners are
star-orthogonal, so the norm of their difference is the larger of their norms
(`IsStarOrtho.norm_sub`), and the first corner is the adjoint of `(1 - p) a⋆ p`. Hence
`‖p a - a p‖ = max ‖(1 - p) a p‖ ‖(1 - p) a⋆ p‖` (`IsStarProjection.norm_commutator_eq_max`).
On a Hilbert space, `‖(1 - p) a p‖` measures how far `a` moves the range of `p` out of itself.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*, Mem. Amer.
  Math. Soc. 184 (2006), no. 865; [arXiv:math/0304009v2](https://arxiv.org/abs/math/0304009v2),
  Lemma 2.1.
-/

public section

open scoped StarRing

namespace IsStarProjection

variable {A : Type*} [CStarAlgebra A] {p : A}

/-- **The norm of a commutator with a projection.** For a star projection `p` and any `a`,
`‖p a - a p‖ = max ‖(1 - p) a p‖ ‖(1 - p) a⋆ p‖`: the commutator is the difference of its two
star-orthogonal off-diagonal corners. -/
theorem norm_commutator_eq_max (hp : IsStarProjection p) (a : A) :
    ‖p * a - a * p‖ = max ‖(1 - p) * a * p‖ ‖(1 - p) * star a * p‖ := by
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hsa : star p = p := hp.isSelfAdjoint.star_eq
  have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  have hdecomp : p * a - a * p = p * a * (1 - p) - (1 - p) * a * p := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
    abel
  have hstar : star ((1 - p) * star a * p) = p * a * (1 - p) := by
    rw [star_mul, star_mul, star_star, hsa, star_sub, star_one, hsa, mul_assoc]
  -- The two corners are star-orthogonal: their products pass through `(1 - p) p = 0`.
  have horth : (p * a * (1 - p)) ⋆⟂ ((1 - p) * a * p) := by
    refine ⟨?_, ?_⟩ <;> rw [star_mul, star_mul, hsa, star_sub, star_one, hsa] <;>
      simp only [mul_assoc, ← mul_assoc (1 - p) p, hqp, zero_mul, mul_zero]
  rw [hdecomp, horth.norm_sub, ← hstar, norm_star, max_comm]

end IsStarProjection
