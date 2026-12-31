/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# The stabilizer of a vector of least norm

Let `G` be a monoid with an operation `star`, such as `GLₙ(ℂ)` with the conjugate transpose, and let
`T` be a representation of `G` on an inner product space `E` for which `T (star g)` is adjoint to
`T g`. Suppose that `v` has least norm in its orbit. If every `star g * g` has a square root of the
form `star h * h` in `G`, then the stabilizer of `v` is stable under `star`
(`Representation.apply_star_eq_self_of_forall_norm_le`). This is the step of the Kempf–Ness theory
which shows that the stabilizer of a minimal vector is stable under `star`. No topology on `G` and
no completeness of `E` is needed.

The function `g ↦ ‖T g v‖` is logarithmically convex in the positive element `star g * g`. The form
used here is `Representation.norm_apply_le_of_star_mul_self_eq`: if `star s * s = star g * c * g`
and `star g' * g' = star g * (c * c) * g` for a self-adjoint `c`, then `‖T s v‖` is at most any
common bound of `‖T g v‖` and `‖T g' v‖`. For matrices and positive definite `c`, the element
`star g * c * g` is the midpoint of the other two in the space of positive definite matrices.

## Main results

* `Representation.apply_star_eq_self_of_forall_norm_le`: the stabilizer of a vector of least norm is
  stable under `star`.
* `Representation.norm_apply_le_of_star_mul_self_eq`: the estimate at a midpoint.

## References

* G. Kempf and L. Ness, *The length of vectors in representation spaces*, in Algebraic Geometry
  (Copenhagen 1978), Lecture Notes in Math. 732, Springer, 1979, 233–243.
* R. W. Richardson and P. J. Slodowy, *Minimum vectors for real reductive algebraic groups*,
  J. London Math. Soc. (2) 42 (1990), 409–429.
-/

public section

open scoped InnerProductSpace

namespace Representation

section Seminormed

variable {𝕜 E G : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Monoid G] [Star G] {T : Representation 𝕜 G E}

/-- If `T (star g)` is adjoint to `T g` for all `g`, then the real part of
`⟪T (star g * g) v, v⟫` is `‖T g v‖ ^ 2`. -/
theorem re_inner_apply_star_mul_self (hT : ∀ g x y, ⟪T (star g) x, y⟫_𝕜 = ⟪x, T g y⟫_𝕜)
    (g : G) (v : E) : RCLike.re ⟪T (star g * g) v, v⟫_𝕜 = ‖T g v‖ ^ 2 := by
  rw [map_mul, mul_apply_eq_comp, hT, inner_self_eq_norm_sq]

/-- **The estimate at a midpoint.** Let `T (star g)` be adjoint to `T g` for all `g`, and let `c`
be self-adjoint, with `star s * s = star g * c * g` and `star g' * g' = star g * (c * c) * g`. Then
a common bound of `‖T g v‖` and `‖T g' v‖` is a bound of `‖T s v‖`. When `c` is a positive definite
matrix, `star g * c * g` is the midpoint of `star g * g` and `star g * (c * c) * g` in the space of
positive definite matrices. -/
theorem norm_apply_le_of_star_mul_self_eq
    (hT : ∀ g x y, ⟪T (star g) x, y⟫_𝕜 = ⟪x, T g y⟫_𝕜) {g g' s c : G} (hc : star c = c)
    (hs : star s * s = star g * c * g) (hg' : star g' * g' = star g * (c * c) * g) {v : E} {r : ℝ}
    (h : ‖T g v‖ ≤ r) (h' : ‖T g' v‖ ≤ r) : ‖T s v‖ ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  have h1 : ‖T c (T g v)‖ = ‖T g' v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← re_inner_apply_star_mul_self hT,
      ← re_inner_apply_star_mul_self hT, hg', hc, map_mul T _ g, map_mul T (star g),
      mul_apply_eq_comp, mul_apply_eq_comp, hT]
  refine le_of_sq_le_sq ?_ hr
  calc ‖T s v‖ ^ 2 = RCLike.re ⟪T c (T g v), T g v⟫_𝕜 := by
        rw [← re_inner_apply_star_mul_self hT, hs, mul_assoc, map_mul, mul_apply_eq_comp, hT,
          map_mul, mul_apply_eq_comp]
    _ ≤ ‖T c (T g v)‖ * ‖T g v‖ := re_inner_le_norm _ _
    _ ≤ r ^ 2 := by
        rw [h1, sq]
        exact mul_le_mul h' h (norm_nonneg _) hr

end Seminormed

section Normed

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Monoid G] [Star G] {T : Representation 𝕜 G E}

/-- **The stabilizer of a vector of least norm is stable under `star`.** Let `T (star g)` be adjoint
to `T g` for all `g`, and let `v` be a vector with `‖v‖ ≤ ‖T h v‖` for all `h`. If `g` fixes `v` and
`star g * g` is the square of some `star h * h`, then `star g` fixes `v`. -/
theorem apply_star_eq_self_of_forall_norm_le
    (hT : ∀ g x y, ⟪T (star g) x, y⟫_𝕜 = ⟪x, T g y⟫_𝕜) {v : E} (hv : ∀ h, ‖v‖ ≤ ‖T h v‖) {g : G}
    (hroot : ∃ h, star h * h * (star h * h) = star g * g) (hg : T g v = v) : T (star g) v = v := by
  obtain ⟨h, hh⟩ := hroot
  -- The positive element `c = star h * h` fixes `v`: it preserves the norm of `v`, and
  -- `⟪T c v, v⟫ = ‖T h v‖ ^ 2` is at least `‖v‖ ^ 2`.
  have hsymm (x y : E) : ⟪T (star h * h) x, y⟫_𝕜 = ⟪x, T (star h * h) y⟫_𝕜 := by
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hT, ← inner_conj_symm x, hT,
      inner_conj_symm]
  have hnorm : ‖T (star h * h) v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := 𝕜), ← hsymm,
      ← mul_apply_eq_comp, ← map_mul, hh, re_inner_apply_star_mul_self hT, hg]
  have hfix : T (star h * h) v = v := by
    refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜) hnorm.le (le_antisymm ?_ ?_)
    · exact (re_inner_le_norm _ _).trans_eq (by rw [hnorm, sq])
    · rw [re_inner_apply_star_mul_self hT]
      exact pow_le_pow_left₀ (norm_nonneg _) (hv h) 2
  calc T (star g) v = T (star g * g) v := by rw [map_mul, mul_apply_eq_comp, hg]
    _ = v := by rw [← hh, map_mul, mul_apply_eq_comp, hfix, hfix]

end Normed

end Representation
