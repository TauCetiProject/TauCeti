/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Lift

/-!
# Lifting positive matrices over C⋆-algebras

Let `q : B → C` be a surjective `⋆`-homomorphism of C⋆-algebras. A positive matrix `x` over `C`
lifts to a positive matrix over `B`, and the norm of the sum of the diagonal entries need not grow
beyond any `r > 0` that bounds it for `x`.

If `x = w⋆w` and `z` lifts `w` entrywise, then `z⋆z` is a positive lift of `x`. Let `s` be the sum
of its diagonal entries. There is a self-adjoint `u` with `q u = 0` and `‖(1 - u) s (1 - u)‖ ≤ r`.
Replacing `z` by `z (1 - u)` keeps it a lift of `w` and replaces `s` by `(1 - u) s (1 - u)`.

## Main statement

* `CStarMatrix.exists_nonneg_map_eq_norm_sum_diag_le`: the lifting.
-/

public section

open scoped CStarAlgebra ComplexOrder

namespace CStarMatrix

variable {n B C F : Type*} [Fintype n]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- A positive matrix `x` over `C` with `‖∑ xᵢᵢ‖ ≤ r`, `r > 0`, lifts through a surjective
`⋆`-homomorphism `q : B → C` to a positive matrix `y` over `B` with `‖∑ yᵢᵢ‖ ≤ r`. -/
theorem exists_nonneg_map_eq_norm_sum_diag_le (q : F) (hq : Function.Surjective q) {r : ℝ}
    (hr : 0 < r) {x : CStarMatrix n n C} (hx : 0 ≤ x) (hx1 : ‖∑ i, x i i‖ ≤ r) :
    ∃ y : CStarMatrix n n B, 0 ≤ y ∧ (∀ i j, q (y i j) = x i j) ∧ ‖∑ i, y i i‖ ≤ r := by
  classical
  obtain ⟨w, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  choose l hl using hq
  -- Lift the factor `w` of `x = w⋆w` entrywise to `z`, and let `s` be the trace of `z⋆z`.
  let z : CStarMatrix n n B := ofMatrix (Matrix.of fun i j => l (w i j))
  have hz (i j : n) : q ((star z * z) i j) = (star w * w) i j := by
    simp [mul_apply, star_apply, map_sum, StarHomClass.map_star, z, hl]
  set s : B := ∑ i, (star z * z) i i with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ =>
    diag_nonneg_of_nonneg (star_mul_self_nonneg z) i
  have hqs : q s = ∑ i, (star w * w) i i := by simp only [hs, map_sum, hz]
  -- Multiply `z` on the right by `1 - u`, where `q u = 0` and `‖(1 - u) s (1 - u)‖ ≤ r`.
  obtain ⟨u, hu, hqu, hu1⟩ :=
    NonUnitalStarAlgHom.exists_apply_eq_zero_norm_compress_le q hs0 hr (hqs ▸ hx1)
  let z' : CStarMatrix n n B := ofMatrix (Matrix.of fun i j => z i j - z i j * u)
  have hz' (i j : n) : (star z' * z') i j =
      (star z * z) i j - u * (star z * z) i j - (star z * z) i j * u +
        u * (star z * z) i j * u := by
    simp only [mul_apply, star_apply, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [z', ofMatrix_apply, Matrix.of_apply, star_sub, star_mul, hu.star_eq]
    noncomm_ring
  refine ⟨star z' * z', star_mul_self_nonneg z', fun i j => by simp [hz', hqu, hz], ?_⟩
  simpa only [hz', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← hs] using hu1

end CStarMatrix
