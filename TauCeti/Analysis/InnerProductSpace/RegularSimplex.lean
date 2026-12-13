/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The vertices of a regular simplex in `ℝ^m`

The vectors `e_k - 𝟙 / m`, `k < m`, are the vertices of a regular simplex with `m` vertices
centred at the origin of `ℝ^m`. Scaled by `√(m / (m - 1))`, for `m ≥ 2` they are unit vectors
at pairwise inner product `-1 / (m - 1)`, the least common value that `m` unit vectors can have.

## Main definitions

* `TauCeti.EuclideanSpace.regularSimplexVertex m k`: the `k`-th vertex of a regular simplex with
  `m` vertices in `ℝ^m`, a unit vector for `m ≥ 2`.

## Main results

* `TauCeti.EuclideanSpace.regularSimplexVertex_apply`: the coordinates of the vertices.
* `TauCeti.EuclideanSpace.inner_regularSimplexVertex`: for `m ≥ 2`, the vertices are unit vectors
  at inner product `-1 / (m - 1)`; `TauCeti.EuclideanSpace.norm_regularSimplexVertex`: they are
  unit vectors.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.EuclideanSpace

/-- The vectors of a regular simplex with `m` vertices in `ℝ^m`: the vector `e_k - 𝟙 / m`, scaled
by `√(m / (m - 1))`, which makes it a unit vector for `m ≥ 2`. -/
noncomputable def regularSimplexVertex (m : ℕ) (k : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun l ↦ √(m / (m - 1)) * ((if l = k then 1 else 0) - 1 / m)

/-- The `l`-th coordinate of the `k`-th vertex of the regular simplex with `m` vertices is
`√(m / (m - 1)) (δₗₖ - 1 / m)`. -/
theorem regularSimplexVertex_apply (m : ℕ) (k l : Fin m) :
    regularSimplexVertex m k l = √(m / (m - 1)) * ((if l = k then 1 else 0) - 1 / m) :=
  (rfl)

/-- For `m ≥ 2`, the vertices of the regular simplex are unit vectors at inner product
`-1 / (m - 1)`. -/
theorem inner_regularSimplexVertex {m : ℕ} (hm : 2 ≤ m) (k l : Fin m) :
    ⟪regularSimplexVertex m k, regularSimplexVertex m l⟫_ℝ =
      if k = l then 1 else (-1 / (m - 1) : ℝ) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hs : √(m / (m - 1) : ℝ) ^ 2 = m / (m - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  simp only [regularSimplexVertex, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial]
  generalize √(m / (m - 1) : ℝ) = s at hs ⊢
  have hsum : ∀ i : Fin m, s * ((if i = l then 1 else 0) - 1 / m) *
      (s * ((if i = k then 1 else 0) - 1 / m)) =
      s ^ 2 * ((if i = k then if k = l then 1 else 0 else 0) -
        1 / m * (if i = k then 1 else 0) - 1 / m * (if i = l then 1 else 0) + 1 / m ^ 2) := by
    intro i
    clear hs hm'
    by_cases hik : i = k <;> by_cases hil : i = l <;> simp only [hik, hil] <;>
      simp_all <;> ring
  simp only [hsum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hs]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  split_ifs <;> field_simp <;> ring

/-- For `m ≥ 2`, the vertices of the regular simplex are unit vectors. -/
@[simp]
theorem norm_regularSimplexVertex {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    ‖regularSimplexVertex m k‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_regularSimplexVertex hm]
  simp

end TauCeti.EuclideanSpace
