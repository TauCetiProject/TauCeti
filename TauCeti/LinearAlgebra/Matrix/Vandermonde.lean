/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Lagrange

/-!
# The rank of a rectangular Vandermonde matrix

For a family of distinct points `v : α → K` in a field, the rectangular Vandermonde matrix
`Matrix.rectVandermonde v 1 n`, whose row at `a` is `1, v a, …, v a ^ (n - 1)`, is the matrix of
the map sending the coefficients of a polynomial of degree less than `n` to its values at the
points. Its rank is `min n |α|`: the map is injective when there are at least `n` points, since a
nonzero polynomial of degree less than `n` has fewer than `n` roots, and it is surjective onto the
values at finitely many points when there are at most `n` of them, by Lagrange interpolation.
The index type `α` may be infinite, and then the rank is `n`.

## Main results

* `Matrix.rectVandermonde_one_mulVec`: the product with a vector is the vector of values of a
  polynomial at the points.
* `Matrix.rectVandermonde_one_mulVec_eq_zero_iff`: with at least `n` distinct points the matrix
  has trivial kernel.
* `Matrix.rank_rectVandermonde_one`: the rank of `rectVandermonde v 1 n` is `min n |α|`.
-/

public section

open Polynomial Module

namespace Matrix

variable {K α : Type*} [Field K] {v : α → K} {n : ℕ}

/-- The product of the rectangular Vandermonde matrix with a vector `ξ` is the vector of values of
the polynomial `∑ j, ξ j X ^ j` at the points. -/
@[simp]
theorem rectVandermonde_one_mulVec (v : α → K) (n : ℕ) (ξ : Fin n → K) (a : α) :
    (rectVandermonde v 1 n *ᵥ ξ) a = ∑ j, ξ j * v a ^ (j : ℕ) := by
  simp [mulVec, dotProduct, rectVandermonde_apply, mul_comm]

/-- The value of a polynomial of degree less than `n` at a point is the product of the row of the
rectangular Vandermonde matrix at that point with its coefficients. -/
private theorem rectVandermonde_one_mulVec_degreeLTEquiv (v : α → K) (n : ℕ)
    (p : degreeLT K n) (a : α) :
    (rectVandermonde v 1 n *ᵥ degreeLTEquiv K n p) a = (p : K[X]).eval (v a) := by
  rw [rectVandermonde_one_mulVec, eval_eq_sum_degreeLTEquiv p.property]

/-- If there are at least `n` distinct points, the rectangular Vandermonde matrix with `n` columns
has trivial kernel: a polynomial of degree less than `n` vanishing at `n` points is zero. -/
theorem rectVandermonde_one_mulVec_eq_zero_iff (hv : Function.Injective v)
    (hn : (n : ℕ∞) ≤ ENat.card α) {ξ : Fin n → K} :
    rectVandermonde v 1 n *ᵥ ξ = 0 ↔ ξ = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  -- choose `n` of the points
  obtain ⟨t, -, ht⟩ := Set.exists_subset_encard_eq (k := (n : ℕ∞))
    (s := (Set.univ : Set α)) (by rwa [Set.encard_univ])
  have htf : t.Finite := Set.finite_of_encard_eq_coe ht
  obtain ⟨p, rfl⟩ := (degreeLTEquiv K n).surjective ξ
  have hp : (p : K[X]) = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (htf.toFinset.image v) ?_ ?_
    · have hcard : htf.toFinset.card = n := by
        rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard,
          Set.Finite.coe_toFinset, ht]
      rw [Finset.card_image_of_injective _ hv, hcard]
      exact mem_degreeLT.mp p.property
    · simp only [Finset.mem_image, Set.Finite.mem_toFinset, forall_exists_index, and_imp]
      rintro _ a - rfl
      rw [← rectVandermonde_one_mulVec_degreeLTEquiv, h, Pi.zero_apply]
  rw [show p = 0 from Subtype.ext hp, map_zero]

/-- **The rank of a rectangular Vandermonde matrix.** For distinct points `v : α → K`, the matrix
with rows `1, v a, …, v a ^ (n - 1)` has rank `min n |α|`. -/
theorem rank_rectVandermonde_one (hv : Function.Injective v) (n : ℕ) :
    ((rectVandermonde v 1 n).rank : ℕ∞) = min (n : ℕ∞) (ENat.card α) := by
  classical
  rw [← finrank_range_mulVecLin]
  rcases le_or_gt (n : ℕ∞) (ENat.card α) with hn | hn
  · -- at least `n` points: the evaluation map is injective
    have hinj : Function.Injective (rectVandermonde v 1 n).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun ξ hξ => (rectVandermonde_one_mulVec_eq_zero_iff hv hn).mp hξ
    rw [LinearMap.finrank_range_of_inj hinj, finrank_fin_fun, min_eq_left hn]
  · -- fewer than `n` points: the evaluation map is onto, by Lagrange interpolation
    have : Finite α := ENat.card_lt_top.mp (hn.trans (ENat.natCast_lt_top n))
    have := Fintype.ofFinite α
    have hcard : Fintype.card α < n := by
      rwa [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hn
    have hsurj : (rectVandermonde v 1 n).mulVecLin.range = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun f => ?_
      let q := Lagrange.interpolate Finset.univ v f
      have hq : q ∈ degreeLT K n := mem_degreeLT.mpr <|
        (Lagrange.degree_interpolate_lt _ hv.injOn).trans_le (by exact_mod_cast hcard.le)
      refine ⟨degreeLTEquiv K n ⟨q, hq⟩, funext fun a => ?_⟩
      rw [mulVecLin_apply, rectVandermonde_one_mulVec_degreeLTEquiv,
        Lagrange.eval_interpolate_at_node _ hv.injOn (Finset.mem_univ a)]
    rw [hsurj, finrank_top, finrank_fintype_fun_eq_card, ENat.card_eq_coe_fintype_card,
      min_eq_right (Nat.cast_le.mpr hcard.le)]

end Matrix
