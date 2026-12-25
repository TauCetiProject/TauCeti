/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.KolmogorovWidth
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Ellipsoid

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection

/-!
# Kolmogorov widths of ellipsoids in a Hilbert space

Let `b` be a Hilbert basis of a real Hilbert space `V`, and write `xᵢ` for the coordinates of
`x : V`. If the semi-axes `aᵢ` are positive and nonincreasing, the Kolmogorov `n`-width of the
ellipsoid `∑ᵢ (xᵢ / aᵢ)² ≤ 1` (`HilbertBasis.ellipsoid`) is the semi-axis `aₙ`: the span of the
first `n` basis vectors is at distance at most `aₙ` from every point, and no subspace of rank at
most `n` does better, because it is orthogonal to some vector of norm `aₙ` in the span of the first
`n + 1` basis vectors, and the ellipsoid contains that vector.

For `V = ℓ²(ℕ, ℝ)` and its standard basis `HilbertBasis.ofRepr (LinearIsometryEquiv.refl _ _)`,
the coordinates of `x` are its entries `x i`.

## Main results

* `HilbertBasis.kolmogorovWidth_ellipsoid`: the `n`-width of an ellipsoid with nonincreasing
  semi-axes `aᵢ > 0` is `aₙ`.

## References

* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), (1.41), p. 11, and (8.11), p. 134.
-/

public section

open Metric Set
open scoped ENNReal lp

namespace HilbertBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If the semi-axes are nonincreasing, a vector of norm at most `aₙ` in the span of the
first `n + 1` basis vectors lies in the ellipsoid. -/
private theorem sum_le_one_of_mem_span (b : HilbertBasis ℕ ℝ V) {a : ℕ → ℝ}
    (hanti : Antitone a) {n : ℕ} {x : V} (hxU : x ∈ Submodule.span ℝ (b '' Iic n))
    (hx : ‖x‖ ≤ a n) (s : Finset ℕ) : ∑ i ∈ s, (b.repr x i / a i) ^ 2 ≤ 1 := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  have han : 0 < a n := (norm_pos_iff.2 hx0).trans_le hx
  have hsum := lp.sum_rpow_le_norm_rpow (p := 2) (by simp) (b.repr x) s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map, Real.norm_eq_abs,
    sq_abs] at hsum
  calc ∑ i ∈ s, (b.repr x i / a i) ^ 2 ≤ ∑ i ∈ s, (b.repr x i) ^ 2 / a n ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i ∈ Iic n
        · rw [div_pow]
          gcongr
          exact hanti hi
        · have : b.repr x i = 0 := by
            rw [b.repr_apply_apply]
            exact (b.mem_span_image_iff (finite_Iic n)).1 hxU i hi
          simp [this]
    _ ≤ 1 := by
        rw [← Finset.sum_div]
        exact div_le_one_of_le₀ (hsum.trans (by gcongr)) (sq_nonneg _)

/-- **Kolmogorov widths of ellipsoids.** If the semi-axes `aᵢ > 0` are nonincreasing, the
Kolmogorov `n`-width of the ellipsoid is the semi-axis `aₙ`. -/
theorem kolmogorovWidth_ellipsoid (b : HilbertBasis ℕ ℝ V) {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hanti : Antitone a) (n : ℕ) :
    TauCeti.kolmogorovWidth (b.ellipsoid a) n = a n := by
  -- The coordinates of a point of the ellipsoid, in terms of `xᵢ / aᵢ`.
  have hcoord (x : V) (i : ℕ) : |b.repr x i| = a i * |b.repr x i / a i| := by
    rw [abs_div, abs_of_pos (ha i), mul_div_cancel₀ _ (ha i).ne']
  refine le_antisymm ?_ ?_
  · -- The coordinate projection onto the span of the first `n` basis vectors.
    have hW : Module.rank ℝ (Submodule.span ℝ (b '' Iio n)) ≤ n := by
      simp [b.rank_span_image (finite_Iio n), Set.ncard_eq_toFinset_card']
    refine (TauCeti.kolmogorovWidth_le hW).trans (Real.iSup_le (fun x ↦ ?_) (ha n).le)
    have hmem : b.projection (Iio n) x ∈ Submodule.span ℝ (b '' Iio n) := by
      refine (b.mem_span_image_iff (finite_Iio n)).2 fun i hi ↦ ?_
      rw [← b.repr_apply_apply, repr_projection, indicator_of_notMem hi]
    refine (infDist_le_dist_of_mem hmem).trans ?_
    rw [dist_eq_norm]
    refine b.norm_le_of_mem_ellipsoid (ha n).le x.property fun i ↦ ?_
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, repr_projection]
    by_cases hi : i ∈ Iio n
    · simpa [hi] using mul_nonneg (ha n).le (abs_nonneg _)
    · rw [indicator_of_notMem hi, sub_zero, hcoord x i]
      gcongr
      exact hanti (not_lt.1 hi)
  · -- The vectors of norm at most `aₙ` in the span of the first `n + 1` basis vectors.
    refine TauCeti.le_kolmogorovWidth_of_forall_norm_le (U := Submodule.span ℝ (b '' Iic n))
      (isBounded_closedBall.subset (b.ellipsoid_subset_closedBall (ha 0).le (fun i ↦ (ha i).ne')
        fun i ↦ (abs_of_pos (ha i)).trans_le (hanti i.zero_le))) ?_ fun x hxU hx ↦ ?_
    · rw [b.rank_span_image (finite_Iic n), Set.ncard_eq_toFinset_card']
      exact_mod_cast (by simp : n < _)
    · exact b.mem_ellipsoid_iff_forall_finset_sum_le.2 fun s ↦
        b.sum_le_one_of_mem_span hanti hxU hx s

end HilbertBasis
