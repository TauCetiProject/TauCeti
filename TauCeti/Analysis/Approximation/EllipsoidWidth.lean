/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Approximation.KolmogorovWidth

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Normed.Module.InfDist
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Kolmogorov widths of ellipsoids in a Hilbert space

Let `b` be a Hilbert basis of a real Hilbert space `V`, and write `xᵢ` for the coordinates of
`x : V`. The **ellipsoid** with semi-axes `aᵢ ≠ 0` is the set of the `x` with `∑ᵢ (xᵢ / aᵢ)² ≤ 1`,
where the sum is required to converge. If `aᵢ → 0`, the ellipsoid is compact. If the semi-axes are
positive and nonincreasing, its Kolmogorov `n`-width is the semi-axis `aₙ`: the span of the first
`n` basis vectors is at distance at most `aₙ` from every point, and no subspace of rank at most `n`
does better, because it is orthogonal to some vector of norm `aₙ` in the span of the first `n + 1`
basis vectors, and the ellipsoid contains that vector.

For `V = ℓ²(ℕ, ℝ)` and its standard basis `HilbertBasis.ofRepr (LinearIsometryEquiv.refl _ _)`,
the coordinates of `x` are its entries `x i`.

## Main results

* `TauCeti.le_kolmogorovWidth_of_forall_norm_le`: if a bounded set contains the vectors of norm at
  most `r` of a subspace of rank greater than `n`, then its `n`-width is at least `r`.
* `HilbertBasis.ellipsoid`: the ellipsoid with semi-axes `aᵢ` in the coordinates of `b`, with
  `HilbertBasis.mem_ellipsoid_iff` and the form by finite partial sums,
  `HilbertBasis.mem_ellipsoid_iff_forall_finset_sum_le`.
* `HilbertBasis.isCompact_ellipsoid`: an ellipsoid whose semi-axes tend to `0` is compact.
* `HilbertBasis.kolmogorovWidth_ellipsoid`: the `n`-width of an ellipsoid with nonincreasing
  semi-axes `aᵢ > 0` is `aₙ`.

## References

* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), (1.41), p. 11, and (8.11), p. 134.
-/

public section

open Filter Metric Set
open scoped Topology ENNReal lp InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If a bounded set `K` contains every vector of norm at most `r` of a subspace `U` of rank greater
than `n`, then the Kolmogorov `n`-width of `K` is at least `r`: every subspace of rank at most `n`
is orthogonal to a nonzero vector of `U`. -/
theorem le_kolmogorovWidth_of_forall_norm_le {K : Set V} (hK : Bornology.IsBounded K)
    {U : Submodule ℝ V} {n : ℕ} (hU : n < Module.rank ℝ U) {r : ℝ}
    (hr : ∀ x ∈ U, ‖x‖ ≤ r → x ∈ K) : r ≤ kolmogorovWidth K n := by
  obtain hr0 | hr0 := lt_or_ge r 0
  · exact hr0.le.trans (kolmogorovWidth_nonneg K n)
  refine le_kolmogorovWidth fun W hW ↦ ?_
  have : FiniteDimensional ℝ W :=
    Module.rank_lt_aleph0_iff.1 (hW.trans_lt Cardinal.natCast_lt_aleph0)
  have hdisj : ¬Disjoint U Wᗮ := fun h ↦
    ((U.rank_le_of_disjoint_orthogonal W h).trans hW).not_gt hU
  obtain ⟨x, hxU, hxW, hx⟩ : ∃ x ∈ U, x ∈ Wᗮ ∧ x ≠ 0 := by
    simpa [Submodule.disjoint_def] using hdisj
  -- The multiple `y` of `x` of norm `r` lies in `K` and is at distance `r` from `W`.
  have hy : ‖(r / ‖x‖) • x‖ = r := by
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hr0,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  have hdist : infDist ((r / ‖x‖) • x) (W : Set V) = r := by
    rw [← W.dist_starProjection_eq_infDist,
      W.starProjection_apply_eq_zero_iff.2 (Wᗮ.smul_mem _ hxW), dist_zero_right, hy]
  rw [← hdist]
  exact hK.infDist_le_iSup_infDist (hr _ (U.smul_mem _ hxU) hy.le) W

end TauCeti

namespace HilbertBasis

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : HilbertBasis ι ℝ V)
  {a : ι → ℝ}

/-- The **ellipsoid** with semi-axes `aᵢ` in the coordinates of the Hilbert basis `b`: the set of
the `x` with `∑ᵢ (xᵢ / aᵢ)² ≤ 1`, where the sum is required to converge. -/
def ellipsoid (a : ι → ℝ) : Set V :=
  {x | Summable (fun i ↦ (b.repr x i / a i) ^ 2) ∧ ∑' i, (b.repr x i / a i) ^ 2 ≤ 1}

/-- Membership in an ellipsoid. -/
theorem mem_ellipsoid_iff {x : V} :
    x ∈ b.ellipsoid a ↔
      Summable (fun i ↦ (b.repr x i / a i) ^ 2) ∧ ∑' i, (b.repr x i / a i) ^ 2 ≤ 1 :=
  Iff.rfl

/-- Membership in an ellipsoid, by finite partial sums. -/
theorem mem_ellipsoid_iff_forall_finset_sum_le {x : V} :
    x ∈ b.ellipsoid a ↔ ∀ s : Finset ι, ∑ i ∈ s, (b.repr x i / a i) ^ 2 ≤ 1 :=
  ⟨fun h s ↦ (h.1.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans h.2, fun h ↦
    ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) h,
      Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) h⟩⟩

/-- A vector whose coordinates are at most `C |xᵢ / aᵢ|`, for a point `x` of the ellipsoid, has norm
at most `C`. -/
private theorem norm_le_of_mem_ellipsoid {x y : V} {C : ℝ} (hC : 0 ≤ C)
    (hx : x ∈ b.ellipsoid a)
    (hy : ∀ i, |b.repr y i| ≤ C * |b.repr x i / a i|) : ‖y‖ ≤ C := by
  rw [← b.repr.norm_map y]
  refine lp.norm_le_of_forall_sum_le (by simp) hC fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
  calc ∑ i ∈ s, |b.repr y i| ^ 2 ≤ ∑ i ∈ s, C ^ 2 * (b.repr x i / a i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (b.repr x i / a i), ← mul_pow]
        gcongr
        exact hy i
    _ ≤ C ^ 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (sq_nonneg C) (b.mem_ellipsoid_iff_forall_finset_sum_le.1 hx s)

/-- **Compactness of ellipsoids.** An ellipsoid whose semi-axes `aᵢ ≠ 0` tend to `0` is compact. -/
theorem isCompact_ellipsoid (ha : ∀ i, a i ≠ 0) (h0 : Tendsto a cofinite (𝓝 0)) :
    IsCompact (b.ellipsoid a) := by
  have : CompleteSpace V :=
    (b.repr.isometry.isUniformInducing.completeSpace_congr b.repr.surjective).2 inferInstance
  -- The ellipsoid is contained in the image of the unit ball under a compact diagonal operator.
  let m : ℓ^∞(ι, ℝ) := ⟨a, memℓp_infty h0.norm.bddAbove_range_of_cofinite⟩
  refine (((b.isCompactOperator_diagonal_iff m).2 h0).totallyBounded_image_closedBall 1).subset
    (fun x hx ↦ ?_) |>.isCompact_of_isClosed ?_
  · have hy : Memℓp (fun i ↦ b.repr x i / a i) 2 := memℓp_gen (by simpa [div_pow] using hx.1)
    refine ⟨b.repr.symm ⟨_, hy⟩, ?_, b.repr.injective (lp.ext (funext fun i ↦ ?_))⟩
    · rw [mem_closedBall_zero_iff]
      exact b.norm_le_of_mem_ellipsoid zero_le_one hx (by simp)
    · simpa [m] using mul_div_cancel₀ _ (ha i)
  · -- It is the intersection of closed conditions on finitely many coordinates.
    have hK : b.ellipsoid a = ⋂ s : Finset ι, {x : V | ∑ i ∈ s, (b.repr x i / a i) ^ 2 ≤ 1} := by
      ext x
      rw [b.mem_ellipsoid_iff_forall_finset_sum_le]
      simp
    rw [hK]
    refine isClosed_iInter fun s ↦ isClosed_le ?_ continuous_const
    simp only [b.repr_apply_apply]
    fun_prop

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
      ((isBounded_closedBall (x := (0 : V)) (r := a 0)).subset fun x hx ↦ ?_) ?_ fun x hxU hx ↦ ?_
    · rw [mem_closedBall_zero_iff]
      refine b.norm_le_of_mem_ellipsoid (ha 0).le hx fun i ↦ ?_
      rw [hcoord x i]
      gcongr
      exact hanti i.zero_le
    · rw [b.rank_span_image (finite_Iic n), Set.ncard_eq_toFinset_card']
      exact_mod_cast (by simp : n < _)
    · exact b.mem_ellipsoid_iff_forall_finset_sum_le.2 fun s ↦
        b.sum_le_one_of_mem_span hanti hxU hx s

end HilbertBasis
