/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Ellipsoid

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Ellipsoids in a Hilbert space

Let `b` be a Hilbert basis of a real or complex Hilbert space `V`, and let `xᵢ` denote the
coordinates of `x : V`. The **ellipsoid** with semi-axes `aᵢ` consists of the points satisfying
`∑ᵢ (‖xᵢ‖ / aᵢ)² ≤ 1`,
where the sum must converge.
A zero semi-axis leaves its coordinate unconstrained.
The ellipsoid is closed. If the semi-axes are nonzero, it is bounded
when they are bounded and compact when they tend to `0`.

For `V = ℓ²(ℕ, ℝ)` and its standard basis `HilbertBasis.ofRepr (LinearIsometryEquiv.refl _ _)`,
the coordinates of `x` are its entries `x i`.

## Main definitions

* `HilbertBasis.ellipsoid`: the ellipsoid with semi-axes `aᵢ` in the coordinates of `b`.

## Main results

* `HilbertBasis.mem_ellipsoid_iff`: the defining condition, and
  `HilbertBasis.mem_ellipsoid_iff_forall_finset_sum_le`, its form by finite partial sums.
* `HilbertBasis.smul_basis_mem_ellipsoid_iff`: the multiples of the basis vectors that lie in the
  ellipsoid.
* `HilbertBasis.neg_mem_ellipsoid_iff`, `HilbertBasis.smul_mem_ellipsoid`: ellipsoids are
  symmetric and balanced.
* `HilbertBasis.mem_ellipsoid_of_norm_le`: a vector lies in the ellipsoid if its norm is bounded
  by the semi-axis lengths on its support.
* `HilbertBasis.norm_le_of_mem_ellipsoid_of_forall_norm_repr_le`: for `x` in the ellipsoid
  and `C ≥ 0`, if `‖yᵢ‖ ≤ C |‖xᵢ‖ / aᵢ|` for every `i`, then `‖y‖ ≤ C`.
* `HilbertBasis.isClosed_ellipsoid`: ellipsoids are closed.
* `HilbertBasis.ellipsoid_subset_closedBall`, `HilbertBasis.isBounded_ellipsoid`: ellipsoids with
  nonzero bounded semi-axes are bounded.
* `HilbertBasis.isCompact_ellipsoid`: an ellipsoid is compact if all its semi-axes are nonzero
  and tend to `0`.
-/

public section

open Filter Metric Set
open scoped Topology ENNReal lp InnerProductSpace

namespace HilbertBasis

variable {ι 𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  (b : HilbertBasis ι 𝕜 V) {a : ι → ℝ}

/-- The **ellipsoid** with semi-axes `aᵢ` in the coordinates of the Hilbert basis `b`: the set of
the `x` with `∑ᵢ (‖xᵢ‖ / aᵢ)² ≤ 1`, where the sum is required to converge.
The intended semi-axes are nonzero. If `aᵢ = 0`, then `‖xᵢ‖ / aᵢ = 0` in Lean, so the condition
places no restriction on `xᵢ`. -/
def ellipsoid (a : ι → ℝ) : Set V :=
  {x | (fun i ↦ ‖b.repr x i‖) ∈ TauCeti.ellipsoid a⁻¹ 1}

/-- A vector belongs to the ellipsoid iff its coordinate norms belong to the weighted ellipsoid
with inverse semi-axes and radius one. -/
theorem mem_ellipsoid_iff_norm_repr_mem {x : V} :
    x ∈ b.ellipsoid a ↔ (fun i ↦ ‖b.repr x i‖) ∈ TauCeti.ellipsoid a⁻¹ 1 :=
  Iff.rfl

/-- Membership in an ellipsoid in terms of a convergent real sum. -/
theorem mem_ellipsoid_iff {x : V} :
    x ∈ b.ellipsoid a ↔
      Summable (fun i ↦ (‖b.repr x i‖ / a i) ^ 2) ∧ ∑' i, (‖b.repr x i‖ / a i) ^ 2 ≤ 1 := by
  rw [mem_ellipsoid_iff_norm_repr_mem, TauCeti.mem_ellipsoid]
  simp only [Pi.inv_apply, one_pow, div_eq_inv_mul, mul_pow]
  constructor
  · intro h
    have hs := ENNReal.summable_toReal (ne_of_lt (lt_of_le_of_lt h ENNReal.ofReal_lt_top))
    simp only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at h
    exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
    exact ENNReal.ofReal_le_ofReal h

/-- For real scalars one can square the signed coordinate ratios directly. -/
theorem mem_ellipsoid_iff_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : HilbertBasis ι ℝ E) {x : E} :
    x ∈ e.ellipsoid a ↔
      Summable (fun i ↦ (e.repr x i / a i) ^ 2) ∧ ∑' i, (e.repr x i / a i) ^ 2 ≤ 1 := by
  simp only [mem_ellipsoid_iff, Real.norm_eq_abs, div_pow, sq_abs]

/-- Membership in an ellipsoid, by finite partial sums. -/
theorem mem_ellipsoid_iff_forall_finset_sum_le {x : V} :
    x ∈ b.ellipsoid a ↔ ∀ s : Finset ι, ∑ i ∈ s, (‖b.repr x i‖ / a i) ^ 2 ≤ 1 := by
  rw [mem_ellipsoid_iff]
  exact ⟨fun h s ↦ (h.1.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans h.2, fun h ↦
    ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) h,
      Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) h⟩⟩

/-- The origin lies in every ellipsoid. -/
@[simp]
theorem zero_mem_ellipsoid : (0 : V) ∈ b.ellipsoid a := by
  rw [mem_ellipsoid_iff_norm_repr_mem, show (fun i ↦ ‖b.repr 0 i‖) = 0 by ext; simp]
  exact TauCeti.zero_mem_ellipsoid a⁻¹ 1

/-- Ellipsoids are nonempty. -/
@[simp]
theorem nonempty_ellipsoid : (b.ellipsoid a).Nonempty :=
  ⟨0, b.zero_mem_ellipsoid⟩

/-- Ellipsoids are symmetric about the origin. -/
@[simp]
theorem neg_mem_ellipsoid_iff {x : V} : -x ∈ b.ellipsoid a ↔ x ∈ b.ellipsoid a := by
  simp [mem_ellipsoid_iff_norm_repr_mem]

/-- Negating all semi-axes simultaneously leaves the ellipsoid unchanged. -/
@[simp]
theorem ellipsoid_neg : b.ellipsoid (-a) = b.ellipsoid a := by
  ext x
  rw [mem_ellipsoid_iff_norm_repr_mem, mem_ellipsoid_iff_norm_repr_mem,
    show (-a)⁻¹ = -(a⁻¹) by ext; simp, TauCeti.ellipsoid_neg_left]

/-- Ellipsoids are balanced: they are stable under scalars of norm at most `1`. -/
theorem smul_mem_ellipsoid {c : 𝕜} (hc : ‖c‖ ≤ 1) {x : V} (hx : x ∈ b.ellipsoid a) :
    c • x ∈ b.ellipsoid a := by
  rw [mem_ellipsoid_iff_forall_finset_sum_le] at hx ⊢
  intro s
  calc ∑ i ∈ s, (‖b.repr (c • x) i‖ / a i) ^ 2 =
      ‖c‖ ^ 2 * ∑ i ∈ s, (‖b.repr x i‖ / a i) ^ 2 := by
        simp [norm_mul, Finset.mul_sum, mul_div_assoc, mul_pow]
    _ ≤ ∑ i ∈ s, (‖b.repr x i‖ / a i) ^ 2 :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hc)
    _ ≤ 1 := hx s

/-- A multiple `c • b i` of a basis vector lies in the ellipsoid exactly when `(‖c‖ / aᵢ)² ≤ 1`. -/
@[simp]
theorem smul_basis_mem_ellipsoid_iff {c : 𝕜} {i : ι} :
    c • b i ∈ b.ellipsoid a ↔ (‖c‖ / a i) ^ 2 ≤ 1 := by
  classical
  have h (j : ι) : (‖b.repr (c • b i) j‖ / a j) ^ 2 = if j = i then (‖c‖ / a i) ^ 2 else 0 := by
    obtain rfl | hj := eq_or_ne j i
    · simp [b.repr_self]
    · simp [b.repr_self, hj]
  simp only [mem_ellipsoid_iff, h, tsum_ite_eq, and_iff_right_iff_imp]
  exact fun _ ↦ (hasSum_ite_eq i _).summable

/-- A vector lies in the ellipsoid if its norm is at most the length of each semi-axis
on which it has a nonzero coordinate. -/
theorem mem_ellipsoid_of_norm_le {x : V} (h : ∀ i, b.repr x i ≠ 0 → ‖x‖ ≤ |a i|) :
    x ∈ b.ellipsoid a := by
  obtain rfl | hx := eq_or_ne x 0
  · exact b.zero_mem_ellipsoid
  refine b.mem_ellipsoid_iff_forall_finset_sum_le.2 fun s ↦ ?_
  have hsum := lp.sum_rpow_le_norm_rpow (p := 2) (by simp) (b.repr x) s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] at hsum
  calc ∑ i ∈ s, (‖b.repr x i‖ / a i) ^ 2 ≤ ∑ i ∈ s, ‖b.repr x i‖ ^ 2 / ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain hi | hi := eq_or_ne (b.repr x i) 0
        · simp [hi]
        rw [div_pow, ← sq_abs (a i)]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (norm_pos_iff.2 hx) _)
          (pow_le_pow_left₀ (norm_nonneg _) (h i hi) _)
    _ ≤ 1 := by
        rw [← Finset.sum_div]
        exact div_le_one_of_le₀ hsum (sq_nonneg _)

/-- For a point `x` of the ellipsoid and `C ≥ 0`, if `‖yᵢ‖ ≤ C |‖xᵢ‖ / aᵢ|` for every coordinate,
then `‖y‖ ≤ C`. -/
theorem norm_le_of_mem_ellipsoid_of_forall_norm_repr_le {x y : V} {C : ℝ} (hC : 0 ≤ C)
    (hx : x ∈ b.ellipsoid a)
    (hy : ∀ i, ‖b.repr y i‖ ≤ C * |‖b.repr x i‖ / a i|) : ‖y‖ ≤ C := by
  rw [← b.repr.norm_map y]
  refine lp.norm_le_of_forall_sum_le (by simp) hC fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc ∑ i ∈ s, ‖b.repr y i‖ ^ 2 ≤ ∑ i ∈ s, C ^ 2 * (‖b.repr x i‖ / a i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (‖b.repr x i‖ / a i), ← mul_pow]
        gcongr
        exact hy i
    _ ≤ C ^ 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (sq_nonneg C) (b.mem_ellipsoid_iff_forall_finset_sum_le.1 hx s)

/-- For `C ≥ 0`, the distance from an ellipsoid point to a coordinate span is at most `C`
if the remaining semi-axes are nonzero and have absolute value at most `C`. -/
theorem infDist_span_image_le_of_mem_ellipsoid {s : Set ι} {x : V}
    (hx : x ∈ b.ellipsoid a) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i ∉ s, 0 < |a i| ∧ |a i| ≤ C) :
    infDist x (Submodule.span 𝕜 (b '' s) : Set V) ≤ C := by
  have : CompleteSpace V := b.completeSpace
  rw [← infDist_closure, ← Submodule.topologicalClosure_coe,
    ← Submodule.dist_starProjection_eq_infDist, ← b.projection_eq_starProjection, dist_eq_norm]
  refine b.norm_le_of_mem_ellipsoid_of_forall_norm_repr_le hC hx fun i ↦ ?_
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, repr_projection]
  by_cases hi : i ∈ s
  · simpa [hi] using mul_nonneg hC (abs_nonneg (‖b.repr x i‖ / a i))
  · obtain ⟨hpos, hle⟩ := ha i hi
    rw [indicator_of_notMem hi, sub_zero, abs_div, abs_norm]
    exact (mul_div_cancel₀ _ hpos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right hle (by positivity))

/-- **Ellipsoids are closed**, for arbitrary `aᵢ`, including `0`. -/
theorem isClosed_ellipsoid : IsClosed (b.ellipsoid a) := by
  -- The ellipsoid is the intersection of closed conditions on finitely many coordinates.
  have hK : b.ellipsoid a = ⋂ s : Finset ι, {x : V | ∑ i ∈ s, (‖b.repr x i‖ / a i) ^ 2 ≤ 1} := by
    ext x
    rw [b.mem_ellipsoid_iff_forall_finset_sum_le]
    simp
  rw [hK]
  refine isClosed_iInter fun s ↦ isClosed_le ?_ continuous_const
  simp only [b.repr_apply_apply]
  fun_prop

/-- For `C ≥ 0`, an ellipsoid with nonzero semi-axes of absolute value at most `C` lies in
the closed ball of radius `C` about zero. -/
theorem ellipsoid_subset_closedBall {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, a i ≠ 0)
    (haC : ∀ i, |a i| ≤ C) : b.ellipsoid a ⊆ closedBall 0 C := fun x hx ↦ by
  rw [mem_closedBall_zero_iff]
  simpa using b.infDist_span_image_le_of_mem_ellipsoid (s := ∅) hx hC
    (fun i _ ↦ ⟨abs_pos.mpr (ha i), haC i⟩)

/-- An ellipsoid with nonzero and bounded semi-axes is bounded. -/
theorem isBounded_ellipsoid (ha : ∀ i, a i ≠ 0) (hbd : BddAbove (range fun i ↦ |a i|)) :
    Bornology.IsBounded (b.ellipsoid a) := by
  obtain ⟨C, hC⟩ := hbd
  exact isBounded_closedBall.subset (b.ellipsoid_subset_closedBall (le_max_right C 0) ha
    fun i ↦ (hC (mem_range_self i)).trans (le_max_left C 0))

/-- **Compactness of ellipsoids.** An ellipsoid whose semi-axes `aᵢ ≠ 0` tend to `0` is compact. -/
theorem isCompact_ellipsoid (ha : ∀ i, a i ≠ 0) (h0 : Tendsto a cofinite (𝓝 0)) :
    IsCompact (b.ellipsoid a) := by
  have : CompleteSpace V := b.completeSpace
  -- The ellipsoid is contained in the image of the unit ball under a compact diagonal operator.
  have ht : Tendsto (fun i ↦ (a i : 𝕜)) cofinite (𝓝 0) := by
    simpa using h0.ofReal' (K := 𝕜)
  let m : ℓ^∞(ι, 𝕜) := ⟨_, memℓp_infty ht.norm.bddAbove_range_of_cofinite⟩
  refine (((b.isCompactOperator_diagonal_iff m).2 ht).totallyBounded_image_closedBall 1).subset
    (fun x hx ↦ ?_) |>.isCompact_of_isClosed b.isClosed_ellipsoid
  have hy : Memℓp (fun i ↦ b.repr x i / (a i : 𝕜)) 2 := by
    apply memℓp_gen
    simpa [norm_div, div_pow] using (b.mem_ellipsoid_iff.mp hx).1
  refine ⟨b.repr.symm ⟨_, hy⟩, ?_, b.repr.injective (lp.ext (funext fun i ↦ ?_))⟩
  · rw [mem_closedBall_zero_iff]
    exact b.norm_le_of_mem_ellipsoid_of_forall_norm_repr_le zero_le_one hx
      (by simp [norm_div, abs_div])
  · simpa [m] using mul_div_cancel₀ (b.repr x i) (RCLike.ofReal_ne_zero.mpr (ha i))

end HilbertBasis
