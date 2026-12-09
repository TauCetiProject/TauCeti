/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Inverse powers of distances to separated points

In a finite-dimensional real normed space, volumetric packing bounds the number of separated
points in each dyadic annulus. Inverse powers above the dimension are therefore summable,
with a bound that depends only on the dimension, exponent and separation. If every pair of
distinct points is at least `d²` apart and the distinguished point is within `d` of the centre,
then for `d ≥ 10` the contribution of all other points to the normalized inverse-power sum
is at most `10 / d` for natural exponents above the dimension.

The latter estimate is the packing step in `New.Exchange.norm_poincare_period_sub_le` in
[`New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean`][short-proof] of lsernau/grh-lean.
It is used there to sum the nonidentity terms of a period of a deep-level Poincaré series.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
-/

open Finset Metric Module

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inverse-power contribution of a finite dyadic annulus is bounded by a geometric term. -/
private theorem sum_dist_rpow_neg_le_of_dyadic_annulus {v : ι → E} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hsep : Pairwise fun i j ↦ δ ≤ dist (v i) (v j)) (s : Finset ι) {p : ℝ}
    (hp : 0 ≤ p) (k : ℕ)
    (hs : ∀ i ∈ s, δ * 2 ^ k ≤ dist (v i) x ∧ dist (v i) x < δ * 2 ^ (k + 1)) :
    ∑ i ∈ s, dist (v i) x ^ (-p) ≤
      (5 : ℝ) ^ finrank ℝ E / δ ^ p * ((1 / 2 : ℝ) ^ (p - (finrank ℝ E : ℝ))) ^ k := by
  classical
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    exact hδ.not_ge (by simpa only [hij, dist_self] using hsep hne)
  have hR : 0 < δ * (2 : ℝ) ^ k := by positivity
  have hc : (s.card : ℝ) ≤ (1 + 2 * (δ * 2 ^ (k + 1)) / δ) ^ finrank ℝ E := by
    rw [← card_image_of_injective s hinj]
    apply card_le_of_le_dist_of_subset_closedBall (x := x) (by positivity) hδ
    · rintro _ hy _ hz hyz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      exact hsep (ne_of_apply_ne v hyz)
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact mem_closedBall.mpr (hs i hi).2.le
  have hc' : (s.card : ℝ) ≤ (5 * 2 ^ k) ^ finrank ℝ E := by
    refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have heq : (2 : ℝ) * (δ * 2 ^ (k + 1)) / δ = 4 * 2 ^ k := by
      rw [pow_succ]
      field_simp
      ring
    rw [heq]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  calc
    ∑ i ∈ s, dist (v i) x ^ (-p) ≤ ∑ _i ∈ s, (δ * 2 ^ k) ^ (-p) :=
      sum_le_sum fun i hi ↦ Real.rpow_le_rpow_of_nonpos hR (hs i hi).1 (neg_nonpos.mpr hp)
    _ = (s.card : ℝ) * (δ * 2 ^ k) ^ (-p) := by simp [nsmul_eq_mul]
    _ ≤ (5 * 2 ^ k) ^ finrank ℝ E * (δ * 2 ^ k) ^ (-p) := by gcongr
    _ = _ := by
      let D := finrank ℝ E
      have htail : ((1 / 2 : ℝ) ^ (p - (D : ℝ))) ^ k = ((2 : ℝ) ^ k) ^ ((D : ℝ) - p) := by
        rw [one_div, ← Real.rpow_neg_eq_inv_rpow, neg_sub, Real.rpow_pow_comm (by norm_num)]
      rw [htail, Real.rpow_sub (by positivity), Real.rpow_natCast,
        Real.mul_rpow hδ.le (by positivity), Real.rpow_neg hδ.le, Real.rpow_neg (by positivity),
        mul_pow]
      simp only [div_eq_mul_inv]
      ring

public section

/-- A `δ`-separated family outside the open ball of radius `δ` about `x` has a summable
inverse-power distance function for real `p` greater than the real dimension `D`.
The bound is `5^D / δ^p` times the sum of the geometric series with ratio `(1/2)^(p - D)`.
The points need not belong to a lattice. -/
theorem summable_and_tsum_dist_rpow_neg_le_of_separated {v : ι → E} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hsep : Pairwise fun i j ↦ δ ≤ dist (v i) (v j))
    (hr : ∀ i, δ ≤ dist (v i) x) {p : ℝ} (hp : (finrank ℝ E : ℝ) < p) :
    Summable (fun i ↦ dist (v i) x ^ (-p)) ∧
      ∑' i, dist (v i) x ^ (-p) ≤
        (5 : ℝ) ^ finrank ℝ E / δ ^ p * (1 - (1 / 2 : ℝ) ^ (p - (finrank ℝ E : ℝ)))⁻¹ := by
  classical
  let D := finrank ℝ E
  let q : ℝ := (1 / 2) ^ (p - (D : ℝ))
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hp)
  have hp₀ : 0 ≤ p := (Nat.cast_nonneg _).trans hp.le
  choose k hk using fun i ↦ exists_nat_pow_near ((one_le_div hδ).mpr (hr i))
    (one_lt_two : (1 : ℝ) < 2)
  have hbound (s : Finset ι) : ∑ i ∈ s, dist (v i) x ^ (-p) ≤ (5 : ℝ) ^ D / δ ^ p * (1 - q)⁻¹ := by
    rw [← sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem k hi)]
    calc
      _ ≤ ∑ j ∈ s.image k, (5 : ℝ) ^ D / δ ^ p * q ^ j := by
        refine sum_le_sum fun j _ ↦
          sum_dist_rpow_neg_le_of_dyadic_annulus hδ hsep _ hp₀ j (fun i hi ↦ ?_)
        rw [← (mem_filter.mp hi).2]
        exact ⟨(le_div_iff₀' hδ).mp (hk i).1, (div_lt_iff₀' hδ).mp (hk i).2⟩
      _ ≤ ∑' j : ℕ, (5 : ℝ) ^ D / δ ^ p * q ^ j :=
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left _).sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
  have hs := summable_of_sum_le (fun _ ↦ by positivity) hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound⟩

/-- For natural exponents strictly above the dimension, the geometric sum is at most two,
so the packing bound simplifies to `(5 / δ)^p`. -/
private theorem summable_and_tsum_inv_dist_pow_le_of_separated {v : ι → E} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hsep : Pairwise fun i j ↦ δ ≤ dist (v i) (v j))
    (hr : ∀ i, δ ≤ dist (v i) x) {p : ℕ} (hp : finrank ℝ E < p) :
    Summable (fun i ↦ (dist (v i) x)⁻¹ ^ p) ∧
      ∑' i, (dist (v i) x)⁻¹ ^ p ≤ (5 / δ) ^ p := by
  let D := finrank ℝ E
  let q : ℝ := (1 / 2) ^ ((p : ℝ) - (D : ℝ))
  obtain ⟨hs, hsum⟩ := summable_and_tsum_dist_rpow_neg_le_of_separated hδ hsep hr
    (p := (p : ℝ)) (by exact_mod_cast hp)
  simp only [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast] at hs hsum
  have hgap : 1 ≤ (p : ℝ) - (D : ℝ) := by
    have h : (D : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hq : q ≤ 1 / 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hgap
  have hgeom : (1 - q)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hs, hsum.trans ?_⟩
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  calc
    _ ≤ (5 : ℝ) ^ D * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 5 ^ (D + 1) := by rw [pow_succ]; gcongr; norm_num
    _ ≤ 5 ^ p := pow_le_pow_right₀ (by norm_num) hp

/-- If distinct points are at least `d²` apart, the distinguished point is within `d` of `x`, and
`d ≥ 10`, the sum of `(d / dist (v i) x)^p` away from the distinguished point converges
and is at most `10 / d` for `p` exceeding the real dimension. -/
theorem summable_and_tsum_div_dist_pow_le_of_separated {v : ι → E} {x : E} {base : ι} {d : ℝ}
    (hd : 10 ≤ d) (hsep : Pairwise fun i j ↦ d ^ 2 ≤ dist (v i) (v j))
    (hbase : dist (v base) x ≤ d) {p : ℕ} (hp : finrank ℝ E < p) :
    Summable (fun i : {i // i ≠ base} ↦ (d / dist (v i) x) ^ p) ∧
      ∑' i : {i // i ≠ base}, (d / dist (v i) x) ^ p ≤ 10 / d := by
  have hd₀ : 0 < d := by linarith
  have hhalf : 0 < d ^ 2 / 2 := by positivity
  have hsep' : Pairwise fun i j : {i // i ≠ base} ↦ d ^ 2 / 2 ≤ dist (v i) (v j) :=
    fun i j hij ↦ (half_le_self (sq_nonneg d)).trans (hsep (mt Subtype.ext hij))
  have hr (i : {i // i ≠ base}) : d ^ 2 / 2 ≤ dist (v i) x := by
    have h := (hsep i.property).trans (dist_triangle_right (v i) (v base) x)
    have hlarge : 0 ≤ d - 2 := by linarith
    nlinarith only [h, hbase, mul_nonneg hd₀.le hlarge]
  obtain ⟨hs, hsum⟩ := summable_and_tsum_inv_dist_pow_le_of_separated hhalf hsep' hr hp
  simp only [div_eq_mul_inv d, mul_pow]
  refine ⟨hs.mul_left _, ?_⟩
  calc
    _ = d ^ p * ∑' i : {i // i ≠ base}, (dist (v i) x)⁻¹ ^ p := tsum_mul_left
    _ ≤ d ^ p * (5 / (d ^ 2 / 2)) ^ p := by gcongr
    _ = (10 / d) ^ p := by rw [← mul_pow]; congr 1; field_simp; ring
    _ ≤ 10 / d := pow_le_of_le_one (by positivity) ((div_le_one hd₀).mpr hd) (by omega)

end

end TauCeti
