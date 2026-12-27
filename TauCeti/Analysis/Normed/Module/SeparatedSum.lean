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
points in each dyadic annulus. If the separation scale `δ` is positive and every point is at least
`δ` from the centre, inverse powers above the dimension are summable, with a bound depending
only on the dimension, exponent and `δ`. For natural exponents `p` the bound simplifies to
`(5 / δ)^p`. Consequently a sum over such a family, with terms bounded by inverse powers of the
distances, is close to its term at the centre (`HasSum.norm_sub_apply_le_of_separated`).
-/

open Finset Metric Module

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

public section

/-- For `δ > 0` and nonnegative real `p`, the sum of inverse powers of distances to `x`
over a `δ`-separated family indexed by `s`, at distances in `[δ * 2^k, δ * 2^(k+1)]`, is at
most `5^D / δ^p` times the `k`th power of `(1/2)^(p - D)`, where `D` is the real dimension. -/
theorem sum_dist_rpow_neg_le_of_dyadic_annulus {v : ι → E} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (s : Finset ι) (hsep : (s : Set ι).Pairwise fun i j ↦ δ ≤ dist (v i) (v j))
    {p : ℝ} (hp : 0 ≤ p) (k : ℕ)
    (hs : ∀ i ∈ s, δ * 2 ^ k ≤ dist (v i) x ∧ dist (v i) x ≤ δ * 2 ^ (k + 1)) :
    ∑ i ∈ s, dist (v i) x ^ (-p) ≤
      (5 : ℝ) ^ finrank ℝ E / δ ^ p * ((1 / 2 : ℝ) ^ (p - (finrank ℝ E : ℝ))) ^ k := by
  classical
  let D := finrank ℝ E
  have hinj : Set.InjOn v s := by
    intro i hi j hj hij
    by_contra hne
    exact hδ.not_ge (by simpa only [hij, dist_self] using hsep hi hj hne)
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hR := mul_pos hδ hpow
  have hc : (s.card : ℝ) ≤ (1 + 2 * (δ * 2 ^ (k + 1)) / δ) ^ D := by
    rw [← card_image_of_injOn hinj]
    apply card_le_of_le_dist_of_subset_closedBall (x := x) (by positivity) hδ
    · simpa only [← coe_image, Set.Pairwise, mem_coe] using
        Set.Pairwise.image (r := fun y z : E ↦ δ ≤ dist y z) (f := v) hsep
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact mem_closedBall.mpr (hs i hi).2
  have hc' : (s.card : ℝ) ≤ (5 * 2 ^ k) ^ D := by
    refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have heq : (2 : ℝ) * (δ * 2 ^ (k + 1)) / δ = 4 * 2 ^ k := by
      rw [pow_succ]
      field_simp
      ring
    rw [heq]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  calc
    ∑ i ∈ s, dist (v i) x ^ (-p) ≤ (s.card : ℝ) * (δ * 2 ^ k) ^ (-p) := by
      simpa only [nsmul_eq_mul] using
        s.sum_le_card_nsmul _ _ fun i hi ↦
          Real.rpow_le_rpow_of_nonpos hR (hs i hi).1 (neg_nonpos.mpr hp)
    _ ≤ (5 * 2 ^ k) ^ D * (δ * 2 ^ k) ^ (-p) := by gcongr
    _ = (5 : ℝ) ^ D / δ ^ p * (((2 : ℝ) ^ k) ^ (D : ℝ) * ((2 : ℝ) ^ k) ^ (-p)) := by
      rw [mul_pow, Real.rpow_natCast, Real.mul_rpow hδ.le hpow.le, Real.rpow_neg hδ.le,
        div_eq_mul_inv]
      ring
    _ = (5 : ℝ) ^ D / δ ^ p * ((2 : ℝ) ^ k) ^ ((D : ℝ) + -p) := by
      rw [Real.rpow_add (by positivity)]
    _ = (5 : ℝ) ^ D / δ ^ p * ((2 : ℝ) ^ ((D : ℝ) - p)) ^ k := by
      rw [sub_eq_add_neg, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    _ = _ := by rw [one_div, ← Real.rpow_neg_eq_inv_rpow, neg_sub]

/-- For `δ > 0`, a `δ`-separated family outside the open ball of radius `δ` about `x` has a
summable inverse-power distance function for real `p` greater than the real dimension `D`.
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
          sum_dist_rpow_neg_le_of_dyadic_annulus hδ _ (fun _ _ _ _ h ↦ hsep h) hp₀ j
            (fun i hi ↦ ?_)
        rw [← (mem_filter.mp hi).2]
        exact ⟨(le_div_iff₀' hδ).mp (hk i).1, ((div_lt_iff₀' hδ).mp (hk i).2).le⟩
      _ ≤ ∑' j : ℕ, (5 : ℝ) ^ D / δ ^ p * q ^ j :=
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left _).sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
  have hs := summable_of_sum_le (fun _ ↦ by positivity) hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound⟩

/-- For `δ > 0`, a `δ`-separated family at distance at least `δ` from `x` has a summable
inverse-power distance function for natural `p` above the real dimension. The unit gap
above the dimension allows the packing bound to be simplified to `(5 / δ)^p`. -/
theorem summable_and_tsum_inv_dist_pow_le_of_separated {v : ι → E} {x : E} {δ : ℝ}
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

/-- **A sum dominated by one of its terms**: let `f` have sum `K` and vanish off a set `S`, and let
`Y` send `S` away from the index `q₀` to an `m`-separated family in a real space of dimension
below `N`, at distance at least `m` from `x`. If `dist (Y q) x ^ N · ‖f q‖ ≤ C` on `S` away from
`q₀`, then `‖K - f q₀‖ ≤ C · (5 / m) ^ N`. -/
theorem _root_.HasSum.norm_sub_apply_le_of_separated {Q F : Type*} [SeminormedAddCommGroup F]
    {f : Q → F} {K : F} (hf : HasSum f K) {S : Set Q} (hS : ∀ q ∉ S, f q = 0) (q₀ : Q)
    (Y : Q → E) (x : E)
    {m : ℝ} (hm : 0 < m)
    (hsep : ∀ q ∈ S, q ≠ q₀ → ∀ q' ∈ S, q' ≠ q₀ → q ≠ q' → m ≤ dist (Y q) (Y q'))
    (hfar : ∀ q ∈ S, q ≠ q₀ → m ≤ dist (Y q) x) {N : ℕ} (hN : finrank ℝ E < N) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ q ∈ S, q ≠ q₀ → dist (Y q) x ^ N * ‖f q‖ ≤ C) :
    ‖K - f q₀‖ ≤ C * (5 / m) ^ N := by
  classical
  -- Remove the term at `q₀` and restrict to `S \ {q₀}`.
  set s : Set Q := {q | q ∈ S ∧ q ≠ q₀}
  have h1 : HasSum (Function.update f q₀ 0) (K - f q₀) := by
    simpa [neg_add_eq_sub] using hf.update q₀ 0
  have hsupp : Function.support (Function.update f q₀ 0) ⊆ s := fun q hq ↦ by
    by_cases h0 : q = q₀
    · subst h0
      simp at hq
    · rw [Function.mem_support, Function.update_of_ne h0] at hq
      exact ⟨by_contra fun h ↦ hq (hS q h), h0⟩
  have h2 : HasSum (fun q : s ↦ f q) (K - f q₀) := by
    rw [← hasSum_subtype_iff_of_support_subset hsupp] at h1
    convert h1 using 2 with q
    exact (Function.update_of_ne q.prop.2 _ _).symm
  -- Bound the terms by the packing bound for the separated points `Y q`.
  obtain ⟨hsum, hle⟩ := summable_and_tsum_inv_dist_pow_le_of_separated (v := fun q : s ↦ Y q)
    (x := x) hm (fun q q' hqq' ↦
      hsep q q.prop.1 q.prop.2 q' q'.prop.1 q'.prop.2 fun h ↦ hqq' (Subtype.ext h))
    (fun q ↦ hfar q q.prop.1 q.prop.2) hN
  refine (h2.norm_le_of_bounded (hsum.mul_left C).hasSum fun q ↦ ?_).trans ?_
  · have hpos : 0 < dist (Y q) x := hm.trans_le (hfar q q.prop.1 q.prop.2)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos N), mul_comm]
    exact hC q q.prop.1 q.prop.2
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hle hC0

end

end TauCeti
