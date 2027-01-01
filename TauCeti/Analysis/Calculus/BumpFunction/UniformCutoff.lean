/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Cutoffs whose derivatives are bounded uniformly in the set

For a set `A` in a finite-dimensional real normed space and `δ > 0` there is a smooth function that
is at least `1` on `A` and is supported in the `δ`-neighbourhood of `A`. This file records that the
derivatives of the cutoff can be bounded by a constant that depends only on `δ`, on the order and
on a bounded set containing `A`, and not on `A`.

The cutoff is a sum of translates of one bump function. The centres are those points of a fixed
finite `δ / 4`-net of the bounded set that are within `δ / 4` of `A`, so the number of summands
is bounded independently of `A`. The sum is not normalized: it is at least `1` on `A`, but it may
exceed `1`. That is what is needed when a nonnegative cutoff only has to dominate the indicator
of `A`.

The second cutoff is equal to `1` on `A` and takes values in `[0, 1]`. It is the mollification of a
Lipschitz function of the distance to `A`, so its first derivative is bounded by `4 / δ`, for every
set `A`, bounded or not.

## Main statements

* `Bornology.IsBounded.exists_forall_contDiff_cutoff_thickening`: the uniform cutoff.
* `TauCeti.exists_contDiff_cutoff_thickening`: the cutoff equal to `1` on the set, with first
  derivative at most `4 / δ`.
-/

public section

open Set Metric
open scoped ContDiff

/-- **Uniform cutoffs.** Let `K` be a bounded set in a finite-dimensional real normed space, let
`δ > 0` and `N : ℕ`. There is a constant `D` such that every subset `A` of `K` has a nonnegative
smooth compactly supported cutoff `χ` which is at least `1` on `A`, has topological support in the
open `δ`-neighbourhood of `A`, and has all its derivatives of order at most `N` bounded by `D`. -/
theorem Bornology.IsBounded.exists_forall_contDiff_cutoff_thickening {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A ⊆ K, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ A, 1 ≤ χ x) ∧ tsupport χ ⊆ thickening δ A ∧
      ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ D := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  let β : ContDiffBump (0 : E) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset E, K ⊆ ⋃ p ∈ F, ball p (δ / 4) := by
    obtain ⟨F, hFfin, hF⟩ := totallyBounded_iff.1
      (hK.isCompact_closure.totallyBounded.subset subset_closure) (δ / 4) (by positivity)
    exact ⟨hFfin.toFinset, by simpa using hF⟩
  obtain ⟨B, hB0, hB⟩ := β.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff (𝕜 := ℝ)
    (n := N) β.contDiff
  refine ⟨F.card * B, by positivity, fun A hAK => ?_⟩
  -- Only the centres close to `A` are used.
  let G : Finset E := F.filter fun p => p ∈ thickening (δ / 4) A
  have hsupp (p : E) : tsupport (fun x => β (x - p)) ⊆ closedBall p (δ / 2) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have hx' : x - p ∈ Function.support β := by simpa only [Function.mem_support] using hx
    rw [β.support_eq] at hx'
    exact ball_subset_closedBall (by simpa [dist_eq_norm, β] using hx')
  have hcont (p : E) : ContDiff ℝ ∞ fun x => β (x - p) :=
    β.contDiff.comp (contDiff_id.sub contDiff_const)
  have htsupp : tsupport (fun x => ∑ p ∈ G, β (x - p)) ⊆ ⋃ p ∈ G, closedBall p (δ / 2) := by
    refine closure_minimal (fun x hx => ?_) (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact mem_iUnion₂.2 ⟨p, hp, hsupp p (subset_tsupport _ hne)⟩
  refine ⟨fun x => ∑ p ∈ G, β (x - p), ContDiff.sum fun p _ => hcont p, ?_,
    fun x => Finset.sum_nonneg fun p _ => β.nonneg, fun x hx => ?_, fun x hx => ?_,
    fun j hj x => ?_⟩
  · exact (G.isCompact_biUnion fun p _ => isCompact_closedBall p (δ / 2)).of_isClosed_subset
      (isClosed_tsupport _) htsupp
  · obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.1 (hF (hAK hx))
    have hpG : p ∈ G := Finset.mem_filter.2 ⟨hpF, mem_thickening_iff.2 ⟨x, hx, mem_ball'.1 hxp⟩⟩
    have hone : β (x - p) = 1 := β.one_of_mem_closedBall
      (by simpa [dist_eq_norm, β] using (mem_ball.1 hxp).le)
    exact hone ▸ Finset.single_le_sum (f := fun q => β (x - q)) (fun q _ => β.nonneg) hpG
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (htsupp hx)
    obtain ⟨a, ha, hpa⟩ := mem_thickening_iff.1 (Finset.mem_filter.1 hp).2
    refine mem_thickening_iff.2 ⟨a, ha, (dist_triangle x p a).trans_lt ?_⟩
    linarith [mem_closedBall.1 hxp]
  · rw [iteratedFDeriv_sum fun p _ => (hcont p).of_le (by simp), Finset.sum_apply]
    calc ‖∑ p ∈ G, iteratedFDeriv ℝ j (fun x => β (x - p)) x‖ ≤ ∑ _p ∈ G, B :=
          norm_sum_le_of_le _ fun p _ => by
            simpa only [iteratedFDeriv_comp_sub] using hB j hj (x - p)
      _ = G.card * B := by simp
      _ ≤ F.card * B := by gcongr; exact F.filter_subset _

namespace TauCeti

open MeasureTheory
open scoped Convolution NNReal

/-- **Cutoffs at distance `δ`.** For every set `A` in a finite-dimensional real normed space and
every `δ > 0` there is a smooth function with values in `[0, 1]` which is equal to `1` on `A`, has
topological support in the open `δ`-neighbourhood of `A`, and has derivative of norm at most
`4 / δ`. -/
theorem exists_contDiff_cutoff_thickening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Set E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧ EqOn χ 1 A ∧
      tsupport χ ⊆ thickening δ A ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ 4 / δ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, contDiff_const, by simp, by simp, by simp, fun x => by
      simpa using (by positivity : 0 ≤ 4 / δ)⟩
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
  -- `h` is `1` at distance at most `δ / 4` from `A` and `0` at distance at least `δ / 2`.
  let h : E → ℝ := fun x => max 0 (min 1 (2 - 4 / δ * infDist x A))
  have hL : LipschitzWith (4 / δ).toNNReal h := by
    refine ((LipschitzWith.of_dist_le_mul fun x y => ?_).const_min 1).const_max 0
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, sub_sub_sub_cancel_left, ← mul_sub,
      abs_mul, abs_of_pos (by positivity), ← Real.dist_eq, dist_comm]
    gcongr
    simpa using (lipschitz_infDist_pt A).dist_le_mul x y
  have hh (x : E) : h x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hnear {x : E} (hx : infDist x A ≤ δ / 4) : h x = 1 := by
    have : 4 / δ * infDist x A ≤ 1 := by
      calc 4 / δ * infDist x A ≤ 4 / δ * (δ / 4) := by gcongr
        _ = 1 := by field_simp
    simp only [h]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hfar {x : E} (hx : δ / 2 ≤ infDist x A) : h x = 0 := by
    have : 2 ≤ 4 / δ * infDist x A := by
      calc (2 : ℝ) = 4 / δ * (δ / 2) := by field_simp; norm_num
        _ ≤ 4 / δ * infDist x A := by gcongr
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h,
    φ.contDiff_normed_convolution hL.continuous.locallyIntegrable,
    fun x => φ.normed_convolution_mem_Icc hL.continuous.locallyIntegrable
      (ae_of_all _ hh) x, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [φ.normed_convolution_eq_right (g := h) (x₀ := x) fun y hy => ?_]
    · exact hnear (by rw [infDist_zero_of_mem hx]; positivity)
    · have hy' : infDist y A ≤ δ / 4 := (infDist_le_dist_of_mem hx).trans (mem_ball.1 hy).le
      rw [hnear hy', hnear (by rw [infDist_zero_of_mem hx]; positivity)]
  · have hs : tsupport h ⊆ {y | infDist y A ≤ δ / 2} :=
      closure_minimal (fun y hy => by_contra fun hn => hy (hfar (not_le.1 hn).le))
        (isClosed_le (continuous_infDist_pt A) continuous_const)
    have hx' := cthickening_mono (le_refl (δ / 4)) _
      (φ.tsupport_normed_convolution_subset_cthickening hx)
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1
      (cthickening_subset_thickening' (by positivity) (by linarith : δ / 4 < 3 * δ / 8) _ hx')
    refine (mem_thickening_iff_infDist_lt hA).2 ?_
    have hyA : infDist y A ≤ δ / 2 := hs hy
    linarith [infDist_le_infDist_add_dist (s := A) (x := x) (y := y)]
  · simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ 4 / δ)] using
      norm_fderiv_le_of_lipschitz ℝ (hL.normed_convolution φ (μ := μ)) (x₀ := x)

end TauCeti
