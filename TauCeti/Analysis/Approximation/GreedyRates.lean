/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Approximation.KolmogorovWidth

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Volume
import TauCeti.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The product inequality for the weak greedy algorithm

In a real inner product space, the errors `σ_n = TauCeti.greedyError K g n` of a weak greedy
sequence `g` for a bounded set `K` with constant `γ > 0` are controlled by the Kolmogorov widths
`d_m = TauCeti.kolmogorovWidth K m` through the product inequality of DeVore, Petrova and
Wojtaszczyk: for `N ≥ 0` and `m ≤ k`,

`∏_{i=1}^k σ_(N+i)² ≤ γ^(-2k) (k/m)^m (k/(k-m))^(k-m) σ_(N+1)^(2m) d_m^(2(k-m))`.

It is the comparison between greedy errors and widths behind the greedy rates of Cohen and
DeVore: taking `N = 0` and using that the greedy errors are nonincreasing turns it into bounds of
`σ_n` by powers of `d_0` and `d_m`, through which polynomial and exponential decay of the widths
transfers to the greedy errors.

The proof projects the `k` greedy elements `g_(N+1), …, g_(N+k)` onto the orthogonal complement
of the greedy space `V_(N+1)`. The Gram–Schmidt vectors of the projected family are at least as
long as the distances `dist(g_(N+i), V_(N+i)) ≥ γ σ_(N+i)`, the projected vectors have norm at most
`σ_(N+1)`, and they lie within distance `d_m + ε` of the projection of a subspace of rank at most
`m`. The volume bound `InnerProductSpace.prod_norm_gramSchmidt_sq_le` then gives the inequality
with `d_m + ε`, and `ε → 0` gives it with `d_m`.

## Main results

* `TauCeti.prod_greedyError_sq_le`: the product inequality.
* `TauCeti.greedyError_add_le_widths`: the shifted bound in terms of `σ_(N+1)` and `d_m`.
* `TauCeti.greedyError_le_widths`: `σ_k ≤ √2 γ⁻¹ d_0^(m/k) d_m^((k-m)/k)` for `0 < m < k`.
* `TauCeti.greedyError_two_mul_le`: `σ_(2n) ≤ γ⁻¹ √(2 d_0 d_n)` for bounded `K` and `γ > 0`.

## References

* R. DeVore, G. Petrova and P. Wojtaszczyk, *Greedy algorithms for reduced bases in Banach
  spaces*, Constructive Approximation 37 (2013), 455–466.
* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), Theorem 8.3, (8.21), p. 138, and Corollary 8.4 (i), (8.26), p. 139.
* The statement of `greedyError_two_mul_le` follows `NASC.weak_greedy_error_two_mul_le` in
  B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC),
  `NASC/ModelReduction/GreedyApproximation.lean`; the proof here is independent.
-/

public section

open Filter Metric Set Submodule InnerProductSpace
open scoped Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Project the terms `g (n₀ + i)` of a sequence onto the orthogonal complement of the greedy space
`V_(n₀)`. The distance from `g (n₀ + i)` to the greedy space `V_(n₀ + i)` is at most the norm of
the `i`-th Gram–Schmidt vector of the projected family: that vector differs from `g (n₀ + i)` by
the projection of `g (n₀ + i)` to `V_(n₀)` plus a combination of the earlier projected terms, all of
which lie in `V_(n₀ + i)`. -/
private theorem infDist_greedySpace_le_norm_gramSchmidt (g : ℕ → V) (n₀ : ℕ) {k : ℕ}
    (i : Fin k) :
    infDist (g (n₀ + i)) (greedySpace g (n₀ + i) : Set V) ≤
      ‖gramSchmidt ℝ (fun j : Fin k ↦ (greedySpace g n₀)ᗮ.starProjection (g (n₀ + j))) i‖ := by
  set U := greedySpace g n₀
  set h : Fin k → V := fun j ↦ Uᗮ.starProjection (g (n₀ + j))
  have hU : U ≤ greedySpace g (n₀ + i) := monotone_greedySpace g (Nat.le_add_right _ _)
  -- The Gram–Schmidt step subtracts from `h i` a vector `y` in the span of the earlier `h j`.
  set y := h i - gramSchmidt ℝ h i
  have hy : y ∈ span ℝ (h '' Iio i) := sub_gramSchmidt_mem_span_Iio h i
  have hspan : span ℝ (h '' Iio i) ≤ greedySpace g (n₀ + i) := by
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [h, starProjection_orthogonal_val]
    exact sub_mem (mem_greedySpace_of_lt (by simpa using hj))
      (hU (starProjection_apply_mem U _))
  have hmem : U.starProjection (g (n₀ + i)) + y ∈ greedySpace g (n₀ + i) :=
    add_mem (hU (starProjection_apply_mem U _)) (hspan hy)
  refine (infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [dist_eq_norm]
  congr 1
  simp only [y, h, starProjection_orthogonal_val]
  abel

/-- The product inequality with `d_m` replaced by any `c` such that some subspace `H` of rank at
most `m` is within distance less than `c` of every point of `K`. -/
private theorem prod_greedyError_sq_le_of_forall_infDist_lt {K : Set V}
    (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g)
    (N : ℕ) {k m : ℕ} (hmk : m ≤ k) {H : Submodule ℝ V} (hH : Module.rank ℝ H ≤ m) {c : ℝ}
    (hHK : ∀ v ∈ K, infDist v (H : Set V) < c) :
    ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 ≤
      γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
        greedyError K g (N + 1) ^ (2 * m) * c ^ (2 * (k - m)) := by
  have hg' := isWeakGreedy_iff.1 hg
  set U := greedySpace g (N + 1)
  -- Project `g (N + 1 + i)` onto the orthogonal complement of `V_(N+1)`.
  set h : Fin k → V := fun j ↦ Uᗮ.starProjection (g (N + 1 + j))
  set P := (Uᗮ.starProjection : V →ₗ[ℝ] V)
  -- The Gram–Schmidt vectors of `h` are at least `γ σ_(N+1+i)` long.
  have hlow : γ ^ (2 * k) * ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 ≤
      ∏ i, ‖gramSchmidt ℝ h i‖ ^ 2 := by
    have hprod : γ ^ (2 * k) * ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 =
        ∏ i : Fin k, (γ * greedyError K g (N + 1 + i)) ^ 2 := by
      simp [mul_pow, Finset.prod_mul_distrib, pow_mul]
    rw [hprod]
    gcongr with i
    · exact mul_nonneg hγ.le (greedyError_nonneg _ _ _)
    · exact ((hg' _).2).trans (infDist_greedySpace_le_norm_gramSchmidt g (N + 1) i)
  -- The projected vectors have norm at most `σ_(N+1)`.
  have ha (i : Fin k) : ‖h i‖ ≤ greedyError K g (N + 1) := by
    simp only [h, starProjection_orthogonal_val, ← dist_eq_norm, dist_starProjection_eq_infDist]
    exact infDist_le_greedyError hK (hg' _).1 g (N + 1)
  -- They lie within distance `c` of the projection of `H`, of rank at most `m`.
  have hb (i : Fin k) : infDist (h i) (H.map P : Set V) ≤ c := by
    obtain ⟨w, hw, hdist⟩ := (infDist_lt_iff ⟨0, H.zero_mem⟩).1 (hHK _ (hg' (N + 1 + i)).1)
    refine (infDist_le_dist_of_mem (mem_map_of_mem hw)).trans (le_of_lt ?_)
    refine lt_of_le_of_lt ?_ hdist
    rw [dist_eq_norm, dist_eq_norm,
      show h i - P w = Uᗮ.starProjection (g (N + 1 + i) - w) by simp [h, P, map_sub]]
    exact norm_starProjection_apply_le _ _
  have hvol := prod_norm_gramSchmidt_sq_le hmk h ((rank_map_le P H).trans hH) ha hb
  have hγk : 0 < γ ^ (2 * k) := pow_pos hγ _
  rw [← le_div_iff₀' hγk] at hlow
  refine (hlow.trans (div_le_div_of_nonneg_right hvol hγk.le)).trans_eq ?_
  simp only [inv_pow]
  ring

/-- **The product inequality** of DeVore, Petrova and Wojtaszczyk. In a real inner product space,
for a weak greedy sequence with constant `γ > 0` for a bounded set `K`, every `N` and every
`m ≤ k`,
`∏_{i=1}^k σ_(N+i)² ≤ γ^(-2k) (k/m)^m (k/(k-m))^(k-m) σ_(N+1)^(2m) d_m^(2(k-m))`. -/
theorem prod_greedyError_sq_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) (N : ℕ) {k m : ℕ} (hmk : m ≤ k) :
    ∏ i ∈ Finset.Icc 1 k, greedyError K g (N + i) ^ 2 ≤
      γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
        greedyError K g (N + 1) ^ (2 * m) * kolmogorovWidth K m ^ (2 * (k - m)) := by
  have hLHS : ∏ i ∈ Finset.Icc 1 k, greedyError K g (N + i) ^ 2 =
      ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ greedyError K g (N + 1 + i) ^ 2),
      ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp [add_assoc]
  -- The inequality holds with any `c > d_m` in place of `d_m`; let `c` decrease to `d_m`.
  let f : ℝ → ℝ := fun c ↦ γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
    greedyError K g (N + 1) ^ (2 * m) * c ^ (2 * (k - m))
  have hf : Continuous f := by fun_prop
  -- This only folds the local definition `f` into the goal, at `c = d_m`.
  change _ ≤ f (kolmogorovWidth K m)
  rw [hLHS]
  refine ge_of_tendsto ((hf.tendsto _).mono_left (nhdsWithin_le_nhds (s := Ioi _)))
    (eventually_nhdsWithin_of_forall fun c (hc : kolmogorovWidth K m < c) ↦ ?_)
  obtain ⟨H, hH, hHK⟩ := exists_forall_infDist_lt_of_kolmogorovWidth_lt hK hc
  exact prod_greedyError_sq_le_of_forall_infDist_lt hK hγ hg N hmk hH hHK

/-- The shifted width bound: for `0 < m < k`,
`σ_(N+k) ≤ √2 γ⁻¹ σ_(N+1)^(m/k) d_m^((k-m)/k)`. This form permits iteration of the
width estimate to transfer polynomial decay of widths to greedy errors. -/
theorem greedyError_add_le_widths {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) (N : ℕ) {k m : ℕ} (hm : 0 < m) (hmk : m < k) :
    greedyError K g (N + k) ≤ √2 * γ⁻¹ * (greedyError K g (N + 1) ^ ((m : ℝ) / k) *
      kolmogorovWidth K m ^ (((k : ℝ) - m) / k)) := by
  have hk : 0 < k := hm.trans hmk
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hdm := kolmogorovWidth_nonneg K m
  have hσ1_nonneg := greedyError_nonneg K g (N + 1)
  have hσ := greedyError_nonneg K g (N + k)
  -- Compare the last error with the whole product; binary entropy bounds its coefficient.
  have hprod := (greedyError_sq_pow_le_prod hK g N k).trans
    (prod_greedyError_sq_le hK hγ hg N hmk.le)
  have hup : (greedyError K g (N + k) ^ 2) ^ k ≤
      γ⁻¹ ^ (2 * k) * (2 : ℝ) ^ k * greedyError K g (N + 1) ^ (2 * m) *
        kolmogorovWidth K m ^ (2 * (k - m)) := by
    refine hprod.trans ?_
    have hcoef : ((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m) ≤ (2 : ℝ) ^ k := by
      have heq := congrArg (fun x : ℝ ↦ x⁻¹)
        (pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy hmk.le)
      rw [mul_inv, ← inv_pow, inv_div, ← inv_pow, one_sub_div hk', inv_div,
        Real.exp_neg, inv_inv] at heq
      rw [heq, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two
        (Nat.cast_nonneg k))
    gcongr
  -- Take the positive (2k)-th root; the width powers simplify to the interpolation exponents.
  rw [← pow_mul] at hup
  apply (pow_le_pow_iff_left₀ hσ (by positivity) (by omega : 2 * k ≠ 0)).1
  refine hup.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_mul_natCast hσ1_nonneg, ← Real.rpow_mul_natCast hdm]
  have he1 : (m : ℝ) / k * (2 * k : ℕ) = (2 * m : ℕ) := by push_cast; field_simp
  have he2 : ((k : ℝ) - m) / k * (2 * k : ℕ) = (2 * (k - m) : ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hmk.le]
    field_simp
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- **Widths control the weak greedy errors** (Cohen–DeVore, Corollary 8.4 (i), first form):
for `0 < m < k`, `σ_k ≤ √2 γ⁻¹ d_0^(m/k) d_m^((k-m)/k)`. -/
theorem greedyError_le_widths {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) {k m : ℕ} (hm : 0 < m) (hmk : m < k) :
    greedyError K g k ≤ √2 * γ⁻¹ * (kolmogorovWidth K 0 ^ ((m : ℝ) / k) *
      kolmogorovWidth K m ^ (((k : ℝ) - m) / k)) := by
  have h := greedyError_add_le_widths hK hγ hg 0 hm hmk
  simp only [zero_add] at h
  refine h.trans ?_
  have hσ1 : greedyError K g 1 ≤ kolmogorovWidth K 0 :=
    (antitone_greedyError hK g zero_le_one).trans (greedyError_zero K g).le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (kolmogorovWidth_nonneg K m) _)
  exact Real.rpow_le_rpow (greedyError_nonneg K g 1) hσ1 (by positivity)

/-- **Widths control the weak greedy errors** (Cohen–DeVore, Corollary 8.4 (i), second form): for
a bounded set `K` in a real inner product space and a weak greedy sequence `g` with constant
`γ > 0`, `σ_(2n) ≤ γ⁻¹ √(2 d_0 d_n)` for every `n`. -/
theorem greedyError_two_mul_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) (n : ℕ) :
    greedyError K g (2 * n) ≤ γ⁻¹ * √(2 * kolmogorovWidth K 0 * kolmogorovWidth K n) := by
  have hd0 := kolmogorovWidth_nonneg K 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [← div_eq_inv_mul, le_div_iff₀' hγ]
    apply Real.le_sqrt_of_sq_le
    -- `γ σ_0 ≤ ‖g 0‖ ≤ d_0`.
    have h1 : γ * greedyError K g 0 ≤ kolmogorovWidth K 0 :=
      (isWeakGreedy_iff.1 hg 0).2.trans ((infDist_le_greedyError hK (isWeakGreedy_iff.1 hg 0).1 g
        0).trans (greedyError_zero K g).le)
    have h0 : 0 ≤ γ * greedyError K g 0 := mul_nonneg hγ.le (greedyError_nonneg K g 0)
    rw [mul_zero]
    nlinarith
  have h := greedyError_le_widths hK hγ hg hn (by omega : n < 2 * n)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hhalf : (n : ℝ) / (2 * n) = 1 / 2 := by field_simp
  have hsub : (2 : ℝ) * n - n = n := by ring
  simp only [Nat.cast_mul, Nat.cast_ofNat, hsub, hhalf, ← Real.sqrt_eq_rpow] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (by norm_num) hd0), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end TauCeti
