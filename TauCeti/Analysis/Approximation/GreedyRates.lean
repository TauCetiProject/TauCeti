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
# The product inequality and convergence rates for the weak greedy algorithm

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
* `TauCeti.greedyError_le_widths`: `σ_k ≤ √2 γ⁻¹ d_0^(m/k) d_m^((k-m)/k)` for `0 < k` and `m ≤ k`.
* `TauCeti.greedyError_two_mul_le`: `σ_(2n) ≤ γ⁻¹ √(2 d_0 d_n)` for bounded `K` and `γ > 0`.
* `TauCeti.greedyError_le_sqrt_two_mul_inv_mul`: `σ_n ≤ √2 γ⁻¹ d_0` for every `n`.
* `TauCeti.greedyError_add_two_mul_sq_le`: `σ_(N+2m)² ≤ 2 γ⁻² σ_(N+1) d_m` for `0 < m`.
* `TauCeti.greedyError_le_mul_exp_of_widths_le`: if `m ≤ k`, `d_0 ≤ C₀` and `d_m ≤ C₀ e^(-a)`, then
  `σ_k ≤ √2 γ⁻¹ C₀ e^(-a (k - m) / k)`.
* `TauCeti.greedyError_le_of_widths_le_rpow`: if `s ≥ 0` and `d_n ≤ C₀ max(1, n)^(-s)` for all `n`,
  then `σ_n ≤ γ^(-2) 2^(4s+1) C₀ max(1, n)^(-s)` for all `n`.
* `TauCeti.greedyError_le_of_widths_le_exp`: if `s > 0` and `d_n ≤ C₀ exp(-c₀ n^s)` for all `n`,
  then `σ_n ≤ C₀ max(√2 γ⁻¹, e^(c₁)) exp(-c₁ n^s)` for all `n`, with `c₁ = (c₀ / 2) 3^(-s)`.

The polynomial rate is proved by strong induction from the squared width bound with
`n = N + 2m`, `m = ⌊(n + 2) / 4⌋`, which satisfies `n² ≤ 16 (N + 1) m`; the exponential rate from
the width bound with `m = ⌊(n + 2) / 3⌋`, which satisfies `n / 3 ≤ m ≤ n / 2`. Neither rate
assumes `C₀ ≥ 0` or `c₀ ≥ 0`: the hypothesis at `n = 0` gives `C₀ ≥ d_0 ≥ 0`, and for `c₀ ≤ 0`
the bound `σ_n ≤ d_0 ≤ C₀` suffices.

## References

* R. DeVore, G. Petrova and P. Wojtaszczyk, *Greedy algorithms for reduced bases in Banach
  spaces*, Constructive Approximation 37 (2013), 455–466.
* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), Theorem 8.3, (8.21), p. 138, and Corollary 8.4, (8.26)–(8.28), p. 139.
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

/-- The shifted width bound: for `0 < k` and `m ≤ k`,
`σ_(N+k) ≤ √2 γ⁻¹ σ_(N+1)^(m/k) d_m^((k-m)/k)`. This form permits iteration of the
width estimate to transfer polynomial decay of widths to greedy errors. -/
theorem greedyError_add_le_widths {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) (N : ℕ) {k m : ℕ} (hk : 0 < k) (hmk : m ≤ k) :
    greedyError K g (N + k) ≤ √2 * γ⁻¹ * (greedyError K g (N + 1) ^ ((m : ℝ) / k) *
      kolmogorovWidth K m ^ (((k : ℝ) - m) / k)) := by
  have hdm := kolmogorovWidth_nonneg K m
  have hσ1_nonneg := greedyError_nonneg K g (N + 1)
  have hσ := greedyError_nonneg K g (N + k)
  -- Compare the last error with the whole product; binary entropy bounds its coefficient.
  have hprod := (greedyError_sq_pow_le_prod hK g N k).trans
    (prod_greedyError_sq_le hK hγ hg N hmk)
  have hup : (greedyError K g (N + k) ^ 2) ^ k ≤
      γ⁻¹ ^ (2 * k) * (2 : ℝ) ^ k * greedyError K g (N + 1) ^ (2 * m) *
        kolmogorovWidth K m ^ (2 * (k - m)) := by
    refine hprod.trans ?_
    have hcoef := div_pow_mul_div_sub_pow_le_two_pow hmk
    gcongr
  -- Take the positive (2k)-th root; the width powers simplify to the interpolation exponents.
  rw [← pow_mul] at hup
  apply (pow_le_pow_iff_left₀ hσ (by positivity) (by omega : 2 * k ≠ 0)).1
  refine hup.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_mul_natCast hσ1_nonneg, ← Real.rpow_mul_natCast hdm]
  have he1 : (m : ℝ) / k * (2 * k : ℕ) = (2 * m : ℕ) := by push_cast; field_simp
  have he2 : ((k : ℝ) - m) / k * (2 * k : ℕ) = (2 * (k - m) : ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hmk]
    field_simp
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- **Widths control the weak greedy errors** (Cohen–DeVore, Corollary 8.4 (i), first form):
for `0 < k` and `m ≤ k`, `σ_k ≤ √2 γ⁻¹ d_0^(m/k) d_m^((k-m)/k)`. -/
theorem greedyError_le_widths {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) {k m : ℕ} (hk : 0 < k) (hmk : m ≤ k) :
    greedyError K g k ≤ √2 * γ⁻¹ * (kolmogorovWidth K 0 ^ ((m : ℝ) / k) *
      kolmogorovWidth K m ^ (((k : ℝ) - m) / k)) := by
  have h := greedyError_add_le_widths hK hγ hg 0 hk hmk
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
  have h := greedyError_le_widths hK hγ hg (by omega : 0 < 2 * n) (by omega : n ≤ 2 * n)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hhalf : (n : ℝ) / (2 * n) = 1 / 2 := by field_simp
  have hsub : (2 : ℝ) * n - n = n := by ring
  simp only [Nat.cast_mul, Nat.cast_ofNat, hsub, hhalf, ← Real.sqrt_eq_rpow] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (by norm_num) hd0), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ### Rates of decay -/

/-- For a bounded set `K` and a weak greedy sequence with constant `γ > 0`, `σ_n ≤ √2 γ⁻¹ d_0` for
every `n`. -/
theorem greedyError_le_sqrt_two_mul_inv_mul {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ}
    (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g) (n : ℕ) :
    greedyError K g n ≤ √2 * γ⁻¹ * kolmogorovWidth K 0 := by
  rcases lt_or_ge 1 γ with h1 | h1
  · rw [hg.greedyError_eq_zero h1 n]
    exact mul_nonneg (by positivity) (kolmogorovWidth_nonneg K 0)
  · -- For `γ ≤ 1`, `√2 γ⁻¹ ≥ 1` and `σ_n ≤ σ_0 = d_0`.
    exact (greedyError_le_kolmogorovWidth_zero hK g n).trans (le_mul_of_one_le_left
      (kolmogorovWidth_nonneg K 0) (one_le_mul_of_one_le_of_one_le
        (Real.one_le_sqrt.2 one_le_two) ((one_le_inv₀ hγ).2 h1)))

/-- The width bound with `k = 2m`, squared: for `0 < m`, `σ_(N+2m)² ≤ 2 γ⁻² σ_(N+1) d_m`. -/
theorem greedyError_add_two_mul_sq_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ}
    (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g) (N : ℕ) {m : ℕ} (hm : 0 < m) :
    greedyError K g (N + 2 * m) ^ 2 ≤
      2 * γ⁻¹ ^ 2 * greedyError K g (N + 1) * kolmogorovWidth K m := by
  have h := greedyError_add_le_widths hK hγ hg N (k := 2 * m) (m := m) (by omega) (by omega)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have he1 : (m : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
  have he2 : (((2 * m : ℕ) : ℝ) - m) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp; ring
  rw [he1, he2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (greedyError_nonneg K g (N + 1))] at h
  calc
    _ ≤ (√2 * γ⁻¹ * √(greedyError K g (N + 1) * kolmogorovWidth K m)) ^ 2 :=
      pow_le_pow_left₀ (greedyError_nonneg K g _) h 2
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (mul_nonneg (greedyError_nonneg K g _) (kolmogorovWidth_nonneg K m))]
      ring

/-- The polynomial rate multiplied through by `max(1, n)^s`: if `d_n max(1, n)^s ≤ C₀` for every
`n`, then `σ_n max(1, n)^s ≤ γ⁻² 2 · 16^s C₀` for every `n`. -/
private theorem greedyError_mul_rpow_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ}
    (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g) {s C₀ : ℝ} (hs : 0 ≤ s)
    (hd : ∀ n : ℕ, kolmogorovWidth K n * max 1 (n : ℝ) ^ s ≤ C₀) (n : ℕ) :
    greedyError K g n * max 1 (n : ℝ) ^ s ≤ γ⁻¹ ^ 2 * (2 * 16 ^ s) * C₀ := by
  have h0 := hd 0
  rw [Nat.cast_zero, max_eq_left zero_le_one, Real.one_rpow, mul_one] at h0
  have hC₀ : 0 ≤ C₀ := (kolmogorovWidth_nonneg K 0).trans h0
  rcases lt_or_ge 1 γ with h1 | h1
  · rw [hg.greedyError_eq_zero h1 n, zero_mul]
    positivity
  have hmax {k : ℕ} (hk : 1 ≤ k) : max 1 (k : ℝ) = k := max_eq_right (by exact_mod_cast hk)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases lt_or_ge n 2 with hn | hn
  · -- `σ_n ≤ σ_0 = d_0 ≤ C₀ ≤ γ⁻² 2 · 16^s C₀`.
    have hγ' : 1 ≤ γ⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hγ).2 h1)
    have h16 : 1 ≤ (16 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs
    rw [max_eq_left (by exact_mod_cast (by omega : n ≤ 1)), Real.one_rpow, mul_one]
    exact (greedyError_le_kolmogorovWidth_zero hK g n).trans
      (h0.trans (le_mul_of_one_le_left hC₀ (by nlinarith)))
  -- Write `n = N + 2m` with `m = ⌊(n + 2) / 4⌋`, so that `n² ≤ 16 (N + 1) m`.
  set m := (n + 2) / 4
  have h4 : 4 * m ≤ n + 2 ∧ n + 2 < 4 * m + 4 := by omega
  set N := n - 2 * m
  have hNm : N + 2 * m = n := by omega
  have ihN := ih (N + 1) (by omega)
  have hdm := hd m
  rw [hmax (by omega), Nat.cast_add, Nat.cast_one] at ihN
  rw [hmax (by omega)] at hdm
  rw [hmax (by omega)]
  have hkey : (n : ℝ) ^ s * (n : ℝ) ^ s ≤ 16 ^ s * (((N : ℝ) + 1) ^ s * (m : ℝ) ^ s) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (show n * n ≤ 16 * ((N + 1) * m) by nlinarith [h4.1, h4.2])) hs
  have hσ := greedyError_add_two_mul_sq_le hK hγ hg N (by omega : 0 < m)
  rw [hNm] at hσ
  refine (pow_le_pow_iff_left₀ (mul_nonneg (greedyError_nonneg K g n)
    (Real.rpow_nonneg (Nat.cast_nonneg n) s)) (by positivity) two_ne_zero).1 ?_
  calc (greedyError K g n * (n : ℝ) ^ s) ^ 2
    _ = greedyError K g n ^ 2 * ((n : ℝ) ^ s * (n : ℝ) ^ s) := by ring
    _ ≤ (2 * γ⁻¹ ^ 2 * greedyError K g (N + 1) * kolmogorovWidth K m) *
          (16 ^ s * (((N : ℝ) + 1) ^ s * (m : ℝ) ^ s)) :=
        mul_le_mul hσ hkey (by positivity) (mul_nonneg (mul_nonneg (by positivity)
          (greedyError_nonneg K g _)) (kolmogorovWidth_nonneg K m))
    _ = 2 * γ⁻¹ ^ 2 * 16 ^ s * (greedyError K g (N + 1) * ((N : ℝ) + 1) ^ s) *
          (kolmogorovWidth K m * (m : ℝ) ^ s) := by ring
    _ ≤ 2 * γ⁻¹ ^ 2 * 16 ^ s * (γ⁻¹ ^ 2 * (2 * 16 ^ s) * C₀) * C₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left ihN (by positivity)) hdm
          (mul_nonneg (kolmogorovWidth_nonneg K m) (by positivity)) (by positivity)
    _ = _ := by ring

/-- **Polynomial decay of the widths transfers to the weak greedy errors** (Cohen–DeVore,
Corollary 8.4 (ii)): for a bounded set `K`, a weak greedy sequence with constant `γ > 0`, `s ≥ 0`
and `d_n ≤ C₀ max(1, n)^(-s)` for every `n ≥ 0`, `σ_n ≤ γ^(-2) 2^(4s+1) C₀ max(1, n)^(-s)` for every
`n ≥ 0`. -/
theorem greedyError_le_of_widths_le_rpow {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ}
    (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g) {s C₀ : ℝ} (hs : 0 ≤ s)
    (hd : ∀ n : ℕ, kolmogorovWidth K n ≤ C₀ * (max 1 (n : ℝ)) ^ (-s)) :
    ∀ n : ℕ, greedyError K g n ≤ γ ^ (-2 : ℤ) * 2 ^ (4 * s + 1) * C₀ * (max 1 (n : ℝ)) ^ (-s) := by
  have hpos (n : ℕ) : 0 < max 1 (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  -- Multiply the bounds through by `max(1, n)^s`.
  have hmul {a C : ℝ} (n : ℕ) : a ≤ C * max 1 (n : ℝ) ^ (-s) ↔ a * max 1 (n : ℝ) ^ s ≤ C := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (hpos n)]
  simp only [hmul] at hd ⊢
  intro n
  have h16 : (2 : ℝ) ^ (4 * s + 1) = 2 * 16 ^ s := by
    rw [Real.rpow_add_one two_ne_zero, Real.rpow_mul zero_le_two, mul_comm]
    norm_num
  rw [zpow_neg, zpow_ofNat, ← inv_pow, h16]
  exact greedyError_mul_rpow_le hK hγ hg hs hd n

/-- **The width bound in exponential form**: for a bounded set `K` and a weak greedy sequence with
constant `γ > 0`, if `m ≤ k`, `d_0 ≤ C₀` and `d_m ≤ C₀ e^(-a)`, then
`σ_k ≤ √2 γ⁻¹ C₀ e^(-a (k - m) / k)`. For `k = 0` the exponent is `0`, since `x / 0 = 0`. -/
theorem greedyError_le_mul_exp_of_widths_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ}
    (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g) {k m : ℕ} (hmk : m ≤ k) {a C₀ : ℝ}
    (hd0 : kolmogorovWidth K 0 ≤ C₀) (hdm : kolmogorovWidth K m ≤ C₀ * Real.exp (-a)) :
    greedyError K g k ≤ √2 * γ⁻¹ * C₀ * Real.exp (-(a * (((k : ℝ) - m) / k))) := by
  have hC₀ : 0 ≤ C₀ := (kolmogorovWidth_nonneg K 0).trans hd0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, div_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact (greedyError_le_sqrt_two_mul_inv_mul hK hγ hg 0).trans
      (mul_le_mul_of_nonneg_left hd0 (by positivity))
  have hb : 0 ≤ ((k : ℝ) - m) / k :=
    div_nonneg (sub_nonneg.2 (by exact_mod_cast hmk)) (Nat.cast_nonneg k)
  have hab : (m : ℝ) / k + ((k : ℝ) - m) / k = 1 := by
    rw [← add_div, add_sub_cancel, div_self (by positivity)]
  calc greedyError K g k
    _ ≤ √2 * γ⁻¹ * (kolmogorovWidth K 0 ^ ((m : ℝ) / k) *
          kolmogorovWidth K m ^ (((k : ℝ) - m) / k)) := greedyError_le_widths hK hγ hg hk hmk
    _ ≤ √2 * γ⁻¹ * (C₀ ^ ((m : ℝ) / k) * (C₀ * Real.exp (-a)) ^ (((k : ℝ) - m) / k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.rpow_le_rpow (kolmogorovWidth_nonneg K 0) hd0 (by positivity))
          (Real.rpow_le_rpow (kolmogorovWidth_nonneg K m) hdm hb)
          (Real.rpow_nonneg (kolmogorovWidth_nonneg K m) _) (Real.rpow_nonneg hC₀ _))
          (by positivity)
    _ = _ := by
        rw [Real.mul_rpow hC₀ (Real.exp_pos _).le, ← mul_assoc (C₀ ^ _),
          ← Real.rpow_add' hC₀ (by rw [hab]; exact one_ne_zero), hab, Real.rpow_one,
          ← Real.exp_mul, neg_mul]
        ring

/-- The exponent bound behind the exponential rate: for `n ≥ 2`, `m = ⌊(n + 2) / 3⌋`, `c₀ ≥ 0` and
`s ≥ 0`, `(c₀ / 2) 3^(-s) n^s ≤ c₀ m^s (n - m) / n`. -/
private theorem exp_rate_exponent_le {n : ℕ} (hn : 2 ≤ n) {s c₀ : ℝ} (hs : 0 ≤ s)
    (hc₀ : 0 ≤ c₀) :
    c₀ / 2 * 3 ^ (-s) * (n : ℝ) ^ s ≤
      c₀ * (((n + 2) / 3 : ℕ) : ℝ) ^ s * (((n : ℝ) - ((n + 2) / 3 : ℕ)) / n) := by
  set m := (n + 2) / 3
  have h1 : (n : ℝ) / 3 ≤ m := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n ≤ m * 3)
  have h2 : 1 / 2 ≤ ((n : ℝ) - m) / n := by
    rw [le_div_iff₀ (by positivity)]
    have : (2 * m : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
    linarith
  have h3 : 3 ^ (-s) * (n : ℝ) ^ s ≤ (m : ℝ) ^ s := by
    rw [Real.rpow_neg (by norm_num), ← div_eq_inv_mul,
      ← Real.div_rpow (Nat.cast_nonneg n) (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) h1 hs
  calc c₀ / 2 * 3 ^ (-s) * (n : ℝ) ^ s = c₀ / 2 * (3 ^ (-s) * (n : ℝ) ^ s) := by ring
    _ ≤ c₀ / 2 * (m : ℝ) ^ s := by gcongr
    _ = c₀ * (m : ℝ) ^ s * (1 / 2) := by ring
    _ ≤ c₀ * (m : ℝ) ^ s * (((n : ℝ) - m) / n) := by gcongr

/-- **Exponential decay of the widths transfers to the weak greedy errors** (Cohen–DeVore,
Corollary 8.4 (iii)): for a bounded set `K`, a weak greedy sequence with constant `γ > 0`, `s > 0`
and `d_n ≤ C₀ exp(-c₀ n^s)` for every `n ≥ 0`, `σ_n ≤ C₀ max(√2 γ⁻¹, e^(c₁)) exp(-c₁ n^s)` for
every `n ≥ 0`, with `c₁ = (c₀ / 2) 3^(-s)`. -/
theorem greedyError_le_of_widths_le_exp {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ}
    (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g) {s c₀ C₀ : ℝ} (hs : 0 < s)
    (hd : ∀ n : ℕ, kolmogorovWidth K n ≤ C₀ * Real.exp (-(c₀ * (n : ℝ) ^ s))) :
    ∀ n : ℕ, greedyError K g n ≤
      C₀ * max (√2 * γ⁻¹) (Real.exp (c₀ / 2 * 3 ^ (-s))) *
        Real.exp (-(c₀ / 2 * 3 ^ (-s) * (n : ℝ) ^ s)) := by
  have hd0 : kolmogorovWidth K 0 ≤ C₀ := by
    simpa [Real.zero_rpow hs.ne'] using hd 0
  have hC₀ : 0 ≤ C₀ := (kolmogorovWidth_nonneg K 0).trans hd0
  intro n
  set c₁ := c₀ / 2 * 3 ^ (-s)
  -- Where the factor after `C₀` is at least `1`, `σ_n ≤ σ_0 = d_0 ≤ C₀` suffices.
  have hbase (h : 1 ≤ max (√2 * γ⁻¹) (Real.exp c₁) * Real.exp (-(c₁ * (n : ℝ) ^ s))) :
      greedyError K g n ≤ C₀ * max (√2 * γ⁻¹) (Real.exp c₁) * Real.exp (-(c₁ * (n : ℝ) ^ s)) := by
    rw [mul_assoc]
    exact (greedyError_le_kolmogorovWidth_zero hK g n).trans
      (hd0.trans (le_mul_of_one_le_right hC₀ h))
  rcases le_or_gt c₀ 0 with hc₀ | hc₀
  · -- `σ_n ≤ √2 γ⁻¹ d_0 ≤ √2 γ⁻¹ C₀`, and the exponential factor is at least `1`.
    have hc₁ : c₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    calc greedyError K g n
      _ ≤ √2 * γ⁻¹ * kolmogorovWidth K 0 := greedyError_le_sqrt_two_mul_inv_mul hK hγ hg n
      _ ≤ C₀ * max (√2 * γ⁻¹) (Real.exp c₁) * 1 := by
          rw [mul_one, mul_comm C₀]
          exact mul_le_mul (le_max_left _ _) hd0 (kolmogorovWidth_nonneg K 0) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (neg_nonneg.2
          (mul_nonpos_of_nonpos_of_nonneg hc₁ (by positivity)))) (by positivity)
  rcases lt_or_ge n 2 with hn | hn
  · apply hbase
    interval_cases n
    · rw [Nat.cast_zero, Real.zero_rpow hs.ne', mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact (Real.one_le_exp (by positivity : (0 : ℝ) ≤ c₀ / 2 * 3 ^ (-s))).trans
        (le_max_right _ _)
    · rw [Nat.cast_one, Real.one_rpow, mul_one]
      calc (1 : ℝ) = Real.exp c₁ * Real.exp (-c₁) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- Otherwise use the width bound with `m = ⌊(n + 2) / 3⌋`.
  calc greedyError K g n
    _ ≤ √2 * γ⁻¹ * C₀ * Real.exp (-(c₀ * (((n + 2) / 3 : ℕ) : ℝ) ^ s *
          (((n : ℝ) - ((n + 2) / 3 : ℕ)) / n))) :=
        greedyError_le_mul_exp_of_widths_le hK hγ hg (by omega) hd0 (hd _)
    _ ≤ √2 * γ⁻¹ * C₀ * Real.exp (-(c₁ * (n : ℝ) ^ s)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (neg_le_neg (exp_rate_exponent_le hn hs.le hc₀.le))) (by positivity)
    _ ≤ _ := by
        rw [mul_comm (√2 * γ⁻¹)]
        gcongr
        exact le_max_left _ _

end TauCeti
