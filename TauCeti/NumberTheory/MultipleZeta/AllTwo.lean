/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.TruncatedSum
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Euler's evaluation of the all-two multiple zeta values

The multiple zeta value of the index `{2}^m = [2, …, 2]` of depth `m` is
```text
ζ({2}^m) = ∑_{n₁ > ⋯ > n_m > 0} (n₁ ⋯ n_m)^(-2) = π^(2m) / (2m + 1)!,
```
including `ζ({2}^0) = ζ([]) = 1`. The values `ζ({2}^m)` are the elementary symmetric functions of
the numbers `1 / n²`, so they are the coefficients of the infinite product
```text
∏_{n ≥ 1} (1 + y / n²) = ∑_{m ≥ 0} ζ({2}^m) y^m,
```
which at `y = -z²` is Euler's product `sin(πz) / (πz) = ∏_{n ≥ 1} (1 - z² / n²)`. Comparing with
the Taylor series `sin(πz) / (πz) = ∑_m (-1)^m π^(2m) z^(2m) / (2m + 1)!` and using the uniqueness
of power series coefficients gives the evaluation.

The finite products are handled exactly: `∏_{n ≤ N} (1 + y / n²)` is the generating function of
the truncated sums `ζ_N({2}^m)`, by the recursion splitting off the largest variable. The passage
to `N → ∞` is a dominated convergence of the coefficient series (Tannery's theorem), the domination
coming from the same generating function evaluated at `2|y|`.

These values enter Zagier's evaluation of `ζ({2}^a, 3, {2}^b)`, whose right-hand side is a
combination of the products `ζ(2r + 1) ζ({2}^(a + b + 1 - r))`.

## Main statements

* `TauCeti.MultipleZeta.hasSum_truncatedSum_replicate_two`: the finite product
  `∏_{n ≤ N} (1 + y / n²)` is the generating function of the truncated sums `ζ_N({2}^m)`.
* `TauCeti.tendsto_prod_one_add_div_sq_multipleZeta`: the infinite product
  `∏_{n ≥ 1} (1 + y / n²) = ∑_m ζ({2}^m) y^m`, for every complex `y`.
* `TauCeti.hasSum_multipleZeta_replicate_two_mul_neg_sq`: the generating function at `y = -z²`
  is `sin(πz) / (πz)`.
* `TauCeti.multipleZeta_replicate_two`: **Euler's evaluation** `ζ({2}^m) = π^(2m) / (2m + 1)!`.

## References

* D. Zagier, *Evaluation of the multiple zeta values ζ(2, …, 2, 3, 2, …, 2)*, Ann. of Math. 175
  (2012), 977–1000, equation (5).
* F. Brown, *Mixed Tate motives over ℤ*, Ann. of Math. 175 (2012), 949–976, equation (3.7).
* M. E. Hoffman, *Multiple harmonic series*, Pacific J. Math. 152 (1992), 275–290.
-/

public section

noncomputable section

open Filter Finset Topology

namespace TauCeti

namespace MultipleZeta

/-- The finite product `∏_{n=1}^{N} (1 + y / n²)` is the generating function of the truncated
all-two sums: `∑_m ζ_N({2}^m) y^m = ∏_{n=1}^{N} (1 + y / n²)`. -/
theorem hasSum_truncatedSum_replicate_two {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (y : 𝕜) :
    HasSum (fun m ↦ (truncatedSum N (List.replicate m 2) : 𝕜) * y ^ m)
      (∏ j ∈ range N, (1 + y / ((j : 𝕜) + 1) ^ 2)) := by
  induction N with
  | zero =>
    convert hasSum_ite_eq 0 (1 : 𝕜) using 1
    · funext m
      cases m <;> simp [List.replicate_succ]
    · simp
  | succ N ih =>
    set g := fun m ↦ (truncatedSum N (List.replicate m 2) : 𝕜) * y ^ m
    set c : 𝕜 := y / ((N : 𝕜) + 1) ^ 2
    -- Shift the coefficient series by one place and add the contribution of the largest variable.
    have hshift : HasSum (fun m ↦ g (m + 1) + c * g m)
        (∏ j ∈ range N, (1 + y / ((j : 𝕜) + 1) ^ 2) - g 0 +
          c * ∏ j ∈ range N, (1 + y / ((j : 𝕜) + 1) ^ 2)) := by
      refine HasSum.add ?_ (ih.mul_left c)
      simpa using (hasSum_nat_add_iff' 1).mpr ih
    rw [prod_range_succ, ← (hasSum_nat_add_iff' 1)]
    convert hshift using 1
    · funext m
      simp only [g, c, List.replicate_succ, truncatedSum_succ_cons]
      push_cast
      ring
    · simp [g]
      ring

/-- The dominating sequence `exp (π² |y| / 3) / 2^m` is summable. -/
private theorem summable_exp_div_two_pow (y : ℂ) :
    Summable fun m : ℕ ↦ Real.exp (2 * ‖y‖ * (Real.pi ^ 2 / 6)) / 2 ^ m :=
  (summable_geometric_two.mul_left _).congr fun m ↦ by rw [one_div, inv_pow, div_eq_mul_inv]

/-- A single coefficient `ζ_N({2}^m) |y|^m` is at most `exp (π² |y| / 3) / 2^m`: the generating
function at `2|y|` dominates every term, and `∏ (1 + x / n²) ≤ exp (x ζ(2))`. -/
private theorem norm_truncatedSum_replicate_two_mul_pow_le (N m : ℕ) (y : ℂ) :
    ‖(truncatedSum N (List.replicate m 2) : ℂ) * y ^ m‖ ≤
      Real.exp (2 * ‖y‖ * (Real.pi ^ 2 / 6)) / 2 ^ m := by
  set t : ℝ := 2 * ‖y‖
  have ht : 0 ≤ t := by positivity
  have hnonneg (k : ℕ) : 0 ≤ truncatedSum N (List.replicate k 2) := by
    rw [truncatedSum_def]
    exact sum_nonneg fun n _ ↦ term_nonneg _ n
  -- The term at `t = 2‖y‖` is bounded by the whole generating function.
  have hgen : HasSum (fun k ↦ truncatedSum N (List.replicate k 2) * t ^ k)
      (∏ j ∈ range N, (1 + t / ((j : ℝ) + 1) ^ 2)) := by
    simpa using hasSum_truncatedSum_replicate_two (𝕜 := ℝ) N t
  have hterm : truncatedSum N (List.replicate m 2) * t ^ m ≤
      ∏ j ∈ range N, (1 + t / ((j : ℝ) + 1) ^ 2) :=
    le_hasSum hgen m fun k _ ↦ mul_nonneg (hnonneg k) (pow_nonneg ht k)
  have hzeta : ∑ j ∈ range N, 1 / ((j : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    have h : HasSum (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    exact sum_le_hasSum (range N) (fun j _ ↦ by positivity) h
  have hprod : ∏ j ∈ range N, (1 + t / ((j : ℝ) + 1) ^ 2) ≤
      Real.exp (t * (Real.pi ^ 2 / 6)) := by
    refine (Real.prod_one_add_le_exp_sum _ fun j ↦ by positivity).trans (Real.exp_le_exp.mpr ?_)
    simpa [div_eq_mul_one_div t, ← mul_sum] using mul_le_mul_of_nonneg_left hzeta ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hnonneg m),
    le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm ‖y‖ 2]
  exact hterm.trans hprod

end MultipleZeta

open MultipleZeta

/-- A single coefficient `ζ({2}^m) |y|^m` is at most `exp (π² |y| / 3) / 2^m`. -/
private theorem norm_multipleZeta_replicate_two_mul_pow_le (m : ℕ) (y : ℂ) :
    ‖(multipleZeta (List.replicate m 2) : ℂ) * y ^ m‖ ≤
      Real.exp (2 * ‖y‖ * (Real.pi ^ 2 / 6)) / 2 ^ m := by
  have hlim : Tendsto (fun N ↦ (truncatedSum N (List.replicate m 2) : ℂ) * y ^ m) atTop
      (𝓝 ((multipleZeta (List.replicate m 2) : ℂ) * y ^ m)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_truncatedSum (admissible_replicate le_rfl m))).mul_const _
  exact le_of_tendsto' (tendsto_norm.comp hlim) fun N ↦
    norm_truncatedSum_replicate_two_mul_pow_le N m y

/-- The coefficient series `∑_m ζ({2}^m) y^m` converges absolutely for every complex `y`. -/
theorem summable_multipleZeta_replicate_two_mul_pow (y : ℂ) :
    Summable fun m ↦ (multipleZeta (List.replicate m 2) : ℂ) * y ^ m :=
  Summable.of_norm_bounded (summable_exp_div_two_pow y)
    (norm_multipleZeta_replicate_two_mul_pow_le · y)

/-- The infinite product `∏_{n ≥ 1} (1 + y / n²)` converges to `∑_m ζ({2}^m) y^m`, for every
complex `y`: the all-two multiple zeta values are the coefficients of this product. -/
theorem tendsto_prod_one_add_div_sq_multipleZeta (y : ℂ) :
    Tendsto (fun N ↦ ∏ j ∈ range N, (1 + y / ((j : ℂ) + 1) ^ 2)) atTop
      (𝓝 (∑' m, (multipleZeta (List.replicate m 2) : ℂ) * y ^ m)) := by
  refine (tendsto_tsum_of_dominated_convergence (summable_exp_div_two_pow y)
    (fun m ↦ ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_truncatedSum (admissible_replicate le_rfl m))).mul_const _)
    (Eventually.of_forall fun N m ↦ norm_truncatedSum_replicate_two_mul_pow_le N m y)).congr
    fun N ↦ ?_
  exact (hasSum_truncatedSum_replicate_two N y).tsum_eq

/-- At `y = -z²` the generating function of the all-two values is Euler's sine product:
`∑_m ζ({2}^m) (-z²)^m = sin(πz) / (πz)` for `z ≠ 0`. -/
theorem hasSum_multipleZeta_replicate_two_mul_neg_sq {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun m ↦ (multipleZeta (List.replicate m 2) : ℂ) * (-z ^ 2) ^ m)
      (Complex.sin (Real.pi * z) / (Real.pi * z)) := by
  have hπz : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz
  have h := ((Complex.tendsto_euler_sin_prod z).div_const ((Real.pi : ℂ) * z)).congr
    fun N ↦ mul_div_cancel_left₀ _ hπz
  convert (summable_multipleZeta_replicate_two_mul_pow (-z ^ 2)).hasSum using 1
  refine tendsto_nhds_unique h
    ((tendsto_prod_one_add_div_sq_multipleZeta (-z ^ 2)).congr fun N ↦ ?_)
  simp [neg_div, sub_eq_add_neg]

open FormalMultilinearSeries in
/-- A scalar power series with bounded coefficients has positive radius of convergence. -/
private theorem ofScalars_radius_pos_of_bound {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : ℕ → 𝕜} (C : ℝ) (h : ∀ n, ‖c n‖ ≤ C) : 0 < (ofScalars 𝕜 c).radius :=
  lt_of_lt_of_le (by simp) ((ofScalars 𝕜 c).le_radius_of_bound C (r := 1) fun n ↦ by
    simpa [ofScalars_norm] using h n)

open FormalMultilinearSeries in
/-- Two scalar power series with positive radii of convergence and the same sum have the same
coefficients. -/
private theorem ofScalars_coeff_eq_of_sum_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {c c' : ℕ → 𝕜} (hc : 0 < (ofScalars 𝕜 c).radius)
    (hc' : 0 < (ofScalars 𝕜 c').radius) (h : (ofScalars 𝕜 c).sum = (ofScalars 𝕜 c').sum) :
    c = c' := by
  have hp := ((ofScalars 𝕜 c).hasFPowerSeriesOnBall hc).hasFPowerSeriesAt
  have hp' := ((ofScalars 𝕜 c').hasFPowerSeriesOnBall hc').hasFPowerSeriesAt
  rw [← h] at hp'
  exact ofScalars_series_injective 𝕜 𝕜 (hp.eq_formalMultilinearSeries hp')

open FormalMultilinearSeries in
/-- **Euler's evaluation** of the all-two multiple zeta values:
`ζ({2}^m) = ζ(2, …, 2) = π^(2m) / (2m + 1)!`, including `ζ({2}^0) = ζ([]) = 1`. -/
theorem multipleZeta_replicate_two (m : ℕ) :
    multipleZeta (List.replicate m 2) = Real.pi ^ (2 * m) / (2 * m + 1).factorial := by
  set a : ℕ → ℂ := fun m ↦ (multipleZeta (List.replicate m 2) : ℂ)
  set b : ℕ → ℂ := fun m ↦ ((Real.pi ^ (2 * m) / (2 * m + 1).factorial : ℝ) : ℂ)
  -- Both coefficient sequences are bounded, so both power series have positive radius.
  have hra : 0 < (ofScalars ℂ a).radius :=
    ofScalars_radius_pos_of_bound (Real.exp (2 * (Real.pi ^ 2 / 6))) fun n ↦ by
      have h := norm_multipleZeta_replicate_two_mul_pow_le n 1
      simp only [one_pow, mul_one, norm_one] at h
      exact h.trans (div_le_self (Real.exp_pos _).le (one_le_pow₀ one_le_two))
  have hrb : 0 < (ofScalars ℂ b).radius :=
    ofScalars_radius_pos_of_bound (Real.exp Real.pi) fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_mul]
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (2 * n))))).trans ?_
      simpa [← pow_mul] using Real.pow_div_factorial_le_exp _ Real.pi_pos.le (2 * n)
  -- The two sums agree everywhere: both are `sin(πz) / (πz)` at `-z²`.
  have hsum : (ofScalars ℂ a).sum = (ofScalars ℂ b).sum := by
    funext y
    rcases eq_or_ne y 0 with rfl | hy
    · refine (ofScalarsSum_zero a).trans (Eq.trans ?_ (ofScalarsSum_zero b).symm)
      simp [a, b]
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = -y := ⟨_, Complex.cpow_nat_inv_pow (-y) two_ne_zero⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hy (neg_eq_zero.mp (by simpa using hz.symm))
    -- The Taylor series of `sin(πz) / (πz)`, rewritten in powers of `-z²`.
    have hb : HasSum (fun n ↦ b n * (-z ^ 2) ^ n) (Complex.sin (Real.pi * z) / (Real.pi * z)) := by
      convert (Complex.hasSum_sin (Real.pi * z)).div_const ((Real.pi : ℂ) * z) using 1
      funext n
      simp only [b]
      push_cast
      field_simp
      ring
    refine (ofScalars_sum_eq a y).trans ((ofScalars_sum_eq b y).trans ?_).symm
    rw [show y = -z ^ 2 by rw [hz, neg_neg]]
    simp only [smul_eq_mul]
    rw [(hasSum_multipleZeta_replicate_two_mul_neg_sq hz0).tsum_eq, hb.tsum_eq]
  have hab := congrFun (ofScalars_coeff_eq_of_sum_eq hra hrb hsum) m
  simp only [a, b] at hab
  exact_mod_cast hab

end TauCeti
