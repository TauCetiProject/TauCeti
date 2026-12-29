/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MeanPrimitive
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Bulk
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Primitive

/-!
# The Hermite functions of the ensembles in the bulk

The kernels of the Hermite ensembles of size `n` are built from the Hermite functions
`φₖ = TauCeti.Probability.hermiteEnsembleFunction n k` at the scale `√(n / 2)`, for which the
particles fill the interval `[-2, 2]`. This file states the bulk estimates of Hermite functions at
this scale, on a window `[-b, b]` with `b < 2`, for all large `n` and uniformly in the degrees
`k ≥ n - d`. There the functions `φₖ` are bounded. They oscillate with frequency of order `√(n k)`,
hence at least of order `n` for these degrees, and therefore their mean primitives are `O(1 / n)`
for even `k`. The Hermite equation bounds the second derivatives in `y` of the Hermite kernel
`Kₙ(x, y)` by `n² √Kₙ(x, x) √Kₙ(y, y)` for `|y| ≤ 2`.

## Main results

* `TauCeti.Probability.exists_eventually_forall_hermiteEnsembleFunction_sq_le`: the functions `φₖ`
  are bounded in the bulk.
* `TauCeti.Probability.meanPrimitive_hermiteEnsembleFunction_of_even`: the mean primitive of `φₖ`,
  for even `k`, as an integral of the Hermite function `ψₖ`.
* `TauCeti.Probability.exists_eventually_forall_mul_abs_meanPrimitive_hermiteEnsembleFunction_le`:
  the mean primitives of the functions `φₖ` of even degree are `O(1 / n)` in the bulk.
* `TauCeti.Probability.hasDerivAt_deriv_hermiteEnsembleFunction`: the Hermite equation of `φₖ`.
* `TauCeti.Probability.abs_sum_hermiteEnsembleFunction_mul_deriv_deriv_le`: the bound of the second
  derivatives of the Hermite kernel.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.5 and §3.9.
* G. Szegő, *Orthogonal Polynomials*, AMS (1975), §8.22 (Plancherel–Rotach asymptotics).
-/

public section

open Filter Real

namespace TauCeti.Probability

/-- **The Hermite functions of the ensembles are bounded in the bulk.** For `b < 2` and `d`, the
functions `φₖ` of the ensemble of size `n` with `k ≥ n - d` are bounded on `[-b, b]`, uniformly in
`k` and in all large `n`. -/
theorem exists_eventually_forall_hermiteEnsembleFunction_sq_le {b : ℝ} (hb : b < 2) (d : ℕ) :
    ∃ C, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k + d → ∀ y, |y| ≤ b →
      hermiteEnsembleFunction n k y ^ 2 ≤ C := by
  obtain ⟨c, hc, hbulk⟩ := exists_eventually_forall_abs_sqrt_div_two_mul_le hb d
  obtain ⟨C, hC⟩ := exists_eventually_forall_sqrt_mul_hermiteFunction_sq_add_le hc
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
  refine ⟨C, ?_⟩
  filter_upwards [hbulk, eventually_ge_atTop (k₀ + 2 * d)] with n hn hnk k hk y hy
  have h := hk₀ k (by omega) _ (hn k hk y hy)
  rw [hermiteEnsembleFunction_def, mul_pow, sq_sqrt (sqrt_nonneg _)]
  have hnk' : (n : ℝ) / 2 ≤ 2 * k + 1 := by
    have : (n : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : n ≤ 2 * k)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt hnk') (sq_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))).trans h

/-- The mean primitive of the function `φₖ` of the ensemble of size `n`, for an even degree `k`, as
an integral of the Hermite function `ψₖ`. -/
theorem meanPrimitive_hermiteEnsembleFunction_of_even (n : ℕ) {k : ℕ} (hk : Even k) (y : ℝ) :
    meanPrimitive (hermiteEnsembleFunction n k) y =
      √√(n / 2) * ((√(n / 2))⁻¹ * ∫ t in (0)..(√(n / 2) * y), hermiteFunction k t) := by
  rw [hermiteEnsembleFunction_eq_dilatedHermiteFunction,
    (integrable_dilatedHermiteFunction _ _).meanPrimitive_eq_intervalIntegral_of_even fun x ↦ by
      rw [dilatedHermiteFunction_neg, hk.neg_one_pow, one_mul]]
  simp only [dilatedHermiteFunction_def, intervalIntegral.integral_const_mul]
  rcases eq_or_ne √((n : ℝ) / 2) 0 with hs | hs
  · simp [hs]
  · rw [intervalIntegral.integral_comp_mul_left (hermiteFunction k) hs, mul_zero, smul_eq_mul]

/-- **The mean primitives of the Hermite functions of the ensembles are `O(1 / n)` in the bulk.**
For `b < 2` and `d`, the mean primitives of the functions `φₖ` of the ensemble of size `n`, for even
`k ≥ n - d`, are at most `C / n` on `[-b, b]`, uniformly in `k` and in all large `n`. -/
theorem exists_eventually_forall_mul_abs_meanPrimitive_hermiteEnsembleFunction_le {b : ℝ}
    (hb : b < 2) (d : ℕ) :
    ∃ C, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Even k → n ≤ k + d → ∀ y, |y| ≤ b →
      n * |meanPrimitive (hermiteEnsembleFunction n k) y| ≤ C := by
  obtain ⟨c, hc, hbulk⟩ := exists_eventually_forall_abs_sqrt_div_two_mul_le hb d
  obtain ⟨C, hC⟩ := exists_eventually_forall_abs_integral_hermiteFunction_le hc
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
  refine ⟨2 * C, ?_⟩
  filter_upwards [hbulk, eventually_ge_atTop (k₀ + 2 * d + 1)] with n hn hnk k hke hk y hy
  have h := hk₀ k (by omega) _ (hn k hk y hy)
  rw [meanPrimitive_hermiteEnsembleFunction_of_even n hke]
  set I := ∫ t in (0)..(√(n / 2) * y), hermiteFunction k t
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = n / 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * k + 1 := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 < √r := sqrt_pos.2 (by linarith)
  have hs0 : 0 < s := by rw [hs]; positivity
  have hrs : r ≤ s := by
    have : (n : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : n ≤ 2 * k)
    linarith
  -- the left side is `2 r^(3/4) |I|`, which is at most `2 s^(3/4) |I| ≤ 2 C`
  have hq : 0 < √√s := sqrt_pos.2 (sqrt_pos.2 hs0)
  have hs4 : √s * √√s * √√s = s := by
    rw [mul_assoc, mul_self_sqrt (sqrt_nonneg _), mul_self_sqrt hs0.le]
  rw [← hs] at h
  have hI : √s * √√s * |I| ≤ C := by
    refine le_of_mul_le_mul_right ?_ hq
    calc √s * √√s * |I| * √√s = s * |I| := by linear_combination |I| * hs4
      _ ≤ C * √√s := h
  have hnr : (n : ℝ) = 2 * √r ^ 2 := by rw [sq_sqrt (by linarith), hr]; ring
  calc (n : ℝ) * |√√(n / 2) * ((√(n / 2))⁻¹ * I)| = 2 * (√r * √√r * |I|) := by
        rw [← hr, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos (inv_pos.2 hr0), hnr]
        field_simp
    _ ≤ 2 * (√s * √√s * |I|) := by gcongr
    _ ≤ 2 * C := by gcongr

/-- **The Hermite equation at the scale of the ensembles**:
`φₖ''(x) = (n / 2) ((n / 2) x² - (2k + 1)) φₖ(x)` for the functions `φₖ` of the ensemble of
size `n`. -/
theorem hasDerivAt_deriv_hermiteEnsembleFunction (n k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (hermiteEnsembleFunction n k))
      (n / 2 * (n / 2 * x ^ 2 - (2 * k + 1)) * hermiteEnsembleFunction n k x) x := by
  have h := hasDerivAt_deriv_dilatedHermiteFunction √(n / 2) k x
  rwa [mul_pow, sq_sqrt (by positivity), ← hermiteEnsembleFunction_eq_dilatedHermiteFunction] at h

/-- **Second derivatives of the Hermite kernel.** For the Hermite kernel
`Kₙ(x, y) = ∑_{k < n} φₖ(x) φₖ(y)` and `|y| ≤ 2`, the second derivative in `y` satisfies
`|∑_{k < n} φₖ(x) φₖ''(y)| ≤ n² √Kₙ(x, x) √Kₙ(y, y)`, by the Hermite equation and the
Cauchy–Schwarz inequality. -/
theorem abs_sum_hermiteEnsembleFunction_mul_deriv_deriv_le (n : ℕ) (x : ℝ) {y : ℝ}
    (hy : |y| ≤ 2) :
    |∑ k ∈ Finset.range n,
        hermiteEnsembleFunction n k x * deriv (deriv (hermiteEnsembleFunction n k)) y| ≤
      n ^ 2 * (√(hermiteKernel n x x) * √(hermiteKernel n y y)) := by
  have hy2 : y ^ 2 ≤ 4 := by nlinarith [abs_nonneg y, sq_abs y]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
    (fun k ↦ |hermiteEnsembleFunction n k x|) fun k ↦ |hermiteEnsembleFunction n k y|
  simp only [pow_two, abs_mul_abs_self, ← hermiteKernel_eq_sum] at hcs
  have h2 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (n : ℝ) ^ 2)
  rw [Finset.mul_sum] at h2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans h2)
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
  have hcoef : |n / 2 * (n / 2 * y ^ 2 - (2 * k + 1))| ≤ (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), show (n : ℝ) ^ 2 = n / 2 * (2 * n) by ring]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity)
    · nlinarith [sq_nonneg y]
    · nlinarith [k.cast_nonneg (α := ℝ)]
  rw [(hasDerivAt_deriv_hermiteEnsembleFunction n k y).deriv, abs_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

end TauCeti.Probability
