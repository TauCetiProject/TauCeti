/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.BarnesG.Log
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Series
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Integrals.HalfLineRational
import TauCeti.Analysis.SpecialFunctions.Integrals.Periodic.Bernoulli
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.NumberTheory.ZetaValues

/-!
# The asymptotic expansion of the Barnes `G`-function on the slit plane

For `N ≥ 1` and `z` in the slit plane `ℂ ∖ (-∞, 0]`,
`Ln G(z + 1) = z² / 4 + z Ln Γ(z + 1) - (z (z + 1) / 2 + 1 / 12) log z - log A`
`  + ∑_{k=1}^{N-1} B_{2k+2} / (2k (2k + 1) (2k + 2) z^{2k}) + R_N(z)`
(DLMF 5.17.5), where `Ln G` and `Ln Γ` are the normalized holomorphic logarithms
`TauCeti.logBarnesG` and `TauCeti.logGamma`, `log` is the principal logarithm, `A` is the
Glaisher–Kinkelin constant, and the remainder is the periodic Bernoulli integral
`R_N(z) = 1 / ((2N + 1) (2N + 2)) ∫₀^∞ (B_{2N+2} - B_{2N+2}({t})) / (t + z)^{2N+1} dt`.

The remainder is holomorphic on the slit plane, with derivative `-r_{N+1}(z)`, where `r_{N+1}` is
the remainder of Stirling's series for `Ln Γ` (`TauCeti.stirlingSeriesRemainder`). This is how the
identity is proved: the difference of the two sides has derivative zero on the slit plane, so it is
constant, and its value is read off along the positive integers, where `G(n + 1)` is the product
`0! 1! ⋯ (n - 1)!`. There the identity becomes the asymptotic of the hyperfactorial
`∏_{k=1}^n k^k` that defines `A`, so the same argument proves that the defining limit of `A`
exists.

The remainder satisfies the sharp bound
`‖R_N(z)‖ < |B_{2N+2}| / (2N (2N + 1) (2N + 2) cos (arg z / 2)^{2N+1} ‖z‖^{2N})`, the absolute
value of the first omitted term `T_N(z)` divided by `cos (arg z / 2)^{2N+1}`. On `(0, ∞)` the
remainder `R_N` is real with the sign `(-1)^N`, and `R_N = T_N + R_{N+1}`. Consequently
`R_N(z) = O(‖z‖^{-2N})` and `R_N'(z) = O(‖z‖^{-2N-1})` uniformly on every closed sector
`|arg z| ≤ π - δ`. For example `-1 / (720 x²) < R_1(x) < 0` for real `x > 0`.

## Main declarations

* `TauCeti.barnesTerm`: the term `B_{2k+2} / (2k (2k + 1) (2k + 2) z^{2k})` of the expansion.
* `TauCeti.barnesRemainder`: the periodic Bernoulli remainder integral `R_N`.
* `TauCeti.glaisherConstant`: the Glaisher–Kinkelin constant `A`, with
  `TauCeti.tendsto_log_glaisherConstant` its defining hyperfactorial limit, and
  `TauCeti.sum_range_mul_log_eq_sub_barnesRemainder` the expansion of `∑_{k ≤ n} k log k` with
  exact remainder.
* `TauCeti.barnesRemainder_natCast`: at a natural number `n` the remainder is an integral over
  `(n, ∞)`.
* `TauCeti.logBarnesG_add_one_eq_add_barnesRemainder`: the expansion with exact remainder.
* `TauCeti.hasDerivAt_barnesRemainder`: `R_N' = -r_{N+1}`.
* `TauCeti.norm_barnesRemainder_lt`, `TauCeti.norm_barnesRemainder_lt_of_abs_arg_le`: the sharp
  slit-plane bound and its sector form.
* `TauCeti.isBigO_barnesRemainder`, `TauCeti.isBigO_deriv_barnesRemainder`: the remainder and its
  derivative are `O(‖z‖^{-2N})` and `O(‖z‖^{-2N-1})` on closed sectors.

## References

* [NIST DLMF, §5.17](https://dlmf.nist.gov/5.17), equations 5.17.4–5.17.5.
* G. Nemes, *Error bounds and exponential improvement for the asymptotic expansion of the Barnes
  G-function*, Proc. R. Soc. A **470** (2014), 20140534, arXiv:1406.2535v2, Theorems 1.1–1.2 and
  §§2–3 (the periodic Bernoulli remainder and its sector bound; the signs here follow the
  derivation in §2, which corrects the printed (1.8)).
* V. S. Adamchik, *Contributions to the theory of the Barnes function*, arXiv:math/0308086,
  Proposition 3.1 and Lemma 5.1.
-/

public section

open Bornology Complex Filter MeasureTheory Set Topology
open scoped Nat

namespace TauCeti

/-! ### The terms of the expansion -/

/-- The `k`-th term `B_{2k+2} / (2k (2k + 1) (2k + 2) z^{2k})` in the asymptotic expansion of
`Ln G(z + 1)`. For `k = 0` it evaluates to `0`. -/
def barnesTerm {𝕜 : Type*} [DivisionRing 𝕜] (k : ℕ) (z : 𝕜) : 𝕜 :=
  (bernoulli (2 * (k + 1)) : 𝕜) / ((2 * k : 𝕜) * (2 * k + 1) * (2 * k + 2) * z ^ (2 * k))

/-- Unfolding formula for `TauCeti.barnesTerm`. -/
theorem barnesTerm_def {𝕜 : Type*} [DivisionRing 𝕜] (k : ℕ) (z : 𝕜) :
    barnesTerm k z =
      (bernoulli (2 * (k + 1)) : 𝕜) / ((2 * k : 𝕜) * (2 * k + 1) * (2 * k + 2) * z ^ (2 * k)) :=
  (rfl)

/-- The `0`-th term of the expansion is `0`. -/
@[simp]
theorem barnesTerm_zero {𝕜 : Type*} [DivisionRing 𝕜] (z : 𝕜) : barnesTerm 0 z = 0 := by
  simp [barnesTerm_def]

/-- The first term of the expansion is `-1 / (720 z²)`. -/
@[simp]
theorem barnesTerm_one {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (z : 𝕜) :
    barnesTerm 1 z = -1 / (720 * z ^ 2) := by
  have h4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    norm_num
  simp only [barnesTerm_def, show 2 * (1 + 1) = 4 from rfl, h4, Nat.cast_one]
  push_cast
  ring

/-- Coercion of a real term of the expansion to `ℂ`. -/
@[simp]
theorem ofReal_barnesTerm (k : ℕ) (x : ℝ) : ((barnesTerm k x : ℝ) : ℂ) = barnesTerm k (x : ℂ) := by
  simp [barnesTerm_def]

/-- The norm of a term of the expansion depends only on `‖z‖`. -/
theorem norm_barnesTerm (k : ℕ) (z : ℂ) :
    ‖barnesTerm k z‖ =
      |(bernoulli (2 * (k + 1)) : ℝ)| /
        ((2 * k : ℝ) * (2 * k + 1) * (2 * k + 2) * ‖z‖ ^ (2 * k)) := by
  have h : ((2 * k : ℂ) * (2 * k + 1) * (2 * k + 2)) =
      (((2 * k : ℝ) * (2 * k + 1) * (2 * k + 2) : ℝ) : ℂ) := by push_cast; ring
  rw [barnesTerm_def, ← Complex.ofReal_ratCast, h, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k * (2 * k + 1) * (2 * k + 2))]

/-- For `k ≥ 1`, the derivative of the `k`-th term of the expansion is minus the `(k + 1)`-th term
of Stirling's series. -/
theorem hasDerivAt_barnesTerm {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (barnesTerm k) (-stirlingTerm (k + 1) z) z := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hd := (hasDerivAt_const z ((bernoulli (2 * (j + 1 + 1)) : ℂ))).div
    (((hasDerivAt_pow (2 * (j + 1)) z).const_mul
      ((2 * ((j + 1 : ℕ) : ℂ)) * (2 * ((j + 1 : ℕ) : ℂ) + 1) * (2 * ((j + 1 : ℕ) : ℂ) + 2))))
    (mul_ne_zero (by norm_cast) (pow_ne_zero _ hz))
  refine hd.congr_deriv ?_
  rw [stirlingTerm_def, show 2 * (j + 1 + 1) - 1 = 2 * j + 1 + 1 + 1 by omega,
    show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
  push_cast
  field_simp
  ring

/-! ### The remainder -/

/-- The remainder
`R_N(z) = 1 / ((2N + 1) (2N + 2)) ∫₀^∞ (B_{2N+2} - B_{2N+2}({t})) / (t + z)^{2N+1}`
of the asymptotic expansion of `Ln G(z + 1)` after the terms with `k < N`. It is meaningful for
`N ≥ 1` and `z` in the slit plane. -/
noncomputable def barnesRemainder (N : ℕ) (z : ℂ) : ℂ :=
  ((2 * N + 1 : ℂ) * (2 * N + 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
    (((bernoulli (2 * (N + 1)) : ℝ) - bernoulliFun (2 * (N + 1)) (Int.fract t) : ℝ) : ℂ) /
      ((t : ℂ) + z) ^ (2 * N + 1)

/-- Unfolding formula for `TauCeti.barnesRemainder`. -/
theorem barnesRemainder_def (N : ℕ) (z : ℂ) :
    barnesRemainder N z = ((2 * N + 1 : ℂ) * (2 * N + 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
      (((bernoulli (2 * (N + 1)) : ℝ) - bernoulliFun (2 * (N + 1)) (Int.fract t) : ℝ) : ℂ) /
        ((t : ℂ) + z) ^ (2 * N + 1) :=
  (rfl)

/-- On the real axis the remainder is the real integral
`1 / ((2N + 1) (2N + 2)) ∫₀^∞ (B_{2N+2} - B_{2N+2}({t})) / (t + x)^{2N+1}`. -/
theorem barnesRemainder_ofReal (N : ℕ) (x : ℝ) :
    barnesRemainder N x = (((2 * N + 1 : ℝ) * (2 * N + 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
      ((bernoulli (2 * (N + 1)) : ℝ) - bernoulliFun (2 * (N + 1)) (Int.fract t)) /
        (t + x) ^ (2 * N + 1) : ℝ) := by
  rw [barnesRemainder_def, Complex.ofReal_mul, ← integral_complex_ofReal]
  push_cast
  simp

/-- At a natural number `n` the remainder is the integral
`1 / ((2N + 1) (2N + 2)) ∫_n^∞ (B_{2N+2} - B_{2N+2}({x})) / x^{2N+1} dx`. -/
theorem barnesRemainder_natCast (N n : ℕ) :
    barnesRemainder N n = (((2 * N + 1 : ℝ) * (2 * N + 2))⁻¹ * ∫ x in Ioi (n : ℝ),
      ((bernoulli (2 * (N + 1)) : ℝ) - bernoulliFun (2 * (N + 1)) (Int.fract x)) /
        x ^ (2 * N + 1) : ℝ) := by
  have h := integral_comp_add_right_Ioi (fun x : ℝ ↦ ((bernoulli (2 * (N + 1)) : ℝ) -
    bernoulliFun (2 * (N + 1)) (Int.fract x)) / x ^ (2 * N + 1)) 0 (n : ℝ)
  simp only [Int.fract_add_natCast, zero_add] at h
  rw [← h, ← Complex.ofReal_natCast, barnesRemainder_ofReal]

/-- For `N ≥ 1` the remainder has derivative `-r_{N+1}(z)` on the slit plane, where `r_{N+1}` is
the remainder of Stirling's series for `Ln Γ`. -/
theorem hasDerivAt_barnesRemainder {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (barnesRemainder N) (-stirlingSeriesRemainder (N + 1) z) z := by
  have hint := integrableOn_bernoulli_sub_bernoulliFun_div_pow_Ioi (N + 1)
    (by omega : 2 ≤ 2 * N + 1) hz
  have hd := (hasDerivAt_integral_div_ofReal_add_pow hz hint).const_mul
    ((2 * N + 1 : ℂ) * (2 * N + 2))⁻¹
  refine hd.congr_deriv ?_
  rw [stirlingSeriesRemainder_eq_integral (by omega) hz]
  have h2N : (2 * N + 1 : ℂ) ≠ 0 := by norm_cast
  have hfun : (fun u : ℝ ↦ (((bernoulli (2 * (N + 1)) : ℝ) -
        bernoulliFun (2 * (N + 1)) (Int.fract u) : ℝ) : ℂ) /
        ((2 * ((N + 1 : ℕ) : ℂ)) * ((u : ℂ) + z) ^ (2 * (N + 1)))) =
      fun u : ℝ ↦ (2 * N + 2 : ℂ)⁻¹ * ((((bernoulli (2 * (N + 1)) : ℝ) -
        bernoulliFun (2 * (N + 1)) (Int.fract u) : ℝ) : ℂ) / ((u : ℂ) + z) ^ (2 * N + 1 + 1)) := by
    ext u
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    push_cast
    field_simp
  rw [hfun, integral_const_mul]
  push_cast
  field_simp

/-- For `N ≥ 1` the remainder is holomorphic on the slit plane. -/
theorem differentiableOn_barnesRemainder {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (barnesRemainder N) slitPlane := fun _ hz ↦
  (hasDerivAt_barnesRemainder hN hz).differentiableAt.differentiableWithinAt

/-- For `N ≥ 1` the derivative of the remainder is `-r_{N+1}(z)` on the slit plane. -/
theorem deriv_barnesRemainder {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (barnesRemainder N) z = -stirlingSeriesRemainder (N + 1) z :=
  (hasDerivAt_barnesRemainder hN hz).deriv

/-! ### Decay of the remainder along the positive reals -/

/-- The norm of the normalising constant `(2N + 1) (2N + 2)` of the remainder. -/
private theorem norm_barnesRemainder_const (N : ℕ) :
    ‖(2 * N + 1 : ℂ) * (2 * N + 2)‖ = (2 * N + 1 : ℝ) * (2 * N + 2) := by
  exact_mod_cast Complex.norm_natCast ((2 * N + 1) * (2 * N + 2))

/-- A crude bound for the remainder on the positive real axis, from `|B_{2N+2}({t})| ≤ |B_{2N+2}|`.
-/
private theorem norm_barnesRemainder_ofReal_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    ‖barnesRemainder N x‖ ≤ ((2 * N + 1 : ℝ) * (2 * N + 2))⁻¹ *
      (2 * |(bernoulli (2 * (N + 1)) : ℝ)|) * ((2 * N : ℝ) * x ^ (2 * N))⁻¹ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set B : ℝ := (bernoulli (2 * (M + 1 + 1)) : ℝ)
  have hexp : 2 * (M + 1) + 1 = 2 * M + 1 + 2 := by ring
  have hint : IntegrableOn (fun t : ℝ ↦ 2 * |B| * (1 / (x + t) ^ (2 * M + 1 + 2))) (Ioi 0) :=
    (integrableOn_Ioi_one_div_add_pow_iff.mpr hx).const_mul _
  have hval : ∫ t in Ioi (0 : ℝ), 2 * |B| * (1 / (x + t) ^ (2 * M + 1 + 2)) =
      2 * |B| * ((2 * ((M + 1 : ℕ) : ℝ)) * x ^ (2 * (M + 1)))⁻¹ := by
    rw [integral_const_mul, integral_Ioi_one_div_add_pow hx.le,
      show 2 * M + 1 + 1 = 2 * (M + 1) by ring]
    push_cast
    ring
  have hle : ‖∫ t in Ioi (0 : ℝ), ((B - bernoulliFun (2 * (M + 1 + 1)) (Int.fract t) : ℝ) : ℂ) /
      ((t : ℂ) + x) ^ (2 * (M + 1) + 1)‖ ≤
      2 * |B| * ((2 * ((M + 1 : ℕ) : ℝ)) * x ^ (2 * (M + 1)))⁻¹ := by
    rw [← hval]
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < x + t := by have := mem_Ioi.mp ht; linarith
    have hB : |B - bernoulliFun (2 * (M + 1 + 1)) (Int.fract t)| ≤ 2 * |B| := by
      have := abs_bernoulliFun_even_fract_le (M + 1 + 1) t
      have := abs_sub B (bernoulliFun (2 * (M + 1 + 1)) (Int.fract t))
      linarith
    rw [← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (by linarith : 0 < t + x) (2 * (M + 1) + 1)),
      hexp, add_comm t x, mul_one_div]
    exact div_le_div_of_nonneg_right hB (by positivity)
  rw [barnesRemainder_def, norm_mul, norm_inv, norm_barnesRemainder_const, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private theorem tendsto_barnesRemainder_natCast {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun n : ℕ ↦ barnesRemainder N n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 * N : ℝ) * (n : ℝ) ^ (2 * N)) atTop atTop :=
    ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  refine squeeze_zero_norm' ?_ (by
    simpa using (hpow.inv_tendsto_atTop).const_mul
      (((2 * N + 1 : ℝ) * (2 * N + 2))⁻¹ * (2 * |(bernoulli (2 * (N + 1)) : ℝ)|)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa using norm_barnesRemainder_ofReal_le hN (x := n) (by exact_mod_cast hn)

private theorem tendsto_barnesTerm_natCast {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ barnesTerm k (n : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_barnesTerm, Complex.norm_natCast]
  exact tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity))

/-! ### The Glaisher–Kinkelin constant and the exact expansion -/

/-- The **Glaisher–Kinkelin constant** `A ≈ 1.2824`, defined through the asymptotic
`∏_{k=1}^n k^k ∼ A n^{n²/2 + n/2 + 1/12} e^{-n²/4}` of the hyperfactorial: `log A` is the limit of
`∑_{k ≤ n} k log k - (n² / 2 + n / 2 + 1 / 12) log n + n² / 4`. That this limit exists is
`TauCeti.tendsto_log_glaisherConstant`. -/
noncomputable def glaisherConstant : ℝ :=
  Real.exp (limUnder atTop fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (k : ℝ) * Real.log k -
    ((n : ℝ) ^ 2 / 2 + n / 2 + 1 / 12) * Real.log n + (n : ℝ) ^ 2 / 4)

/-- The Glaisher–Kinkelin constant is positive. -/
theorem glaisherConstant_pos : 0 < glaisherConstant :=
  Real.exp_pos _

/-- `G(n + 1) = 0! 1! ⋯ (n - 1)!` and `Γ(n + 1) = n!` combine to the hyperfactorial:
`∑_{k < n} log k! - n log n! = -∑_{k ≤ n} k log k`. -/
private theorem sum_log_factorial_sub_mul_log_factorial (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.log (k ! : ℝ) - n * Real.log (n ! : ℝ) =
      -∑ k ∈ Finset.range (n + 1), (k : ℝ) * Real.log k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1), Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    push_cast
    linear_combination ih

/-- The difference of the two sides of the expansion, which is constant on the slit plane. -/
private noncomputable def barnesDefect (N : ℕ) (z : ℂ) : ℂ :=
  logBarnesG (z + 1) - (z ^ 2 / 4 + z * logGamma (z + 1) -
    (z * (z + 1) / 2 + 1 / 12) * Complex.log z + ∑ k ∈ Finset.Ico 1 N, barnesTerm k z +
      barnesRemainder N z)

private theorem hasDerivAt_barnesDefect {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (barnesDefect N) 0 z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz1 : z + 1 ∈ slitPlane := by simpa using add_ofReal_mem_slitPlane hz zero_le_one
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 4) (2 * z / 4) z := by
    simpa using (hasDerivAt_pow 2 z).div_const 4
  have hlg : HasDerivAt (fun w ↦ w * logGamma (w + 1))
      (1 * logGamma (z + 1) + z * Complex.digamma (z + 1)) z :=
    (hasDerivAt_id z).mul ((hasDerivAt_logGamma hz1).comp_add_const z 1)
  have hP : HasDerivAt (fun w : ℂ ↦ (w * (w + 1) / 2 + 1 / 12) * Complex.log w)
      ((1 * (z + 1) + z * 1) / 2 * Complex.log z + (z * (z + 1) / 2 + 1 / 12) * z⁻¹) z :=
    ((((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const 1)).div_const 2).add_const
      (1 / 12)).mul (Complex.hasDerivAt_log hz)
  have hsum : HasDerivAt (fun w ↦ ∑ k ∈ Finset.Ico 1 N, barnesTerm k w)
      (∑ k ∈ Finset.Ico 1 N, -stirlingTerm (k + 1) z) z :=
    HasDerivAt.fun_sum fun k hk ↦ hasDerivAt_barnesTerm (Finset.mem_Ico.mp hk).1 hz0
  have hD := (hasDerivAt_logBarnesG_add_one hz).sub
    ((((hsq.add hlg).sub hP).add hsum).add (hasDerivAt_barnesRemainder hN hz))
  convert hD using 1
  · rfl
  -- Stirling's series for `Ln Γ(z + 1) = Ln Γ(z) + log z` cancels every other term.
  have hstir := logGamma_eq_stirling_add_remainder (N + 1) z
  have hshift := logGamma_add_one hz
  have hsplit : ∑ j ∈ Finset.Ico 1 (N + 1), stirlingTerm j z =
      stirlingTerm 1 z + ∑ k ∈ Finset.Ico 1 N, stirlingTerm (k + 1) z := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_Ico_add' (fun j ↦ stirlingTerm j z)]
  have hT1 : stirlingTerm 1 z = z⁻¹ / 12 := by rw [stirlingTerm_one]; ring
  have hinv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  rw [Finset.sum_neg_distrib]
  push_cast at hstir
  linear_combination hshift + hstir + hsplit + hT1 - (z + 1) / 2 * hinv

private theorem barnesDefect_eq_barnesDefect_one {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ slitPlane) : barnesDefect N z = barnesDefect N 1 :=
  isOpen_slitPlane.is_const_of_deriv_eq_zero
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    (fun _ hw ↦ (hasDerivAt_barnesDefect hN hw).differentiableAt.differentiableWithinAt)
    (fun _ hw ↦ (hasDerivAt_barnesDefect hN hw).deriv) hz one_mem_slitPlane

private theorem barnesDefect_natCast (N n : ℕ) :
    barnesDefect N n = -((∑ k ∈ Finset.range (n + 1), (k : ℝ) * Real.log k -
      ((n : ℝ) ^ 2 / 2 + n / 2 + 1 / 12) * Real.log n + (n : ℝ) ^ 2 / 4 : ℝ) : ℂ) -
      ∑ k ∈ Finset.Ico 1 N, barnesTerm k (n : ℂ) - barnesRemainder N n := by
  have hG : logBarnesG ((n : ℂ) + 1) = (∑ k ∈ Finset.range n, Real.log (k ! : ℝ) : ℝ) := by
    have h := logBarnesG_ofReal (x := (n : ℝ) + 1) (by positivity)
    push_cast at h
    have hprod : (∏ k ∈ Finset.range n, (k ! : ℂ)) =
        ((∏ k ∈ Finset.range n, (k ! : ℝ) : ℝ) : ℂ) := by
      simp
    rw [h, barnesG_natCast_add_one, hprod, Complex.ofReal_re,
      Real.log_prod (fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hΓ : logGamma ((n : ℂ) + 1) = (Real.log (n ! : ℝ) : ℂ) := by
    have h := logGamma_ofReal (x := (n : ℝ) + 1) (by positivity)
    push_cast at h
    rw [h, Real.Gamma_nat_eq_factorial]
  have hfac := congrArg (fun x : ℝ ↦ (x : ℂ)) (sum_log_factorial_sub_mul_log_factorial n)
  push_cast at hfac
  rw [barnesDefect, hG, hΓ, ← Complex.natCast_log]
  push_cast
  linear_combination hfac

private theorem tendsto_glaisherSeq_barnesDefect {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun n : ℕ ↦ ((∑ k ∈ Finset.range (n + 1), (k : ℝ) * Real.log k -
      ((n : ℝ) ^ 2 / 2 + n / 2 + 1 / 12) * Real.log n + (n : ℝ) ^ 2 / 4 : ℝ) : ℂ))
      atTop (𝓝 (-barnesDefect N 1)) := by
  have hsum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ico 1 N, barnesTerm k (n : ℂ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Ico 1 N)
      fun k hk ↦ tendsto_barnesTerm_natCast (Finset.mem_Ico.mp hk).1
  have hlim := ((tendsto_const_nhds (x := -barnesDefect N 1)).sub hsum).sub
    (tendsto_barnesRemainder_natCast hN)
  rw [sub_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℂ) ∈ slitPlane := by
    rw [← Complex.ofReal_natCast, ofReal_mem_slitPlane]; exact_mod_cast hn
  rw [← barnesDefect_eq_barnesDefect_one hN hn', barnesDefect_natCast]
  ring

/-- The hyperfactorial asymptotic defining the Glaisher–Kinkelin constant:
`∑_{k ≤ n} k log k - (n² / 2 + n / 2 + 1 / 12) log n + n² / 4 → log A`. -/
theorem tendsto_log_glaisherConstant :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (k : ℝ) * Real.log k -
      ((n : ℝ) ^ 2 / 2 + n / 2 + 1 / 12) * Real.log n + (n : ℝ) ^ 2 / 4)
      atTop (𝓝 (Real.log glaisherConstant)) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_glaisherSeq_barnesDefect le_rfl)
  simp only [Function.comp_def, Complex.ofReal_re] at h
  rw [glaisherConstant, Real.log_exp, h.limUnder_eq]
  exact h

private theorem barnesDefect_one {N : ℕ} (hN : 1 ≤ N) :
    barnesDefect N 1 = -(Real.log glaisherConstant : ℂ) := by
  have h := tendsto_nhds_unique (tendsto_glaisherSeq_barnesDefect hN)
    ((Complex.continuous_ofReal.tendsto _).comp tendsto_log_glaisherConstant)
  linear_combination -h

/-- **The logarithm of the hyperfactorial with exact remainder**: for `N ≥ 1` and `n ≥ 1`,
`∑_{k ≤ n} k log k = (n² / 2 + n / 2 + 1 / 12) log n - n² / 4 + log A`
`  - ∑_{k=1}^{N-1} B_{2k+2} / (2k (2k + 1) (2k + 2) n^{2k}) - R_N(n)`. -/
theorem sum_range_mul_log_eq_sub_barnesRemainder {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * Real.log k =
      ((n : ℝ) ^ 2 / 2 + n / 2 + 1 / 12) * Real.log n - (n : ℝ) ^ 2 / 4 +
        Real.log glaisherConstant - ∑ k ∈ Finset.Ico 1 N, barnesTerm k (n : ℝ) -
          (barnesRemainder N n).re := by
  have h := barnesDefect_natCast N n
  rw [barnesDefect_eq_barnesDefect_one hN (natCast_mem_slitPlane.mpr (by omega)),
    barnesDefect_one hN] at h
  have hre := congrArg Complex.re h
  simp only [← Complex.ofReal_natCast, ← ofReal_barnesTerm, ← Complex.ofReal_sum,
    ← Complex.ofReal_neg, Complex.sub_re, Complex.ofReal_re] at hre ⊢
  linarith

/-- **Asymptotic expansion of the Barnes `G`-function with exact remainder** (DLMF 5.17.5): for
`N ≥ 1` and `z` in the slit plane,
`Ln G(z + 1) = z² / 4 + z Ln Γ(z + 1) - (z (z + 1) / 2 + 1 / 12) log z - log A`
`  + ∑_{k=1}^{N-1} B_{2k+2} / (2k (2k + 1) (2k + 2) z^{2k}) + R_N(z)`,
with `Ln G = logBarnesG`, `Ln Γ = logGamma`, `A` the Glaisher–Kinkelin constant and `R_N` the
periodic Bernoulli integral `TauCeti.barnesRemainder`. -/
theorem logBarnesG_add_one_eq_add_barnesRemainder {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ slitPlane) :
    logBarnesG (z + 1) = z ^ 2 / 4 + z * logGamma (z + 1) -
      (z * (z + 1) / 2 + 1 / 12) * Complex.log z - Real.log glaisherConstant +
        ∑ k ∈ Finset.Ico 1 N, barnesTerm k z + barnesRemainder N z := by
  have h := barnesDefect_eq_barnesDefect_one hN hz
  rw [barnesDefect_one hN, barnesDefect] at h
  linear_combination h

/-- Consecutive remainders differ by the first omitted term: `R_N(z) = T_N(z) + R_{N+1}(z)` on the
slit plane, for `N ≥ 1`. -/
theorem barnesRemainder_eq_barnesTerm_add {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ slitPlane) :
    barnesRemainder N z = barnesTerm N z + barnesRemainder (N + 1) z := by
  have h := logBarnesG_add_one_eq_add_barnesRemainder hN hz
  have h' := logBarnesG_add_one_eq_add_barnesRemainder (N := N + 1) (by omega) hz
  rw [Finset.sum_Ico_succ_top hN] at h'
  linear_combination h' - h

/-! ### Sign and sharp bounds -/

/-- On the positive real axis the remainder is real. -/
theorem barnesRemainder_ofReal_im (N : ℕ) (x : ℝ) : (barnesRemainder N x).im = 0 := by
  rw [barnesRemainder_ofReal, Complex.ofReal_im]

/-- On the positive real axis the remainder `R_N` has the sign `(-1)^N`, for `N ≥ 1`. -/
theorem neg_one_pow_mul_barnesRemainder_ofReal_re_pos {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : 0 < x) : 0 < (-1 : ℝ) ^ N * (barnesRemainder N x).re := by
  have hpos := integral_neg_one_pow_succ_mul_bernoulli_sub_bernoulliFun_div_pow_pos
    (n := N + 1) (k := 2 * N + 1) (by omega) (by omega) hx
  rw [barnesRemainder_ofReal, Complex.ofReal_re, mul_left_comm, ← integral_const_mul]
  refine mul_pos (by positivity) (hpos.trans_eq (setIntegral_congr_fun measurableSet_Ioi
    fun t _ ↦ ?_))
  ring

/-- The norm of the remainder on the positive real axis is `(-1)^N R_N(x)`. -/
private theorem norm_barnesRemainder_ofReal {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    ‖barnesRemainder N x‖ = (-1 : ℝ) ^ N * (barnesRemainder N x).re := by
  have h := neg_one_pow_mul_barnesRemainder_ofReal_re_pos hN hx
  rw [← abs_of_pos h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, barnesRemainder_ofReal,
    Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

/-- Comparison of the remainder on the slit plane with its value on the positive real axis at
`‖z‖`: `‖R_N(z)‖ ≤ ‖R_N(‖z‖)‖ / cos (arg z / 2)^{2N+1}`, for `N ≥ 1`. -/
theorem norm_barnesRemainder_le_norm_ofReal_div_cos_half_arg {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ slitPlane) :
    ‖barnesRemainder N z‖ ≤
      ‖barnesRemainder N ‖z‖‖ / Real.cos (z.arg / 2) ^ (2 * N + 1) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have hint : ∫ t in Ioi (0 : ℝ), (-1 : ℝ) ^ (N + 1 + 1) *
        ((bernoulli (2 * (N + 1)) : ℝ) - bernoulliFun (2 * (N + 1)) (Int.fract t)) /
          (t + ‖z‖) ^ (2 * N + 1) =
      (-1 : ℝ) ^ N * ∫ t in Ioi (0 : ℝ),
        ((bernoulli (2 * (N + 1)) : ℝ) - bernoulliFun (2 * (N + 1)) (Int.fract t)) /
          (t + ‖z‖) ^ (2 * N + 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have h := norm_integral_bernoulli_sub_bernoulliFun_div_pow_le (N + 1)
    (by omega : 2 ≤ 2 * N + 1) hz
  rw [hint] at h
  rw [norm_barnesRemainder_ofReal hN hz_pos, barnesRemainder_ofReal, Complex.ofReal_re,
    barnesRemainder_def, norm_mul, norm_inv, norm_barnesRemainder_const]
  calc ((2 * N + 1 : ℝ) * (2 * N + 2))⁻¹ * ‖∫ t in Ioi (0 : ℝ),
        (((bernoulli (2 * (N + 1)) : ℝ) - bernoulliFun (2 * (N + 1)) (Int.fract t) : ℝ) : ℂ) /
          ((t : ℂ) + z) ^ (2 * N + 1)‖
      ≤ ((2 * N + 1 : ℝ) * (2 * N + 2))⁻¹ * ((Real.cos (z.arg / 2) ^ (2 * N + 1))⁻¹ *
          ((-1 : ℝ) ^ N * ∫ t in Ioi (0 : ℝ),
            ((bernoulli (2 * (N + 1)) : ℝ) - bernoulliFun (2 * (N + 1)) (Int.fract t)) /
              (t + ‖z‖) ^ (2 * N + 1))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem neg_one_pow_mul_barnesRemainder_ofReal_re_lt {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ N * (barnesRemainder N x).re < (-1 : ℝ) ^ N * barnesTerm N x := by
  have hrec := congrArg Complex.re
    (barnesRemainder_eq_barnesTerm_add hN (ofReal_mem_slitPlane.mpr hx))
  rw [Complex.add_re, ← ofReal_barnesTerm, Complex.ofReal_re] at hrec
  have hb := neg_one_pow_mul_barnesRemainder_ofReal_re_pos (N := N + 1) (by omega) hx
  rw [pow_succ] at hb
  rw [hrec]
  linarith

/-- On the positive real axis the real part of the Barnes remainder is a strict fraction
of the first omitted term. -/
theorem exists_mem_Ioo_barnesRemainder_ofReal_re_eq {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, (barnesRemainder N x).re = θ * barnesTerm N x := by
  have hR := neg_one_pow_mul_barnesRemainder_ofReal_re_pos hN hx
  have hlt := neg_one_pow_mul_barnesRemainder_ofReal_re_lt hN hx
  have hT := hR.trans hlt
  have hne := right_ne_zero_of_mul hT.ne'
  refine ⟨(barnesRemainder N x).re / barnesTerm N x, ?_, (div_mul_cancel₀ _ hne).symm⟩
  rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hT.ne')]
  exact ⟨div_pos hR hT, (div_lt_one hT).mpr hlt⟩

/-- On the positive real axis the remainder is smaller than the first omitted term:
`‖R_N(x)‖ < ‖T_N(x)‖` for `N ≥ 1` and `x > 0`. -/
theorem norm_barnesRemainder_ofReal_lt {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    ‖barnesRemainder N x‖ < ‖barnesTerm N (x : ℂ)‖ := by
  rw [norm_barnesRemainder_ofReal hN hx, ← ofReal_barnesTerm, Complex.norm_real, Real.norm_eq_abs]
  calc (-1 : ℝ) ^ N * (barnesRemainder N x).re
      < (-1 : ℝ) ^ N * barnesTerm N x :=
        neg_one_pow_mul_barnesRemainder_ofReal_re_lt hN hx
    _ ≤ |barnesTerm N x| := by
        refine le_trans (le_abs_self _) (le_of_eq ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Sharp remainder bound** on the slit plane: for `N ≥ 1`,
`‖R_N(z)‖ < ‖T_N(z)‖ / cos (arg z / 2)^{2N+1}`, where
`‖T_N(z)‖ = |B_{2N+2}| / (2N (2N + 1) (2N + 2) ‖z‖^{2N})` is the norm of the first omitted term. -/
theorem norm_barnesRemainder_lt {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖barnesRemainder N z‖ < ‖barnesTerm N z‖ / Real.cos (z.arg / 2) ^ (2 * N + 1) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have hcos_pos : 0 < Real.cos (z.arg / 2) := Complex.cos_half_arg_pos hz
  refine (norm_barnesRemainder_le_norm_ofReal_div_cos_half_arg hN hz).trans_lt ?_
  have h := norm_barnesRemainder_ofReal_lt hN hz_pos
  rw [norm_barnesTerm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)] at h
  rw [norm_barnesTerm]
  exact div_lt_div_of_pos_right h (by positivity)

/-- Sector form of the sharp remainder bound: for `N ≥ 1`, `0 < δ`, `|arg z| ≤ π - δ` and
`z ≠ 0`, `‖R_N(z)‖ < ‖T_N(z)‖ / sin (δ / 2)^{2N+1}`. -/
theorem norm_barnesRemainder_lt_of_abs_arg_le {N : ℕ} (hN : 1 ≤ N) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : |z.arg| ≤ Real.pi - δ) (hz0 : z ≠ 0) :
    ‖barnesRemainder N z‖ < ‖barnesTerm N z‖ / Real.sin (δ / 2) ^ (2 * N + 1) := by
  have hsin_pos := sin_half_pos_of_abs_arg_le hδ hz
  exact (norm_barnesRemainder_lt hN (Complex.mem_slitPlane_of_abs_arg_le hδ hz hz0)).trans_le
    (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hsin_pos _)
      (pow_le_pow_left₀ hsin_pos.le (Complex.sin_half_le_cos_half_arg_of_abs_arg_le hδ.le hz) _))

/-- For real `x > 0`, `-1 / (720 x²) < R_1(x) < 0`. -/
theorem barnesRemainder_one_ofReal_re_mem_Ioo {x : ℝ} (hx : 0 < x) :
    (barnesRemainder 1 x).re ∈ Ioo (-1 / (720 * x ^ 2)) 0 := by
  have hneg := neg_one_pow_mul_barnesRemainder_ofReal_re_pos le_rfl hx
  have hlt := norm_barnesRemainder_ofReal_lt le_rfl hx
  rw [norm_barnesRemainder_ofReal le_rfl hx, barnesTerm_one, norm_div, norm_neg, norm_one,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    show ‖(720 : ℂ)‖ = 720 by norm_num] at hlt
  rw [pow_one] at hneg hlt
  exact ⟨by rw [neg_div]; linarith, by linarith⟩

/-- The remainder `R_N(z)` is `O(‖z‖^{-2N})` as `z → ∞` in every closed sector `|arg z| ≤ π - δ`,
for `N ≥ 1` and `0 < δ`. -/
theorem isBigO_barnesRemainder {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    barnesRemainder N =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ Real.pi - δ}]
      fun z : ℂ ↦ (‖z‖ ^ (2 * N))⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (|(bernoulli (2 * (N + 1)) : ℝ)| /
    ((2 * N : ℝ) * (2 * N + 1) * (2 * N + 2) * Real.sin (δ / 2) ^ (2 * N + 1))) ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz0 hz
  have h := (norm_barnesRemainder_lt_of_abs_arg_le hN hδ hz (norm_pos_iff.mp hz0)).le
  rw [norm_barnesTerm] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) _))]
  field_simp

/-- The derivative of the remainder is `O(‖z‖^{-2N-1})` as `z → ∞` in every closed sector
`|arg z| ≤ π - δ`, for `N ≥ 1` and `0 < δ`. -/
theorem isBigO_deriv_barnesRemainder {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    deriv (barnesRemainder N) =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ Real.pi - δ}]
      fun z : ℂ ↦ (‖z‖ ^ (2 * N + 1))⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (|(bernoulli (2 * (N + 1)) : ℝ)| /
    ((2 * (N + 1 : ℕ) : ℝ) * (2 * (N + 1 : ℕ) - 1) * Real.sin (δ / 2) ^ (2 * (N + 1)))) ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz0 hz
  have hz0' : z ≠ 0 := norm_pos_iff.mp hz0
  rw [deriv_barnesRemainder hN (Complex.mem_slitPlane_of_abs_arg_le hδ hz hz0'), norm_neg]
  have h := (norm_stirlingSeriesRemainder_lt_of_abs_arg_le (n := N + 1) (by omega) hδ hz hz0').le
  rw [norm_stirlingTerm, show 2 * (N + 1) - 1 = 2 * N + 1 by omega] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) _))]
  field_simp

end TauCeti
