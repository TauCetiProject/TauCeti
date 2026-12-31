/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Tail
public import TauCeti.MeasureTheory.Function.L2Space.TailConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Analysis.SpecialFunctions.Airy.RealIntegral
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Integral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Integral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Pow.ForwardDiff
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The Hermite functions at the turning point

The Hermite function `ψₙ` (`TauCeti.hermiteFunction`) solves `ψ'' = (x² - 2n - 1) ψ`, which
oscillates for `x² < 2n + 1` and decays beyond: its turning point is `x = √(2n + 1)`. Near the
asymptotically equivalent centre `√(2n)`, on the scale `n^{-1/6}`, it is an Airy function
(Plancherel–Rotach asymptotics at the soft edge): with `x = √(2n) + σ / (√2 n^{1/6})`,

`2^{-1/4} n^{1/12} ψₙ(x) → Ai(σ)` as `n → ∞`, locally uniformly in `σ`,

and for every `s` these rescaled functions are bounded by `C exp(-σ)` on `[s, ∞)`, uniformly in
large `n`. These are the two inputs of the soft-edge limit of the Hermite kernel, whose edge
rescaling is built from `ψₙ` and `ψₙ₋₁` near `√(2n)`: the convergence identifies the limit kernel
with the Airy kernel, and the uniform exponential bound dominates the rescaled kernels on
half-lines.

## Method

Writing `X = √2 x`, the Hermite function is a Gaussian Fourier integral of `(b + i s)ⁿ` along any
horizontal line, indexed by a real `b` (`TauCeti.hermiteFunction_div_sqrt_two_eq_integral`), with
phase `n log(b + i s) - s² / 2 + i (b - X) s`. When `X = 2√n` this phase has a double saddle at
`s = 0` on the line `b = √n`. At the edge `X = 2√n + σ n^{-1/6}` we take `b = X / 2 + 2 n^{1/6}`,
slightly past it, and substitute `s = n^{1/6} τ`. This integrand equals `bⁿ` at `τ = 0`, so we
move `bⁿ` and the Jacobian `n^{1/6}` out of the integral into the prefactor, which leaves the
normalized integrand `(1 + i n^{1/6} τ / b)ⁿ exp(-n^{1/3} τ² / 2 + i (b - X) n^{1/6} τ)`. This
normalized integrand converges to `exp(-i τ³/3 - 2τ² + i (4 - σ) τ)` and is dominated by a
Gaussian in `τ`. Stirling's formula gives the limit of the prefactor, and dominated convergence
produces the Airy integral along the line `Im t = 2`
(`TauCeti.integral_cexp_I_mul_cube_div_three_add_mul_add_mul_I`).

For the uniform bound fix `s`. Because `b - X/2` does not depend on `σ`, for `σ ≥ s` and `n` large
enough depending on `s`, the prefactor (which carries `bⁿ`) is at most `C(s) exp(-σ)` and the
normalized integrand is dominated by `exp(-τ²/2)`.

## Main definitions

* `TauCeti.edgeHermiteFunction m n`: the function `ψₘ` rescaled around the centre `√(2n)`.
* `TauCeti.edgeShift M N`: the change of the edge variable between the sizes `N` and `M`.

## Main results

* `TauCeti.tendsto_edgeHermiteFunction_self`: joint convergence as `n → ∞` and `σ → σ₀`;
* `TauCeti.tendstoLocallyUniformly_edgeHermiteFunction_self`: locally uniform convergence to `Ai`;
* `TauCeti.exists_abs_edgeHermiteFunction_self_le`: the uniform exponential bound on half-lines;
* `TauCeti.edgeShift_eq_iff`, `TauCeti.edgeShift_self`, `TauCeti.edgeShift_edgeShift`: the
  characteristic property of the change of the edge variable, and its composition;
* `TauCeti.tendsto_edgeShift_add_one` shows that shifting the edge coordinate from size `n + 1`
  to size `n` preserves its limit;
* `TauCeti.edgeHermiteFunction_eq_mul_dilatedHermiteFunction`,
  `TauCeti.superexponentialDecay_edgeHermiteFunction`: the rescaled functions are multiples of
  translates of dilated Hermite functions, and decay superexponentially;
* `TauCeti.rpow_one_div_six_sq_eq`: the factor in this identity normalizes ladder sums;
* `TauCeti.tendsto_edgeHermiteFunction_pred`: joint convergence to `Ai` of the functions `ψₙ₋₁`
  rescaled around `√(2n)`, the centre of `ψₙ`;
* `TauCeti.exists_abs_edgeHermiteFunction_le`: the bound `C exp(-t / 2)` on half-lines for both;
* `TauCeti.tendsto_integral_edgeHermiteFunction_two_mul_div_two`: the integrals of the functions
  `ψₙ`, `n` even, rescaled around `√(2n)` tend to `2`;
* `TauCeti.hasDerivAt_deriv_edgeHermiteFunction`: the Hermite equation in the edge variable;
* `TauCeti.tendstoExpTail_edgeHermiteFunction_self`,
  `TauCeti.tendstoExpTail_deriv_edgeHermiteFunction_self` and their companions for `ψₙ₋₁`: the
  rescaled functions tend to `Ai` and their derivatives to `Ai'`, with common exponential tails.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §3.7 (edge scaling of the Hermite functions, proof of Theorem 3.1.4).
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, Theorem 8.22.9.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped Nat Real Topology

namespace TauCeti

/-! ### Powers and square roots in terms of the sixth root

For `r = n^{1/6}` the numbers `n^{1/12}`, `√(2n)` and `√(n / 2)` are `√r`, `√2 r³` and `r³ / √2`. -/

/-- `(2^{-1/4})² = 1 / √2`. -/
private theorem rpow_neg_one_div_four_sq : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (√2)⁻¹ := by
  rw [← Real.rpow_mul_natCast zero_le_two, Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two]
  norm_num

/-- `n^{1/12} = √(n^{1/6})`. -/
private theorem rpow_one_div_twelve_eq_sqrt_rpow_one_div_six (n : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / 12) = √((n : ℝ) ^ ((1 : ℝ) / 6)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n.cast_nonneg]
  norm_num

/-- `√(2 r⁶) = √2 r³` for `0 ≤ r`. -/
private theorem sqrt_two_mul_pow_six {r : ℝ} (hr : 0 ≤ r) : √(2 * r ^ 6) = √2 * r ^ 3 := by
  rw [Real.sqrt_mul zero_le_two, show r ^ 6 = (r ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- `√(r⁶ / 2) = r³ / √2` for `0 ≤ r`. -/
private theorem sqrt_pow_six_div_two {r : ℝ} (hr : 0 ≤ r) : √(r ^ 6 / 2) = r ^ 3 / √2 := by
  rw [Real.sqrt_div' _ zero_le_two, show r ^ 6 = (r ^ 3) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-! ### Edge coordinates

We write `r = n^{1/6}`, `X = 2 r³ + σ / r` (so `X / √2 = √(2n) + σ / (√2 n^{1/6})`) and choose the
line `b = X / 2 + 2 r` of the representation. In `ε = r⁻¹` the relative distance to the saddle is
`b / r³ = 1 + ε² m` with `m = 2 + σ ε² / 2`. -/

/-- The edge point `X = 2 r³ + σ / r`, in the variable `X = √2 x`. -/
private def edgeX (r σ : ℝ) : ℝ := 2 * r ^ 3 + σ / r

/-- The line of integration `b = X / 2 + 2 r`. -/
private def edgeB (r σ : ℝ) : ℝ := edgeX r σ / 2 + 2 * r

/-- `m = 2 + σ ε² / 2`, so that `b / r³ = 1 + ε² m` for `ε = r⁻¹`. -/
private def edgeM (ε σ : ℝ) : ℝ := 2 + σ * ε ^ 2 / 2

/-- `D = b / r³ = 1 + ε² m`. -/
private def edgeD (ε σ : ℝ) : ℝ := 1 + ε ^ 2 * edgeM ε σ

/-- The line of integration in units of `r³`: `b = r³ D`. -/
private theorem edgeB_eq {r : ℝ} (hr : 0 < r) (σ : ℝ) : edgeB r σ = r ^ 3 * edgeD r⁻¹ σ := by
  simp only [edgeB, edgeX, edgeD, edgeM]
  field_simp
  ring

/-- The parameter `b` of the line of integration is positive when `D > 0`. -/
private theorem edgeB_pos {r : ℝ} (hr : 0 < r) {σ : ℝ} (hD : 0 < edgeD r⁻¹ σ) :
    0 < edgeB r σ := by
  rw [edgeB_eq hr]
  positivity

/-- `m = r² (D - 1)`. -/
private theorem edgeM_eq {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    edgeM r⁻¹ σ = r ^ 2 * (edgeD r⁻¹ σ - 1) := by
  rw [edgeD]
  field_simp
  ring

/-- On the half-line `σ ≥ s`, for `ε² |s| ≤ 1`: `m ≥ 1`, hence `D > 0`. -/
private theorem one_le_edgeM_and_edgeD_pos {ε s σ : ℝ} (hσ : s ≤ σ) (hs : ε ^ 2 * |s| ≤ 1) :
    1 ≤ edgeM ε σ ∧ 0 < edgeD ε σ := by
  have hm : 1 ≤ edgeM ε σ := by
    have : -|s| ≤ σ := (neg_abs_le s).trans hσ
    simp only [edgeM]
    nlinarith [sq_nonneg ε]
  refine ⟨hm, ?_⟩
  simp only [edgeD]
  positivity

/-- `D₀ = 1 + 2 ε² ≥ 1` at `σ = 0`. -/
private theorem one_le_edgeD_zero (ε : ℝ) : 1 ≤ edgeD ε 0 := by
  simp only [edgeD, edgeM]
  nlinarith [sq_nonneg ε]

/-- The prefactor of the rescaled representation; it carries `bⁿ` and the Jacobian `r`. -/
private def edgePref (n : ℕ) (r σ : ℝ) : ℝ :=
  2 ^ (-(1 / 4 : ℝ)) * √r * r * edgeB r σ ^ n *
    Real.exp (edgeX r σ ^ 2 / 4 + edgeB r σ ^ 2 / 2 - edgeX r σ * edgeB r σ) /
      (√(2 * π) * √(n ! * √π))

/-- The normalized integrand, in the variable `τ = s / r`, after `bⁿ` moves into the prefactor. -/
private def edgeG (n : ℕ) (r σ τ : ℝ) : ℂ :=
  (1 + ((r * τ / edgeB r σ : ℝ) : ℂ) * I) ^ n *
    cexp (-((r * τ : ℝ) : ℂ) ^ 2 / 2 + ((edgeB r σ - edgeX r σ) * (r * τ) : ℝ) * I)

/-- The limit integrand `exp(-i τ³/3 - 2τ² + i (4 - σ) τ)`. -/
private def edgeLimit (σ τ : ℝ) : ℂ :=
  cexp (-(τ : ℂ) ^ 3 / 3 * I - 2 * τ ^ 2 + (4 - σ) * τ * I)

/-- The rescaled representation: `2^{-1/4} √r ψₙ(X/√2) = pref ∫ g(τ) dτ`. -/
private theorem edge_rep (n : ℕ) {r : ℝ} (hr : 0 < r) (σ : ℝ) (hb : 0 < edgeB r σ) :
    ((2 ^ (-(1 / 4 : ℝ)) * √r * hermiteFunction n (edgeX r σ / √2) : ℝ) : ℂ) =
      (edgePref n r σ : ℂ) * ∫ τ : ℝ, edgeG n r σ τ := by
  have hsub : ∫ s : ℝ, ((edgeB r σ : ℂ) + s * I) ^ n *
      cexp (-(s : ℂ) ^ 2 / 2 + (edgeB r σ - edgeX r σ) * s * I) =
      (r : ℂ) * (edgeB r σ : ℂ) ^ n * ∫ τ : ℝ, edgeG n r σ τ := by
    have h := Measure.integral_comp_mul_left (fun s : ℝ => ((edgeB r σ : ℂ) + s * I) ^ n *
      cexp (-(s : ℂ) ^ 2 / 2 + (edgeB r σ - edgeX r σ) * s * I)) r
    rw [abs_inv, abs_of_pos hr] at h
    have h' := congrArg (fun z : ℂ => r • z) h
    simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h'
    rw [← h', Complex.real_smul, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    congr 1
    funext τ
    have hb0 : (edgeB r σ : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hfac : (edgeB r σ : ℂ) + ((r * τ : ℝ) : ℂ) * I =
        edgeB r σ * (1 + ((r * τ / edgeB r σ : ℝ) : ℂ) * I) := by
      push_cast
      field_simp
    simp only [edgeG]
    rw [hfac, mul_pow]
    push_cast
    ring
  rw [Complex.ofReal_mul, hermiteFunction_div_sqrt_two_eq_integral n (edgeX r σ) (edgeB r σ), hsub,
    edgePref]
  push_cast
  ring

/-! ### The limit of the prefactor -/

/-- `Λ = n log D + X²/4 + b²/2 - X b + n/2`, the logarithm of the prefactor up to Stirling's
normalization. -/
private def edgeLogPref (n : ℕ) (r σ : ℝ) : ℝ :=
  n * Real.log (edgeD r⁻¹ σ) + (edgeX r σ ^ 2 / 4 + edgeB r σ ^ 2 / 2 - edgeX r σ * edgeB r σ) +
    n / 2

/-- `n ≠ 0` when `n = r⁶` with `r > 0`. -/
private theorem ne_zero_of_pow_six {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) : n ≠ 0 := by
  rintro rfl
  exact (pow_pos hr 6).ne' (by exact_mod_cast hrn)

/-- Stirling's sequence is positive at `n = r⁶`, `r > 0`. -/
private theorem stirlingSeq_pos_of_pow_six {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) :
    0 < Stirling.stirlingSeq n :=
  (Real.sqrt_pos.2 Real.pi_pos).trans_le
    (Stirling.sqrt_pi_le_stirlingSeq (ne_zero_of_pow_six hr hrn))

/-- The square of the prefactor in terms of `Λ` and Stirling's sequence. -/
private theorem edgePref_sq {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ : ℝ)
    (hD : 0 < edgeD r⁻¹ σ) :
    edgePref n r σ ^ 2 =
      Real.exp (2 * edgeLogPref n r σ) / (4 * π * √π * Stirling.stirlingSeq n) := by
  have hn := ne_zero_of_pow_six hr hrn
  have hs := stirlingSeq_pos_of_pow_six hr hrn
  have hfact : (n ! : ℝ) = Stirling.stirlingSeq n * (√(2 * n) * (n / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀]
    positivity
  have hsqrt2n : √(2 * (n : ℝ)) = √2 * r ^ 3 := by
    rw [← hrn]
    exact sqrt_two_mul_pow_six hr.le
  have hpow : ((n : ℝ) / Real.exp 1) ^ n = r ^ (6 * n) * (Real.exp n)⁻¹ := by
    rw [div_pow, pow_mul, hrn, div_eq_mul_inv, ← Real.exp_natCast_mul, mul_one]
  set E := edgeX r σ ^ 2 / 4 + edgeB r σ ^ 2 / 2 - edgeX r σ * edgeB r σ
  have hexpΛ : Real.exp (2 * edgeLogPref n r σ) =
      edgeD r⁻¹ σ ^ (2 * n) * (Real.exp (2 * E) * Real.exp n) := by
    rw [edgeLogPref, show 2 * (n * Real.log (edgeD r⁻¹ σ) + E + n / 2) =
      (2 * n : ℕ) * Real.log (edgeD r⁻¹ σ) + 2 * E + n by push_cast; ring, Real.exp_add,
      Real.exp_add, Real.exp_natCast_mul, Real.exp_log hD]
    ring
  have hE2 : Real.exp E ^ 2 = Real.exp (2 * E) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have hnum : (2 ^ (-(1 / 4 : ℝ)) * √r * r * edgeB r σ ^ n * Real.exp E) ^ 2 =
      (√2)⁻¹ * r ^ 3 * (r ^ (6 * n) * edgeD r⁻¹ σ ^ (2 * n)) * Real.exp (2 * E) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, rpow_neg_one_div_four_sq,
      Real.sq_sqrt hr.le, hE2, edgeB_eq hr]
    ring
  have hden : (√(2 * π) * √(n ! * √π)) ^ 2 = 2 * π * (n ! * √π) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [edgePref, div_pow, hnum, hden, hfact, hsqrt2n, hpow, hexpΛ]
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  norm_num

/-- The prefactor is `exp Λ` over Stirling's normalization. -/
private theorem edgePref_eq {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ : ℝ)
    (hD : 0 < edgeD r⁻¹ σ) :
    edgePref n r σ = Real.exp (edgeLogPref n r σ) / √(4 * π * √π * Stirling.stirlingSeq n) := by
  have hb := edgeB_pos hr hD
  have h0 : 0 ≤ edgePref n r σ := by
    rw [edgePref]
    positivity
  have hs := stirlingSeq_pos_of_pow_six hr hrn
  rw [← Real.sqrt_sq h0, edgePref_sq hr hrn σ hD, Real.sqrt_div' _ (by positivity),
    show 2 * edgeLogPref n r σ = edgeLogPref n r σ + edgeLogPref n r σ by ring, Real.exp_add,
    Real.sqrt_mul_self (Real.exp_pos _).le]

/-- `ε = n^{-1/6} → 0`. -/
private theorem tendsto_edgeEps :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ ((1 : ℝ) / 6))⁻¹) atTop (𝓝 0) :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- `r = n^{1/6}` is positive for `n ≠ 0`. -/
private theorem edgeR_pos {n : ℕ} (hn : n ≠ 0) : 0 < (n : ℝ) ^ ((1 : ℝ) / 6) :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _

/-- `r⁶ = n` for `r = n^{1/6}`. -/
private theorem edgeR_pow_six (n : ℕ) : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = n := by
  simpa [one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by norm_num : (6 : ℕ) ≠ 0)

/-- `m → 2` as `n → ∞` and `σ → σ₀`. -/
private theorem tendsto_edgeM (σ₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgeM ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 2) := by
  have hε := tendsto_edgeEps.comp (tendsto_fst (f := atTop) (g := 𝓝 σ₀))
  have := (((tendsto_snd (f := atTop) (g := 𝓝 σ₀)).mul (hε.pow 2)).div_const 2).const_add 2
  simpa [edgeM, Function.comp_def] using this

/-- `D → 1` as `n → ∞` and `σ → σ₀`. -/
private theorem tendsto_edgeD (σ₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgeD ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 1) := by
  have hε := tendsto_edgeEps.comp (tendsto_fst (f := atTop) (g := 𝓝 σ₀))
  have := ((hε.pow 2).mul (tendsto_edgeM σ₀)).const_add 1
  simpa [edgeD, Function.comp_def] using this

/-- `Λ` in the variables `ε = r⁻¹` and `σ`: it is `m³/3 - σ m + σ² ε²/4` plus `r⁶` times the
remainder of the cubic Taylor polynomial of `log(1 + ε² m)`. When `ε² |m| < 1` that remainder is at
most `ε⁸ m⁴ / (1 - ε² |m|)`, so the error is at most `ε² m⁴ / (1 - ε² |m|)`. -/
private theorem edgeLogPref_eq {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ : ℝ) :
    edgeLogPref n r σ = r ^ 6 * (Real.log (1 + r⁻¹ ^ 2 * edgeM r⁻¹ σ) - r⁻¹ ^ 2 * edgeM r⁻¹ σ +
        (r⁻¹ ^ 2 * edgeM r⁻¹ σ) ^ 2 / 2 - (r⁻¹ ^ 2 * edgeM r⁻¹ σ) ^ 3 / 3) +
      edgeM r⁻¹ σ ^ 3 / 3 - σ * edgeM r⁻¹ σ + σ ^ 2 * r⁻¹ ^ 2 / 4 := by
  rw [edgeLogPref, edgeD, ← hrn]
  simp only [edgeX, edgeB, edgeM]
  field_simp
  ring

/-- `Λ → 8/3 - 2σ₀` as `n → ∞` and `σ → σ₀`. -/
private theorem tendsto_edgeLogPref (σ₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgeLogPref p.1 ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) p.2) (atTop ×ˢ 𝓝 σ₀)
      (𝓝 (8 / 3 - 2 * σ₀)) := by
  set ε : ℕ × ℝ → ℝ := fun p => ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹
  have hε : Tendsto ε (atTop ×ˢ 𝓝 σ₀) (𝓝 0) := tendsto_edgeEps.comp tendsto_fst
  have hσ : Tendsto (fun p : ℕ × ℝ => p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 σ₀) := tendsto_snd
  have hm : Tendsto (fun p => edgeM (ε p) p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 2) := tendsto_edgeM σ₀
  have hδ : Tendsto (fun p => ε p ^ 2 * edgeM (ε p) p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 0) := by
    simpa using (hε.pow 2).mul hm
  -- the cubic Taylor error of the logarithm, multiplied by `r⁶ = ε⁻⁶`
  have herr : Tendsto (fun p => ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 *
      (Real.log (1 + ε p ^ 2 * edgeM (ε p) p.2) - ε p ^ 2 * edgeM (ε p) p.2 +
        (ε p ^ 2 * edgeM (ε p) p.2) ^ 2 / 2 - (ε p ^ 2 * edgeM (ε p) p.2) ^ 3 / 3))
      (atTop ×ˢ 𝓝 σ₀) (𝓝 0) := by
    have hbound : Tendsto (fun p => ε p ^ 2 * edgeM (ε p) p.2 ^ 4 /
        (1 - |ε p ^ 2 * edgeM (ε p) p.2|)) (atTop ×ˢ 𝓝 σ₀) (𝓝 0) := by
      have h1 := ((hε.pow 2).mul (hm.pow 4)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ.abs)
        (by norm_num)
      rw [show (0 : ℝ) ^ 2 * 2 ^ 4 / (1 - |0|) = 0 by norm_num] at h1
      exact h1
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 σ₀),
      hδ.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))] with p hp hδp
    have hn : p.1 ≠ 0 := by omega
    have hr := edgeR_pos hn
    set δ := ε p ^ 2 * edgeM (ε p) p.2
    have hl := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add, abs_neg] at hl
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr 6)]
    have hεr : ε p = ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := rfl
    have hδ4 : |δ| ^ 4 = ε p ^ 8 * edgeM (ε p) p.2 ^ 4 := by
      rw [pow_abs, abs_of_nonneg (by positivity)]
      ring
    calc ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 * |Real.log (1 + δ) - δ + δ ^ 2 / 2 - δ ^ 3 / 3|
        ≤ ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 * (|δ| ^ 4 / (1 - |δ|)) := by
          gcongr
          exact (le_of_eq (by congr 1; ring)).trans hl
      _ = ε p ^ 2 * edgeM (ε p) p.2 ^ 4 / (1 - |δ|) := by
          rw [hδ4, hεr]
          field_simp
  have hmain := (herr.add ((hm.pow 3).div_const 3)).sub (hσ.mul hm) |>.add
    (((hσ.pow 2).mul (hε.pow 2)).div_const 4)
  rw [show (0 : ℝ) + 2 ^ 3 / 3 - σ₀ * 2 + σ₀ ^ 2 * 0 ^ 2 / 4 = 8 / 3 - 2 * σ₀ by ring] at hmain
  refine hmain.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 σ₀)] with p hp
  have hn : p.1 ≠ 0 := by omega
  rw [edgeLogPref_eq (edgeR_pos hn) (edgeR_pow_six p.1)]

/-- The prefactor tends to `exp(8/3 - 2σ₀) / (2π)`, by Stirling's formula. -/
private theorem tendsto_edgePref (σ₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgePref p.1 ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) p.2) (atTop ×ˢ 𝓝 σ₀)
      (𝓝 (Real.exp (8 / 3 - 2 * σ₀) / (2 * π))) := by
  have hs : Tendsto (fun p : ℕ × ℝ => Stirling.stirlingSeq p.1) (atTop ×ˢ 𝓝 σ₀) (𝓝 √π) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp tendsto_fst
  have hval : √(4 * π * √π * √π) = 2 * π := by
    rw [mul_assoc, Real.mul_self_sqrt Real.pi_pos.le, show 4 * π * π = (2 * π) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have h := ((Real.continuous_exp.tendsto _).comp (tendsto_edgeLogPref σ₀)).div
    (hs.const_mul (4 * π * √π)).sqrt (by rw [hval]; positivity)
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 σ₀),
    (tendsto_edgeD σ₀).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hp hDp
  have hn : p.1 ≠ 0 := by omega
  exact (edgePref_eq (edgeR_pos hn) (edgeR_pow_six p.1) p.2 hDp).symm

/-! ### The limit of the integrand -/

/-- The real part of the exponent of the rescaled integrand after truncating the logarithm at cubic
order, in the variables of the limit. -/
private theorem edge_re_eq {r : ℝ} (hr : 0 < r) (σ τ : ℝ) (hD : 0 < edgeD r⁻¹ σ) :
    r ^ 6 * (r * τ / edgeB r σ) ^ 2 / 2 - (r * τ) ^ 2 / 2 =
      -(τ ^ 2 / 2 * ((edgeD r⁻¹ σ + 1) * edgeM r⁻¹ σ / edgeD r⁻¹ σ ^ 2)) := by
  have hD0 := hD.ne'
  rw [edgeB_eq hr, edgeM_eq hr]
  generalize edgeD r⁻¹ σ = D at hD0 ⊢
  field_simp
  ring

/-- The imaginary part of the exponent of the rescaled integrand after truncating the logarithm at
cubic order, in the variables of the limit. -/
private theorem edge_im_eq {r : ℝ} (hr : 0 < r) (σ τ : ℝ) (hD : 0 < edgeD r⁻¹ σ) :
    r ^ 6 * (r * τ / edgeB r σ) - r ^ 6 * (r * τ / edgeB r σ) ^ 3 / 3 +
        (edgeB r σ - edgeX r σ) * (r * τ) =
      τ * (edgeM r⁻¹ σ ^ 2 / edgeD r⁻¹ σ - σ) - τ ^ 3 / (3 * edgeD r⁻¹ σ ^ 3) := by
  have hD0 := hD.ne'
  rw [edgeB_eq hr, edgeM_eq hr, edgeX]
  generalize edgeD r⁻¹ σ = D at hD0 ⊢
  field_simp
  ring

/-- The rescaled integrand as an exponential, with `u = i r τ / edgeB r σ`, `D = edgeD r⁻¹ σ` and
`m = edgeM r⁻¹ σ`. Its exponent is the Taylor remainder `n (log(1 + u) - (u - u²/2 + u³/3))` plus
the cubic polynomial `-(τ²/2) (D + 1) m / D² + i (τ (m²/D - σ) - τ³/(3 D³))` in `τ`, the cubic
Taylor polynomial of `n log(1 + u)` combined with the Gaussian phase. Its coefficients depend on
`n`; as `n → ∞`, `D → 1` and `m → 2`, so they tend to those of the limit exponent
`-i τ³/3 - 2τ² + i (4 - σ) τ`. -/
private theorem edgeG_eq {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ τ : ℝ)
    (hD : 0 < edgeD r⁻¹ σ) :
    edgeG n r σ τ = cexp (n * (Complex.log (1 + ((r * τ / edgeB r σ : ℝ) : ℂ) * I) -
        logTaylor 4 (((r * τ / edgeB r σ : ℝ) : ℂ) * I)) +
      ((-(τ ^ 2 / 2 * ((edgeD r⁻¹ σ + 1) * edgeM r⁻¹ σ / edgeD r⁻¹ σ ^ 2)) : ℝ) +
        ((τ * (edgeM r⁻¹ σ ^ 2 / edgeD r⁻¹ σ - σ) - τ ^ 3 / (3 * edgeD r⁻¹ σ ^ 3) : ℝ) : ℂ) *
          I)) := by
  have h1 : (1 : ℂ) + ((r * τ / edgeB r σ : ℝ) : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hlog : logTaylor 4 (((r * τ / edgeB r σ : ℝ) : ℂ) * I) =
      ((r * τ / edgeB r σ : ℝ) : ℂ) * I - (((r * τ / edgeB r σ : ℝ) : ℂ) * I) ^ 2 / 2 +
        (((r * τ / edgeB r σ : ℝ) : ℂ) * I) ^ 3 / 3 := by
    simp [logTaylor, Finset.sum_range_succ]
    ring
  have hnc : (n : ℂ) = ((r ^ 6 : ℝ) : ℂ) := by rw [hrn, Complex.ofReal_natCast]
  rw [← edge_re_eq hr σ τ hD, ← edge_im_eq hr σ τ hD, edgeG, ← Complex.exp_log h1,
    ← Complex.exp_natCast_mul, ← Complex.exp_add, Complex.exp_log h1, hlog, hnc]
  congr 1
  push_cast
  linear_combination (-((r : ℂ) ^ 6 * ((r : ℂ) * τ / edgeB r σ) ^ 2) / 2 +
    (r : ℂ) ^ 6 * ((r : ℂ) * τ / edgeB r σ) ^ 3 * I / 3) * I_sq

/-- The modulus of the rescaled integrand is at most the Gaussian
`exp(-(τ²/2) (D + 1) m / D²)`. -/
private theorem norm_edgeG_le {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ τ : ℝ)
    (hD : 0 < edgeD r⁻¹ σ) :
    ‖edgeG n r σ τ‖ ≤
      Real.exp (-(τ ^ 2 / 2 * ((edgeD r⁻¹ σ + 1) * edgeM r⁻¹ σ / edgeD r⁻¹ σ ^ 2))) := by
  set t := r * τ / edgeB r σ with ht
  have hnorm : ‖(1 : ℂ) + (t : ℂ) * I‖ ≤ Real.exp (t ^ 2 / 2) := by
    have h := norm_one_add_ofReal_mul_I_mul_exp_le_one t
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
      ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
  have hre : (-((r * τ : ℝ) : ℂ) ^ 2 / 2 + (((edgeB r σ - edgeX r σ) * (r * τ) : ℝ) : ℂ) * I).re =
      -((r * τ) ^ 2 / 2) := by
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero, ← Complex.ofReal_pow, Complex.ofReal_re, neg_div]
  rw [← edge_re_eq hr σ τ hD, edgeG, norm_mul, norm_pow, Complex.norm_exp, hre, ← ht,
    sub_eq_add_neg, Real.exp_add]
  gcongr
  calc ‖(1 : ℂ) + (t : ℂ) * I‖ ^ n ≤ Real.exp (t ^ 2 / 2) ^ n := by gcongr
    _ = Real.exp (r ^ 6 * t ^ 2 / 2) := by
      rw [← Real.exp_natCast_mul, hrn]
      congr 1
      ring

/-- The Taylor remainder `n (log(1 + u) - (u - u²/2 + u³/3))` of the rescaled integrand, with
`u = i r τ / b`, vanishes as `n → ∞` and `σ → σ₀`, since `n |u|⁴ = τ⁴ ε² / D⁴`. -/
private theorem tendsto_edgeTaylorRemainder (σ₀ τ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => (p.1 : ℂ) *
      (Complex.log (1 + ((((p.1 : ℝ) ^ ((1 : ℝ) / 6)) * τ /
        edgeB ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) p.2 : ℝ) : ℂ) * I) -
      logTaylor 4 ((((p.1 : ℝ) ^ ((1 : ℝ) / 6)) * τ /
        edgeB ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) p.2 : ℝ) * I))) (atTop ×ˢ 𝓝 σ₀) (𝓝 0) := by
  have hε := tendsto_edgeEps.comp (tendsto_fst (f := atTop) (g := 𝓝 σ₀))
  have hD := tendsto_edgeD σ₀
  have ht : Tendsto (fun p : ℕ × ℝ => |τ| * ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 2 /
      edgeD ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 0) := by
    have h1 := ((hε.pow 2).const_mul |τ|).div hD one_ne_zero
    rw [show |τ| * (0 : ℝ) ^ 2 / 1 = 0 by norm_num] at h1
    exact h1
  have hbound : Tendsto (fun p : ℕ × ℝ => τ ^ 4 * ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 2 /
      edgeD ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ p.2 ^ 4 * (1 - |τ| * ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ ^ 2 /
        edgeD ((p.1 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ p.2)⁻¹ / 4) (atTop ×ˢ 𝓝 σ₀) (𝓝 0) := by
    have h1 := ((((hε.pow 2).const_mul (τ ^ 4)).div (hD.pow 4) (by norm_num)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).inv₀ (by norm_num))).div_const 4
    rw [show τ ^ 4 * (0 : ℝ) ^ 2 / 1 ^ 4 * (1 - 0)⁻¹ / 4 = 0 by norm_num] at h1
    exact h1
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 σ₀),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hD.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hp htp hDp
  have hn : p.1 ≠ 0 := by omega
  have hr := edgeR_pos hn
  set r := (p.1 : ℝ) ^ ((1 : ℝ) / 6)
  have habs : |r * τ / edgeB r p.2| = |τ| * r⁻¹ ^ 2 / edgeD r⁻¹ p.2 := by
    rw [edgeB_eq hr, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos (pow_pos hr 3) hDp)]
    generalize edgeD r⁻¹ p.2 = D at hDp ⊢
    field_simp
  have hu : ‖((r * τ / edgeB r p.2 : ℝ) : ℂ) * I‖ = |τ| * r⁻¹ ^ 2 / edgeD r⁻¹ p.2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, habs]
  have hlt : ‖((r * τ / edgeB r p.2 : ℝ) : ℂ) * I‖ < 1 := by rw [hu]; linarith
  have hl := Complex.norm_log_sub_logTaylor_le 3 hlt
  rw [show (3 + 1 : ℕ) = 4 from rfl, show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num] at hl
  rw [norm_mul, Complex.norm_natCast]
  calc (p.1 : ℝ) * ‖Complex.log (1 + ((r * τ / edgeB r p.2 : ℝ) : ℂ) * I) -
        logTaylor 4 (((r * τ / edgeB r p.2 : ℝ) : ℂ) * I)‖
      ≤ (p.1 : ℝ) * (‖((r * τ / edgeB r p.2 : ℝ) : ℂ) * I‖ ^ 4 *
        (1 - ‖((r * τ / edgeB r p.2 : ℝ) : ℂ) * I‖)⁻¹ / 4) := by gcongr
    _ = τ ^ 4 * r⁻¹ ^ 2 / edgeD r⁻¹ p.2 ^ 4 * (1 - |τ| * r⁻¹ ^ 2 / edgeD r⁻¹ p.2)⁻¹ / 4 := by
      have hr6 : (p.1 : ℝ) = r ^ 6 := (edgeR_pow_six p.1).symm
      rw [hu, hr6]
      have h4 : |τ| ^ 4 = τ ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
      rw [div_pow, mul_pow, h4]
      generalize edgeD r⁻¹ p.2 = D at hDp ⊢
      field_simp

/-- The rescaled integrand converges pointwise to `exp(-i τ³/3 - 2τ² + i (4 - σ₀) τ)` as
`n → ∞` and `σ → σ₀`. -/
private theorem tendsto_edgeG (σ₀ τ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgeG p.1 ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) p.2 τ) (atTop ×ˢ 𝓝 σ₀)
      (𝓝 (edgeLimit σ₀ τ)) := by
  have hσ : Tendsto (fun p : ℕ × ℝ => p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 σ₀) := tendsto_snd
  have hm := tendsto_edgeM σ₀
  have hD := tendsto_edgeD σ₀
  have hreal := ((((hD.add_const 1).mul hm).div (hD.pow 2) (by norm_num)).const_mul
    (τ ^ 2 / 2)).neg
  have himag := ((((hm.pow 2).div hD one_ne_zero).sub hσ).const_mul τ).sub
    ((tendsto_const_nhds (x := τ ^ 3)).div ((hD.pow 3).const_mul 3) (by norm_num))
  have hT0 := tendsto_edgeTaylorRemainder σ₀ τ
  have hlim := (Complex.continuous_exp.tendsto _).comp (hT0.add
    (((Complex.continuous_ofReal.tendsto _).comp hreal).add
      (((Complex.continuous_ofReal.tendsto _).comp himag).mul_const I)))
  have hval : cexp (0 + ((((-(τ ^ 2 / 2 * ((1 + 1) * 2 / 1 ^ 2))) : ℝ) : ℂ) +
      ((τ * (2 ^ 2 / 1 - σ₀) - τ ^ 3 / (3 * 1 ^ 3) : ℝ) : ℂ) * I)) = edgeLimit σ₀ τ := by
    rw [edgeLimit]
    congr 1
    push_cast
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 σ₀),
    hD.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hp hDp
  have hn : p.1 ≠ 0 := by omega
  rw [edgeG_eq (edgeR_pos hn) (edgeR_pow_six p.1) p.2 τ hDp]
  rfl

/-- **Dominated convergence** for the rescaled integrals. -/
private theorem tendsto_integral_edgeG (σ₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => ∫ τ : ℝ, edgeG p.1 ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) p.2 τ)
      (atTop ×ˢ 𝓝 σ₀) (𝓝 (∫ τ : ℝ, edgeLimit σ₀ τ)) := by
  have hc := (((tendsto_edgeD σ₀).add_const 1).mul (tendsto_edgeM σ₀)).div
    ((tendsto_edgeD σ₀).pow 2) (by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence (fun τ => Real.exp (-1 * τ ^ 2))
    (Eventually.of_forall fun p => Continuous.aestronglyMeasurable (by unfold edgeG; fun_prop))
    ?_ (integrable_exp_neg_mul_sq one_pos) (ae_of_all _ fun τ => tendsto_edgeG σ₀ τ)
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 σ₀),
    (tendsto_edgeD σ₀).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hc.eventually (lt_mem_nhds (by norm_num : (2 : ℝ) < (1 + 1) * 2 / 1 ^ 2))] with p hp hDp hcp
  have hn : p.1 ≠ 0 := by omega
  rw [Pi.div_apply] at hcp
  refine ae_of_all _ fun τ => (norm_edgeG_le (edgeR_pos hn) (edgeR_pow_six p.1) p.2 τ hDp).trans ?_
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hcp.le (sq_nonneg τ)]

/-- The limit integral is the Airy function: the Airy integral along the line `Im t = 2`. -/
private theorem edge_airy (σ : ℝ) :
    ((Real.exp (8 / 3 - 2 * σ) / (2 * π) : ℝ) : ℂ) * ∫ τ : ℝ, edgeLimit σ τ = Real.airyAi σ := by
  have h := integral_cexp_I_mul_cube_div_three_add_mul_add_mul_I two_pos σ
  have hpt (t : ℝ) : cexp (I * (((t : ℂ) + ((2 : ℝ) : ℂ) * I) ^ 3 / 3 +
      σ * ((t : ℂ) + ((2 : ℝ) : ℂ) * I))) = (Real.exp (8 / 3 - 2 * σ) : ℂ) * edgeLimit σ (-t) := by
    rw [edgeLimit, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (2 * t ^ 2 + 4 * t * I + 8 / 3 * (I ^ 2 - 1) + 2 * σ) * I_sq
  simp_rw [hpt, integral_const_mul] at h
  rw [integral_neg_eq_self (edgeLimit σ) volume] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show ((Real.exp (8 / 3 - 2 * σ) / (2 * π) : ℝ) : ℂ) = (Real.exp (8 / 3 - 2 * σ) : ℂ) / (2 * π)
    by push_cast; ring, div_mul_eq_mul_div, h]
  field_simp

/-! ### The edge limit -/

/-- The **edge-rescaled Hermite function** of index `m` at the centre `√(2n)`: the function
`σ ↦ 2^{-1/4} n^{1/12} ψₘ(√(2n) + σ / (√2 n^{1/6}))`. The edge scaling limit of the Hermite kernel
`∑_{k < n} ψₖ(x) ψₖ(y)` involves the indices `m = n` and `m = n - 1`, for which it tends to `Ai`. -/
def edgeHermiteFunction (m n : ℕ) (σ : ℝ) : ℝ :=
  2 ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) *
    hermiteFunction m (√(2 * n) + σ / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6)))

/-- The defining formula of `TauCeti.edgeHermiteFunction`. -/
theorem edgeHermiteFunction_def (m n : ℕ) (σ : ℝ) : edgeHermiteFunction m n σ = 2 ^ (-(1 / 4 : ℝ)) *
    (n : ℝ) ^ ((1 : ℝ) / 12) * hermiteFunction m (√(2 * n) + σ / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6))) :=
  (rfl)

/-- The edge-rescaled Hermite functions are continuous. -/
@[fun_prop]
theorem continuous_edgeHermiteFunction (m n : ℕ) : Continuous (edgeHermiteFunction m n) :=
  continuous_const.mul ((continuous_hermiteFunction m).comp
    (continuous_const.add (continuous_id.div_const _)))

/-- The point `√(2n) + σ / (√2 n^{1/6})` is `X / √2` for the edge point `X = 2 r³ + σ / r`. -/
private theorem edgeX_div_sqrt_two {n : ℕ} (hn : n ≠ 0) (σ : ℝ) :
    edgeX ((n : ℝ) ^ ((1 : ℝ) / 6)) σ / √2 = √(2 * n) + σ / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6)) := by
  have hr := edgeR_pos hn
  have h6 := edgeR_pow_six n
  generalize (n : ℝ) ^ ((1 : ℝ) / 6) = r at hr h6 ⊢
  rw [← h6, edgeX]
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  rw [sqrt_two_mul_pow_six hr.le]
  field_simp
  linear_combination (-r ^ 4) * hs

/-- **The soft-edge limit of the Hermite functions**, jointly in the edge variable: as `n → ∞`
and `σ → σ₀`, `2^{-1/4} n^{1/12} ψₙ(√(2n) + σ / (√2 n^{1/6})) → Ai(σ₀)`. -/
theorem tendsto_edgeHermiteFunction_self (σ₀ : ℝ) : Tendsto
    (fun p : ℕ × ℝ => edgeHermiteFunction p.1 p.1 p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 (Real.airyAi σ₀)) := by
  have hC := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_edgePref σ₀)).mul
    (tendsto_integral_edgeG σ₀)
  rw [edge_airy] at hC
  have hre := (Complex.continuous_re.tendsto _).comp hC
  rw [Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 σ₀),
    (tendsto_edgeD σ₀).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hp hDp
  have hn : p.1 ≠ 0 := by omega
  have hr := edgeR_pos hn
  simp only [Function.comp_apply]
  rw [← edge_rep p.1 hr p.2 (edgeB_pos hr hDp), Complex.ofReal_re, edgeX_div_sqrt_two hn,
    edgeHermiteFunction, rpow_one_div_twelve_eq_sqrt_rpow_one_div_six]

/-- **Locally uniform soft-edge limit of the Hermite functions**:
`2^{-1/4} n^{1/12} ψₙ(√(2n) + σ / (√2 n^{1/6})) → Ai(σ)` locally uniformly in `σ`. -/
theorem tendstoLocallyUniformly_edgeHermiteFunction_self :
    TendstoLocallyUniformly (fun n => edgeHermiteFunction n n) Real.airyAi atTop := by
  rw [← tendstoLocallyUniformlyOn_univ,
    isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      Real.differentiable_airyAi.continuous.continuousOn]
  exact fun σ₀ _ => tendsto_edgeHermiteFunction_self σ₀

/-! ### The uniform exponential bound -/

/-- **Comparison of `Λ` along the edge variable**: since the line of integration moves with `X`,
`Λ(σ) ≤ Λ(0) - σ - σ / D₀ - σ² ε² / 8` with `D₀ = 1 + 2 ε²`. -/
private theorem edgeLogPref_le {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ : ℝ)
    (hD : 0 < edgeD r⁻¹ σ) :
    edgeLogPref n r σ ≤ edgeLogPref n r 0 - σ - σ / edgeD r⁻¹ 0 - σ ^ 2 * r⁻¹ ^ 2 / 8 := by
  have hD0 : 0 < edgeD r⁻¹ 0 := zero_lt_one.trans_le (one_le_edgeD_zero _)
  have hlog : Real.log (edgeD r⁻¹ σ) - Real.log (edgeD r⁻¹ 0) ≤
      edgeD r⁻¹ σ / edgeD r⁻¹ 0 - 1 := by
    rw [← Real.log_div hD.ne' hD0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hD hD0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : (n : ℝ) * (edgeD r⁻¹ σ / edgeD r⁻¹ 0 - 1) +
      (edgeX r σ ^ 2 / 4 + edgeB r σ ^ 2 / 2 - edgeX r σ * edgeB r σ) -
      (edgeX r 0 ^ 2 / 4 + edgeB r 0 ^ 2 / 2 - edgeX r 0 * edgeB r 0) =
      -σ - σ / edgeD r⁻¹ 0 - σ ^ 2 * r⁻¹ ^ 2 / 8 := by
    have hD0' := hD0.ne'
    rw [← hrn]
    simp only [edgeX, edgeB, edgeD, edgeM] at hD0' ⊢
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left hlog hn
  simp only [edgeLogPref]
  nlinarith

/-- On `σ ≥ s`, for `ε² ≤ 1/2` and `ε² |s| ≤ 1`, the rescaled integrand is dominated by
`exp(-τ²/2)`. -/
private theorem norm_edgeG_le_of_le {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) {s σ : ℝ}
    (hσ : s ≤ σ) (hε : r⁻¹ ^ 2 ≤ 1 / 2) (hs : r⁻¹ ^ 2 * |s| ≤ 1) (τ : ℝ) :
    ‖edgeG n r σ τ‖ ≤ Real.exp (-(1 / 2) * τ ^ 2) := by
  obtain ⟨hm, hD⟩ := one_le_edgeM_and_edgeD_pos hσ hs
  refine (norm_edgeG_le hr hrn σ τ hD).trans ?_
  have hc : 1 ≤ (edgeD r⁻¹ σ + 1) * edgeM r⁻¹ σ / edgeD r⁻¹ σ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    simp only [edgeD]
    nlinarith [sq_nonneg r⁻¹, mul_nonneg (sq_nonneg r⁻¹) (sq_nonneg (edgeM r⁻¹ σ)),
      mul_le_mul_of_nonneg_left hm (sq_nonneg r⁻¹)]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg τ)]

/-- The bound at a single `n`: on `σ ≥ s`, for `ε² ≤ 1/2` and `ε² |s| ≤ 1`, the rescaled Hermite
function is at most `pref(n, 0) e^{|s|} √(2π) e^{-σ}`. -/
private theorem abs_edge_le {n : ℕ} {r : ℝ} (hr : 0 < r) (h6 : r ^ 6 = n) {s σ : ℝ}
    (hσ : s ≤ σ) (hε : r⁻¹ ^ 2 ≤ 1 / 2) (hs : r⁻¹ ^ 2 * |s| ≤ 1) :
    |2 ^ (-(1 / 4 : ℝ)) * √r * hermiteFunction n (edgeX r σ / √2)| ≤
      edgePref n r 0 * Real.exp |s| * √(2 * π) * Real.exp (-σ) := by
  have hD := (one_le_edgeM_and_edgeD_pos hσ hs).2
  have hb := edgeB_pos hr hD
  have hD1 := one_le_edgeD_zero r⁻¹
  have hD0 : 0 < edgeD r⁻¹ 0 := zero_lt_one.trans_le hD1
  have hint : ‖∫ τ : ℝ, edgeG n r σ τ‖ ≤ √(2 * π) := by
    refine (norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
      (ae_of_all _ fun τ => norm_edgeG_le_of_le hr h6 hσ hε hs τ)).trans_eq ?_
    rw [integral_gaussian]
    congr 1
    ring
  -- `Λ(σ) ≤ Λ(0) + |s| - σ`
  have hΛ : edgeLogPref n r σ ≤ edgeLogPref n r 0 + |s| - σ := by
    have h1 := edgeLogPref_le hr h6 σ hD
    have h2 : -σ / edgeD r⁻¹ 0 ≤ |s| := by
      rcases le_or_gt 0 σ with h | h
      · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le).trans (abs_nonneg s)
      · calc -σ / edgeD r⁻¹ 0 ≤ -σ := div_le_self (by linarith) hD1
          _ ≤ |s| := by linarith [neg_abs_le s]
    have h3 : 0 ≤ σ ^ 2 * r⁻¹ ^ 2 / 8 := by positivity
    rw [neg_div] at h2
    linarith
  have hpref_le : edgePref n r σ ≤ edgePref n r 0 * Real.exp |s| * Real.exp (-σ) := by
    rw [edgePref_eq hr h6 σ hD, edgePref_eq hr h6 0 hD0, div_mul_eq_mul_div,
      div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    gcongr
    linarith
  have hpos : 0 ≤ edgePref n r σ := by
    rw [edgePref]
    positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, edge_rep n hr σ hb, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hpos]
  calc edgePref n r σ * ‖∫ τ : ℝ, edgeG n r σ τ‖
      ≤ (edgePref n r 0 * Real.exp |s| * Real.exp (-σ)) * √(2 * π) :=
        mul_le_mul hpref_le hint (norm_nonneg _) (by rw [edgePref_eq hr h6 0 hD0]; positivity)
    _ = _ := by ring

/-- **Uniform exponential bound at the soft edge**: for every `s` there are `C` and `N` with
`|2^{-1/4} n^{1/12} ψₙ(√(2n) + σ / (√2 n^{1/6}))| ≤ C exp(-σ)` for all `n ≥ N` and `σ ≥ s`. -/
theorem exists_abs_edgeHermiteFunction_self_le (s : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ σ ≥ s, |edgeHermiteFunction n n σ| ≤ C * Real.exp (-σ) := by
  have hpref := (tendsto_edgePref 0).comp
    ((tendsto_id (x := (atTop : Filter ℕ))).prodMk (tendsto_const_nhds (x := (0 : ℝ))))
  have hε2 := tendsto_edgeEps.pow 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((eventually_ge_atTop 1).and
    (hpref.eventually (gt_mem_nhds (lt_add_one _)))).and
    ((hε2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1 / 2))).and
    ((hε2.mul_const |s|).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) ^ 2 * |s| < 1)))))
  refine ⟨(Real.exp (8 / 3 - 2 * 0) / (2 * π) + 1) * Real.exp |s| * √(2 * π), N,
    fun n hn σ hσ => ?_⟩
  obtain ⟨⟨hn1, hP⟩, hε, hεs⟩ := hN n hn
  simp only [Function.comp_apply, id] at hP
  have hn0 : n ≠ 0 := by omega
  rw [edgeHermiteFunction, ← edgeX_div_sqrt_two hn0,
    rpow_one_div_twelve_eq_sqrt_rpow_one_div_six]
  refine (abs_edge_le (edgeR_pos hn0) (edgeR_pow_six n) hσ hε.le hεs.le).trans ?_
  gcongr

/-! ### The rescaled Hermite functions of indices `n` and `n - 1` -/

/-- The integral of an edge-rescaled Hermite function. -/
theorem integral_edgeHermiteFunction (m n : ℕ) :
    ∫ σ, edgeHermiteFunction m n σ = (2 * n : ℝ) ^ (1 / 4 : ℝ) * ∫ x, hermiteFunction m x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [edgeHermiteFunction]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ^ (1 / 2 : ℝ) = 2 ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add two_pos]
    norm_num
  have h3 : (n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hn']
    norm_num
  simp only [edgeHermiteFunction]
  rw [integral_const_mul, Measure.integral_comp_div (fun x ↦ hermiteFunction m (√(2 * n) + x)),
    integral_add_left_eq_self, abs_of_pos (by positivity), smul_eq_mul,
    Real.mul_rpow zero_le_two hn'.le, ← h2, ← h3, Real.sqrt_eq_rpow]
  ring

/-- Half the integral of the edge-rescaled Hermite function of index `n` at the centre `√(2n)` tends
to `1`, half the integral of `2 Ai`, along the even `n = 2k`. -/
theorem tendsto_integral_edgeHermiteFunction_two_mul_div_two :
    Tendsto (fun k : ℕ ↦ (∫ σ, edgeHermiteFunction (2 * k) (2 * k) σ) / 2) atTop (𝓝 1) := by
  have h := tendsto_rpow_mul_integral_hermiteFunction.div_const 2
  rw [div_self two_ne_zero] at h
  refine h.congr fun k ↦ ?_
  rw [integral_edgeHermiteFunction]
  congr 3
  push_cast
  ring

/-- **The edge-rescaled Hermite functions are multiples of translates of dilated Hermite
functions**: at size `n` the dilation is `n^{-2/3} √(n / 2)`, the translation is `2 n^{2/3}` and the
factor is `n^{1/6}`. -/
theorem edgeHermiteFunction_eq_mul_dilatedHermiteFunction (k n : ℕ) (σ : ℝ) :
    edgeHermiteFunction k n σ = (n : ℝ) ^ ((1 : ℝ) / 6) * dilatedHermiteFunction
      (((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ * √(n / 2)) k (σ + (n : ℝ) ^ (2 / 3 : ℝ) * 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [edgeHermiteFunction]
  have h23 : (n : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 4 := by
    rw [← Real.rpow_mul_natCast n.cast_nonneg]
    norm_num
  rw [edgeHermiteFunction, rpow_one_div_twelve_eq_sqrt_rpow_one_div_six, h23]
  have hr := edgeR_pos hn
  have h6 := edgeR_pow_six n
  generalize (n : ℝ) ^ ((1 : ℝ) / 6) = r at hr h6 ⊢
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hscale : (r ^ 4)⁻¹ * √((n : ℝ) / 2) = (√2 * r)⁻¹ := by
    rw [← h6, sqrt_pow_six_div_two hr.le]
    field_simp
  have harg : √(2 * n) + σ / (√2 * r) = (√2 * r)⁻¹ * (σ + r ^ 4 * 2) := by
    rw [← h6, sqrt_two_mul_pow_six hr.le]
    field_simp
    linear_combination r ^ 4 * hs
  have hcoef : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √r = r * √(√2 * r)⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by positivity),
      rpow_neg_one_div_four_sq]
    field_simp
  rw [hscale, harg, hcoef, dilatedHermiteFunction_def, mul_assoc]

/-- The square of the factor `n^{1/6}` in
`TauCeti.edgeHermiteFunction_eq_mul_dilatedHermiteFunction` is `2 c √(n / 2)` for the dilation
`c = n^{-2/3} √(n / 2)`. Here `c √(n / 2)` is the coefficient of the ladder relation between the
functions of index `n - 1` and `n`, by which the sums over `k < n` of products of the dilated
functions are integrals of the last two. -/
theorem rpow_one_div_six_sq_eq (n : ℕ) : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 =
    2 * (((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ * √(n / 2) * √(n / 2)) := by
  rw [mul_assoc, Real.mul_self_sqrt (by positivity), ← Real.rpow_mul_natCast n.cast_nonneg,
    ← Real.rpow_neg n.cast_nonneg, mul_left_comm, mul_div_cancel₀ _ two_ne_zero,
    ← Real.rpow_add_one' n.cast_nonneg (by norm_num)]
  norm_num

/-- The edge-rescaled Hermite functions decay superexponentially. -/
theorem superexponentialDecay_edgeHermiteFunction (k n : ℕ) :
    SuperexponentialDecay (edgeHermiteFunction k n) := by
  rw [funext (edgeHermiteFunction_eq_mul_dilatedHermiteFunction k n)]
  exact ((superexponentialDecay_dilatedHermiteFunction _ k).comp_add_const
    _).const_smul ((n : ℝ) ^ ((1 : ℝ) / 6))

/-- The edge variable at size `M` of the point with the edge variable `σ` at size `N`: for `M > 0`,
the solution `σ'` of `2 √M + σ' / M^{1/6} = 2 √N + σ / N^{1/6}`. -/
def edgeShift (M N σ : ℝ) : ℝ :=
  M ^ (1 / 6 : ℝ) * (2 * √N - 2 * √M) + M ^ (1 / 6 : ℝ) * (N ^ (1 / 6 : ℝ))⁻¹ * σ

/-- The defining formula of `TauCeti.edgeShift`. -/
theorem edgeShift_def (M N σ : ℝ) : edgeShift M N σ =
    M ^ (1 / 6 : ℝ) * (2 * √N - 2 * √M) + M ^ (1 / 6 : ℝ) * (N ^ (1 / 6 : ℝ))⁻¹ * σ := (rfl)

/-- The characteristic property of `TauCeti.edgeShift`, for a positive target size `M`. -/
theorem two_mul_sqrt_add_inv_mul_edgeShift {M : ℝ} (hM : 0 < M) (N σ : ℝ) :
    2 * √M + (M ^ (1 / 6 : ℝ))⁻¹ * edgeShift M N σ = 2 * √N + (N ^ (1 / 6 : ℝ))⁻¹ * σ := by
  have h : M ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  rw [edgeShift, mul_add, inv_mul_cancel_left₀ h, mul_assoc, inv_mul_cancel_left₀ h]
  ring

/-- **Characterization of `TauCeti.edgeShift`** for a positive target size `M`: it is the unique
solution `σ'` of `2 √M + σ' / M^{1/6} = 2 √N + σ / N^{1/6}`. -/
theorem edgeShift_eq_iff {M : ℝ} (hM : 0 < M) {N σ σ' : ℝ} : edgeShift M N σ = σ' ↔
    2 * √M + (M ^ (1 / 6 : ℝ))⁻¹ * σ' = 2 * √N + (N ^ (1 / 6 : ℝ))⁻¹ * σ := by
  rw [← two_mul_sqrt_add_inv_mul_edgeShift hM N σ, add_right_inj,
    mul_right_inj' (inv_ne_zero (Real.rpow_pos_of_pos hM _).ne'), eq_comm]

/-- The edge variable does not change if the size does not. -/
@[simp]
theorem edgeShift_self {M : ℝ} (hM : 0 < M) (σ : ℝ) : edgeShift M M σ = σ :=
  (edgeShift_eq_iff hM).2 rfl

/-- The change of the edge variable from size `L` to size `N` and then to size `M` is the one from
`L` to `M`. -/
@[simp]
theorem edgeShift_edgeShift {M N : ℝ} (hM : 0 < M) (hN : 0 < N) (L σ : ℝ) :
    edgeShift M N (edgeShift N L σ) = edgeShift M L σ :=
  (edgeShift_eq_iff hM).2 <| by
    rw [two_mul_sqrt_add_inv_mul_edgeShift hM, two_mul_sqrt_add_inv_mul_edgeShift hN]

private theorem tendsto_rpow_mul_sqrt_sub :
    Tendsto (fun x : ℝ ↦ x ^ (1 / 6 : ℝ) * (√(x + 1) - √x)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_eq_rpow] using Real.tendsto_rpow_mul_add_one_rpow_sub_rpow (by norm_num)

/-- The edge variables at the sizes `x` and `x + 1` agree in the limit `x → ∞`. -/
theorem tendsto_edgeShift_add_one (σ₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ edgeShift p.1 (p.1 + 1) p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 σ₀) := by
  have h := ((tendsto_rpow_mul_sqrt_sub.const_mul 2).comp (tendsto_fst (g := 𝓝 σ₀))).add
    ((((Real.tendsto_add_one_rpow_div_rpow (1 / 6)).inv₀ one_ne_zero).comp tendsto_fst).mul
      tendsto_snd)
  rw [mul_zero, zero_add, inv_one, one_mul] at h
  refine h.congr fun p ↦ ?_
  simp only [edgeShift, Function.comp_apply, inv_div]
  ring

/-- The rescaled Hermite function of index `m` at the centre `√(2(m+1))` is a rescaled Hermite
function of index `m` at its own centre, at the shifted edge variable. -/
private theorem edgeHermiteFunction_succ_eq {m : ℕ} (hm : m ≠ 0) (σ : ℝ) :
    edgeHermiteFunction m (m + 1) σ =
      ((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12) * edgeHermiteFunction m m (edgeShift m (m + 1) σ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have harg (N τ : ℝ) : √(2 * N) + τ / (√2 * N ^ ((1 : ℝ) / 6)) =
      (√2)⁻¹ * (2 * √N + (N ^ (1 / 6 : ℝ))⁻¹ * τ) := by
    rw [Real.sqrt_mul zero_le_two, mul_add, ← mul_assoc, inv_mul_eq_div √2 2, Real.div_sqrt,
      div_eq_mul_inv, mul_inv]
    ring
  have h12 : ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) =
      ((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
    rw [Real.div_rpow (by positivity) hm0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm0 _).ne',
      Nat.cast_add_one]
  simp only [edgeHermiteFunction]
  rw [harg, harg, two_mul_sqrt_add_inv_mul_edgeShift hm0, h12, Nat.cast_succ]
  ring

/-- The edge-rescaled Hermite functions of index `n - 1` at the centre `√(2n)` tend to `Ai`,
jointly in `n` and the edge variable. -/
theorem tendsto_edgeHermiteFunction_pred (t₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgeHermiteFunction (p.1 - 1) p.1 p.2) (atTop ×ˢ 𝓝 t₀)
      (𝓝 (Real.airyAi t₀)) := by
  have hratio : Tendsto (fun m : ℕ => (((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12))) atTop (𝓝 1) :=
    ((Real.tendsto_add_one_rpow_div_rpow (1 / 12)).comp
      tendsto_natCast_atTop_atTop).congr fun m ↦ by
        rw [Real.div_rpow (by positivity) m.cast_nonneg, Function.comp_apply]
  have hlim := (hratio.comp tendsto_fst).mul ((tendsto_edgeHermiteFunction_self t₀).comp
    (tendsto_fst.prodMk ((tendsto_edgeShift_add_one t₀).comp
      (tendsto_natCast_atTop_atTop.prodMap tendsto_id))))
  rw [one_mul] at hlim
  have hsucc : Tendsto (fun p : ℕ × ℝ => edgeHermiteFunction p.1 (p.1 + 1) p.2) (atTop ×ˢ 𝓝 t₀)
      (𝓝 (Real.airyAi t₀)) := by
    refine hlim.congr' ?_
    filter_upwards [(eventually_ne_atTop 0).prod_inl (𝓝 t₀)] with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, edgeHermiteFunction_succ_eq hp]
  refine (hsucc.comp ((tendsto_sub_atTop_nat 1).prodMap tendsto_id)).congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 t₀)] with p hp
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, Nat.sub_add_cancel hp]

/-- An exponential comparison used for both bounds of `exists_abs_edgeHermiteFunction_le`. -/
private theorem mul_exp_neg_le {C₀ s t u : ℝ} (hu : -u ≤ |s| - t / 2) :
    C₀ * Real.exp (-u) ≤ |C₀| * Real.exp |s| * Real.exp (-(t / 2)) := by
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    (abs_nonneg _)

/-- The bound for the index `m` at the centre `√(2(m+1))`, from the bound at its own centre:
the shifted edge variable is at least `t q` with `q ∈ [1/2, 1]`, and the ratio is at most `2`. -/
private theorem abs_edgeHermiteFunction_succ_le {m : ℕ} (hm : m ≠ 0) {C₀ s t : ℝ} (ht : s ≤ t)
    (h₀ : ∀ σ ≥ min s 0, |edgeHermiteFunction m m σ| ≤ C₀ * Real.exp (-σ)) :
    |edgeHermiteFunction m (m + 1) t| ≤ 2 * |C₀| * Real.exp |s| * Real.exp (-(t / 2)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hs : -|s| ≤ t := (neg_abs_le s).trans ht
  rw [edgeHermiteFunction_succ_eq hm]
  set q := ((m : ℝ) / (m + 1)) ^ ((1 : ℝ) / 6) with hq
  have hx1 : (m : ℝ) / (m + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hx2 : (1 : ℝ) / 2 ≤ (m : ℝ) / (m + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hq1 : q ≤ 1 := Real.rpow_le_one (by positivity) hx1 (by norm_num)
  have hq2 : 1 / 2 ≤ q := hx2.trans (Real.self_le_rpow_of_le_one (by positivity) hx1 (by norm_num))
  have hw : 0 ≤ (m : ℝ) ^ (1 / 6 : ℝ) * (2 * √(m + 1 : ℝ) - 2 * √m) :=
    mul_nonneg (by positivity) (by linarith [Real.sqrt_le_sqrt (by linarith : (m : ℝ) ≤ m + 1)])
  have hshift : t * q ≤ edgeShift m (m + 1) t := by
    rw [edgeShift, ← div_eq_mul_inv, ← Real.div_rpow hm0.le (by positivity), ← hq]
    linarith
  have hratio : ((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12) ≤ 2 :=
    (Real.rpow_le_self_of_one_le ((le_div_iff₀ hm0).2 (by linarith)) (by norm_num)).trans
      ((div_le_iff₀ hm0).2 (by linarith))
  obtain ⟨hge, hu⟩ : min s 0 ≤ edgeShift m (m + 1) t ∧ -edgeShift m (m + 1) t ≤ |s| - t / 2 := by
    rcases le_or_gt 0 t with h | h
    · have := mul_le_mul_of_nonneg_left hq2 h
      exact ⟨(min_le_right _ _).trans (by linarith), by linarith [abs_nonneg s]⟩
    · have := mul_le_mul_of_nonpos_left hq1 h.le
      exact ⟨(min_le_left _ _).trans (by linarith), by linarith⟩
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc ((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12) * |edgeHermiteFunction m m (edgeShift m (m + 1) t)|
      ≤ 2 * (|C₀| * Real.exp |s| * Real.exp (-(t / 2))) :=
        mul_le_mul hratio ((h₀ _ hge).trans (mul_exp_neg_le hu)) (abs_nonneg _) zero_le_two
    _ = _ := by ring

/-- **Uniform bounds for the rescaled Hermite functions of indices `n` and `n - 1`** at the
centre `√(2n)`: on `[s, ∞)` both have absolute value at most `C e^{-t/2}` for large `n`. -/
theorem exists_abs_edgeHermiteFunction_le (s : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≥ s, |edgeHermiteFunction n n t| ≤ C * Real.exp (-(t / 2)) ∧
      |edgeHermiteFunction (n - 1) n t| ≤ C * Real.exp (-(t / 2)) := by
  obtain ⟨C₀, N₀, h₀⟩ := exists_abs_edgeHermiteFunction_self_le (min s 0)
  refine ⟨2 * |C₀| * Real.exp |s|, N₀ + 2, fun n hn t ht => ⟨?_, ?_⟩⟩
  · refine (h₀ n (by omega) t ((min_le_left _ _).trans ht)).trans ((mul_exp_neg_le (C₀ := C₀)
      (s := s) (t := t) (u := t) (by linarith [abs_nonneg s, (neg_abs_le s).trans ht])).trans ?_)
    have : 0 ≤ |C₀| * Real.exp |s| * Real.exp (-(t / 2)) := by positivity
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact abs_edgeHermiteFunction_succ_le (by omega) ht fun σ hσ => h₀ m (by omega) σ hσ

/-! ### Derivatives at the edge -/

/-- The edge-rescaled Hermite functions are differentiable. -/
theorem differentiable_edgeHermiteFunction (k n : ℕ) : Differentiable ℝ (edgeHermiteFunction k n) :=
  fun σ ↦ ((hasDerivAt_hermiteFunction_add_div k _ _ σ).const_mul _).differentiableAt

/-- **The Hermite equation at the edge**: the edge-rescaled Hermite function `φ` of index `k` at the
centre `√(2n)` satisfies `φ''(σ) = (σ + σ² / (4 n^{2/3}) + (n - k - 1/2) / n^{1/3}) φ(σ)`. For `k`
close to `n` this tends to the Airy equation. -/
theorem hasDerivAt_deriv_edgeHermiteFunction (k n : ℕ) (σ : ℝ) :
    HasDerivAt (deriv (edgeHermiteFunction k n)) ((σ + σ ^ 2 / (4 * (n : ℝ) ^ (2 / 3 : ℝ)) +
      (n - k - 1 / 2) / (n : ℝ) ^ (1 / 3 : ℝ)) * edgeHermiteFunction k n σ) σ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : edgeHermiteFunction k 0 = fun _ ↦ 0 := funext fun σ ↦ by simp [edgeHermiteFunction]
    simpa [h0] using hasDerivAt_const σ (0 : ℝ)
  have hd : deriv (edgeHermiteFunction k n) = fun σ ↦ 2 ^ (-(1 / 4 : ℝ)) *
      (n : ℝ) ^ ((1 : ℝ) / 12) * (deriv (hermiteFunction k)
        (√(2 * n) + σ / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6))) / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6))) :=
    funext fun σ ↦ ((hasDerivAt_hermiteFunction_add_div k _ _ σ).const_mul _).deriv
  rw [hd]
  refine ((hasDerivAt_deriv_hermiteFunction_add_div k _ _ σ).const_mul _).congr_deriv ?_
  have h13 : (n : ℝ) ^ (1 / 3 : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by
    rw [← Real.rpow_mul_natCast n.cast_nonneg]
    norm_num
  have h23 : (n : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 4 := by
    rw [← Real.rpow_mul_natCast n.cast_nonneg]
    norm_num
  rw [edgeHermiteFunction, h13, h23]
  have hr := edgeR_pos hn
  have h6 := edgeR_pow_six n
  generalize (n : ℝ) ^ ((1 : ℝ) / 6) = r at hr h6 ⊢
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hq : -(1 + ((2 * k + 1 - (√(2 * n) + σ / (√2 * r)) ^ 2) / (√2 * r) ^ 2 - 1)) =
      σ + σ ^ 2 / (4 * r ^ 4) + (n - k - 1 / 2) / r ^ 2 := by
    rw [← h6, sqrt_two_mul_pow_six hr.le, mul_pow, hs, add_sq, div_pow, mul_pow, mul_pow, hs]
    field_simp
    ring
  rw [hq]
  ring

/-- The derivatives of the edge-rescaled Hermite functions decay superexponentially. -/
theorem superexponentialDecay_deriv_edgeHermiteFunction (k n : ℕ) :
    SuperexponentialDecay (deriv (edgeHermiteFunction k n)) := by
  have h : deriv (edgeHermiteFunction k n) = fun σ ↦ (n : ℝ) ^ ((1 : ℝ) / 6) * deriv
      (dilatedHermiteFunction (((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ * √(n / 2)) k)
        (σ + (n : ℝ) ^ (2 / 3 : ℝ) * 2) := by
    rw [funext (edgeHermiteFunction_eq_mul_dilatedHermiteFunction k n)]
    exact funext fun σ ↦ by rw [deriv_const_mul_field, deriv_comp_add_const]
  rw [h]
  exact ((superexponentialDecay_deriv_dilatedHermiteFunction _ k).comp_add_const _).const_smul
    ((n : ℝ) ^ ((1 : ℝ) / 6))

/-- The edge-rescaled Hermite functions of index `n` at the centre `√(2n)` tend to `Ai` with a
common exponential tail. -/
theorem tendstoExpTail_edgeHermiteFunction_self :
    TendstoExpTail (1 / 2) (fun n ↦ edgeHermiteFunction n n) Real.airyAi atTop where
  superexponentialDecay n := superexponentialDecay_edgeHermiteFunction n n
  tendsto := tendsto_edgeHermiteFunction_self
  exists_norm_le s := by
    obtain ⟨C, N, h⟩ := exists_abs_edgeHermiteFunction_le s
    exact ⟨C, (eventually_ge_atTop N).mono fun n hn t ht ↦ by
      simpa only [one_div_mul_eq_div, Real.norm_eq_abs] using (h n hn t ht).1⟩

/-- The edge-rescaled Hermite functions of index `n - 1` at the centre `√(2n)` tend to `Ai` with a
common exponential tail. -/
theorem tendstoExpTail_edgeHermiteFunction_pred :
    TendstoExpTail (1 / 2) (fun n ↦ edgeHermiteFunction (n - 1) n) Real.airyAi atTop where
  superexponentialDecay n := superexponentialDecay_edgeHermiteFunction (n - 1) n
  tendsto := tendsto_edgeHermiteFunction_pred
  exists_norm_le s := by
    obtain ⟨C, N, h⟩ := exists_abs_edgeHermiteFunction_le s
    exact ⟨C, (eventually_ge_atTop N).mono fun n hn t ht ↦ by
      simpa only [one_div_mul_eq_div, Real.norm_eq_abs] using (h n hn t ht).2⟩

/-- The coefficients of the Hermite equation at the edge lose at most half of an exponential tail on
the half-line `[s, ∞)`. -/
private theorem abs_add_sq_add_one_mul_exp_le {s t : ℝ} (ht : s ≤ t) :
    (|t| + t ^ 2 + 1) * Real.exp (-(1 / 2 * t)) ≤
      32 * Real.exp (|s| / 2) * Real.exp (-(1 / 4 * t)) := by
  have hq := Real.quadratic_le_exp_of_nonneg (div_nonneg (abs_nonneg t) zero_le_four)
  have h₁ : |t| + t ^ 2 + 1 ≤ 32 * Real.exp (|t| / 4) := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have h₂ : |t| - t ≤ 2 * |s| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, sub_self]
      positivity
    · rw [abs_of_nonpos h, abs_of_nonpos (ht.trans h)]
      linarith
  calc (|t| + t ^ 2 + 1) * Real.exp (-(1 / 2 * t))
      ≤ 32 * Real.exp (|t| / 4) * Real.exp (-(1 / 2 * t)) := by gcongr
    _ = 32 * (Real.exp ((|t| - t) / 4) * Real.exp (-(1 / 4 * t))) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ 32 * (Real.exp (|s| / 2) * Real.exp (-(1 / 4 * t))) := by
        gcongr 32 * (Real.exp ?_ * _)
        linarith
    _ = _ := by rw [mul_assoc]

/-- The coefficient `σ + σ² / (4 n^{2/3}) + (n - k - 1/2) / n^{1/3}` of the Hermite equation at the
edge, for the index `k` and the centre `√(2n)`. -/
private def edgeCoeff (k n : ℕ) (σ : ℝ) : ℝ :=
  σ + σ ^ 2 / (4 * (n : ℝ) ^ (2 / 3 : ℝ)) + (n - k - 1 / 2) / (n : ℝ) ^ (1 / 3 : ℝ)

/-- If `k n - n = O(1)`, then the coefficient of the Hermite equation at the edge tends to that of
the Airy equation. -/
private theorem tendsto_edgeCoeff {k : ℕ → ℕ} (hk : ∀ᶠ n : ℕ in atTop, |(n : ℝ) - k n - 1 / 2| ≤ 1)
    (t : ℝ) : Tendsto (fun p : ℕ × ℝ ↦ edgeCoeff (k p.1) p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 t) := by
  have hn : Tendsto (fun p : ℕ × ℝ ↦ (p.1 : ℝ)) (atTop ×ˢ 𝓝 t) atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_fst
  have h23 : Tendsto (fun p : ℕ × ℝ ↦ p.2 ^ 2 / (4 * (p.1 : ℝ) ^ (2 / 3 : ℝ)))
      (atTop ×ˢ 𝓝 t) (𝓝 0) :=
    (tendsto_snd.pow 2).div_atTop
      (((tendsto_rpow_atTop (by norm_num)).comp hn).const_mul_atTop four_pos)
  have h13 : Tendsto (fun p : ℕ × ℝ ↦ ((p.1 : ℝ) - k p.1 - 1 / 2) / (p.1 : ℝ) ^ (1 / 3 : ℝ))
      (atTop ×ˢ 𝓝 t) (𝓝 0) := by
    refine squeeze_zero_norm' (tendsto_fst.eventually hk |>.mono fun p hp ↦ ?_)
      (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn))
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hp (by positivity)
  simpa only [edgeCoeff, add_zero] using (tendsto_snd.add h23).add h13

/-- A bound for the coefficient of the Hermite equation at the edge, uniform in the index. -/
private theorem abs_edgeCoeff_le {k n : ℕ} (hn : 1 ≤ n) (hk : |(n : ℝ) - k - 1 / 2| ≤ 1) (t : ℝ) :
    |edgeCoeff k n t| ≤ |t| + t ^ 2 + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : |t ^ 2 / (4 * (n : ℝ) ^ (2 / 3 : ℝ))| ≤ t ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg t)
      (by linarith [Real.one_le_rpow hn' (by norm_num : (0 : ℝ) ≤ 2 / 3)])
  have hb : |((n : ℝ) - k - 1 / 2) / (n : ℝ) ^ (1 / 3 : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (one_pos.trans_le hn') _)]
    exact div_le_one_of_le₀ (hk.trans (Real.one_le_rpow hn' (by norm_num))) (by positivity)
  exact (abs_add_three _ _ _).trans (by gcongr)

/-- If the edge-rescaled Hermite functions of the indices `k n`, `k n - n = O(1)`, tend to `Ai` with
a common exponential tail, then their second derivatives, expressed by the Hermite equation, tend to
`σ ↦ σ Ai(σ)` in the same way. -/
private theorem TendstoExpTail.edgeCoeff_mul {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, |(n : ℝ) - k n - 1 / 2| ≤ 1)
    (h : TendstoExpTail (1 / 2) (fun n ↦ edgeHermiteFunction (k n) n) Real.airyAi atTop) :
    TendstoExpTail (1 / 4) (fun n σ ↦ edgeCoeff (k n) n σ * edgeHermiteFunction (k n) n σ)
      (fun σ ↦ σ * Real.airyAi σ) atTop where
  superexponentialDecay n := by
    have he := h.superexponentialDecay n
    refine ((he.id_smul.add (he.id_smul.id_smul.const_smul
      (4 * (n : ℝ) ^ (2 / 3 : ℝ))⁻¹)).add (he.const_smul
        ((n - k n - 1 / 2) / (n : ℝ) ^ (1 / 3 : ℝ)))).of_isBigO ?_ ?_
    · exact (by unfold edgeCoeff; fun_prop : Continuous (edgeCoeff (k n) n)).mul he.continuous
    · refine (Asymptotics.isBigO_refl _ _).congr_left fun σ ↦ ?_
      simp only [smul_eq_mul, edgeCoeff]
      ring
  tendsto t := (tendsto_edgeCoeff hk t).mul (h.tendsto t)
  exists_norm_le s := by
    obtain ⟨C, hC⟩ := h.exists_norm_le s
    refine ⟨32 * Real.exp (|s| / 2) * |C|, ?_⟩
    filter_upwards [hC, hk, eventually_ge_atTop 1] with n hn hkn hn1 t ht
    calc ‖edgeCoeff (k n) n t * edgeHermiteFunction (k n) n t‖
        ≤ (|t| + t ^ 2 + 1) * (|C| * Real.exp (-(1 / 2 * t))) := by
          rw [norm_mul]
          gcongr
          · exact (Real.norm_eq_abs _).trans_le (abs_edgeCoeff_le hn1 hkn t)
          · exact (hn t ht).trans (by gcongr; exact le_abs_self C)
      _ = |C| * ((|t| + t ^ 2 + 1) * Real.exp (-(1 / 2 * t))) := by ring
      _ ≤ |C| * (32 * Real.exp (|s| / 2) * Real.exp (-(1 / 4 * t))) :=
          mul_le_mul_of_nonneg_left (abs_add_sq_add_one_mul_exp_le ht) (abs_nonneg C)
      _ = _ := by ring

/-- If the edge-rescaled Hermite functions of the indices `k n`, `k n - n = O(1)`, tend to `Ai` with
a common exponential tail, then their derivatives tend to `Ai'` in the same way: they are the tail
integrals of the second derivatives. -/
private theorem TendstoExpTail.deriv_edgeHermiteFunction {k : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in atTop, |(n : ℝ) - k n - 1 / 2| ≤ 1)
    (h : TendstoExpTail (1 / 2) (fun n ↦ edgeHermiteFunction (k n) n) Real.airyAi atTop) :
    TendstoExpTail (1 / 4) (fun n ↦ deriv (edgeHermiteFunction (k n) n)) (deriv Real.airyAi)
      atTop := by
  have hS := h.edgeCoeff_mul hk
  have hA (t : ℝ) : deriv Real.airyAi t = -∫ x in Ioi t, x * Real.airyAi x := by
    rw [superexponentialDecay_deriv_airyAi.integral_Ioi_eq_neg
      (by simpa using superexponentialDecay_airyAi.id_smul) Real.hasDerivAt_deriv_airyAi, neg_neg]
  have hE (n : ℕ) (t : ℝ) : deriv (edgeHermiteFunction (k n) n) t =
      -∫ x in Ioi t, edgeCoeff (k n) n x * edgeHermiteFunction (k n) n x := by
    rw [(superexponentialDecay_deriv_edgeHermiteFunction (k n) n).integral_Ioi_eq_neg
      (hS.superexponentialDecay n) (hasDerivAt_deriv_edgeHermiteFunction (k n) n), neg_neg]
  rw [funext hA, funext fun n ↦ funext (hE n)]
  exact (hS.integral_Ioi (by norm_num)).neg

/-- The derivatives of the edge-rescaled Hermite functions of index `n` at the centre `√(2n)` tend
to `Ai'` with a common exponential tail. -/
theorem tendstoExpTail_deriv_edgeHermiteFunction_self :
    TendstoExpTail (1 / 4) (fun n ↦ deriv (edgeHermiteFunction n n)) (deriv Real.airyAi) atTop :=
  tendstoExpTail_edgeHermiteFunction_self.deriv_edgeHermiteFunction
    (.of_forall fun n ↦ by norm_num)

/-- The derivatives of the edge-rescaled Hermite functions of index `n - 1` at the centre `√(2n)`
tend to `Ai'` with a common exponential tail. -/
theorem tendstoExpTail_deriv_edgeHermiteFunction_pred :
    TendstoExpTail (1 / 4) (fun n ↦ deriv (edgeHermiteFunction (n - 1) n)) (deriv Real.airyAi)
      atTop := by
  refine tendstoExpTail_edgeHermiteFunction_pred.deriv_edgeHermiteFunction ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Nat.cast_sub hn]
  norm_num

end TauCeti
