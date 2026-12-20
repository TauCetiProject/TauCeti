/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Analysis.SpecialFunctions.Airy.RealIntegral
import TauCeti.Analysis.SpecialFunctions.Hermite.FourierIntegral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic

/-!
# The Hermite functions at the turning point

The Hermite function `ψₙ` (`TauCeti.hermiteFunction`) solves `ψ'' = (x² - 2n - 1) ψ`, which
oscillates for `x² < 2n + 1` and decays beyond. Near the turning point `x = √(2n)`, on the scale
`n^{-1/6}`, it is an Airy function (Plancherel–Rotach asymptotics at the soft edge): with
`x = √(2n) + σ / (√2 n^{1/6})`,

`2^{-1/4} n^{1/12} ψₙ(x) → Ai(σ)` as `n → ∞`, locally uniformly in `σ`,

and for every `s` these rescaled functions are bounded by `C exp(-σ)` on `[s, ∞)`, uniformly in
large `n`. These are the two inputs of the soft-edge limit of the Hermite kernel, whose edge
rescaling is built from `ψₙ` and `ψₙ₋₁` near `√(2n)`: the convergence identifies the limit kernel
with the Airy kernel, and the uniform exponential bound dominates the rescaled kernels on
half-lines.

## Method

Writing `X = √2 x`, the Hermite function is a Gaussian Fourier integral of `(b + i s)ⁿ` along any
horizontal line (`TauCeti.hermiteFunction_div_sqrt_two_eq_integral`, from
`TauCeti.integral_add_pow_mul_cexp_neg_sq_div_two_sub_I_mul`). At the edge `X = 2√n + σ n^{-1/6}`
the phase `n log(b + i s) - s² / 2 - i X s` has a double saddle at `b = √n`; we take
`b = X / 2 + 2 n^{1/6}`, slightly past it, and substitute `s = n^{1/6} τ`. Then the integrand
converges to `exp(-i τ³/3 - 2τ² + i (4 - σ) τ)` and is dominated by a Gaussian in `τ`, Stirling's
formula gives the limit of the prefactor, and dominated convergence produces the Airy integral
along the line `Im t = 2` (`TauCeti.integral_cexp_I_mul_cube_div_three_add_mul_add_mul_I`).
Because `b - X/2` does not depend on `σ`, the prefactor decays like `exp(-σ)` for every `σ`, and
the integrand stays dominated by `exp(-τ²/2)`; this gives the uniform bound.

## Main results

* `TauCeti.hermiteFunction_div_sqrt_two_eq_integral`: the shifted Fourier representation;
* `TauCeti.tendsto_hermiteFunction_edge`: joint convergence as `n → ∞` and `σ → σ₀`;
* `TauCeti.tendstoLocallyUniformly_hermiteFunction_edge`: locally uniform convergence to `Ai`;
* `TauCeti.exists_abs_hermiteFunction_edge_le`: the uniform exponential bound on half-lines;
* `TauCeti.hasDerivAt_sum_hermiteFunction_add_mul` and
  `TauCeti.sum_hermiteFunction_mul_eq_integral_Ioi`: the Hermite kernel `∑_{k<n} ψₖ(x) ψₖ(y)` as
  the integral `∫₀^∞ √(n/2) (ψₙ₋₁ ψₙ + ψₙ ψₙ₋₁)` along the diagonal, the form in which the kernel
  passes to the soft-edge limit.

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

/-! ### The shifted Fourier representation -/

/-- **The Hermite function as a shifted Gaussian Fourier integral.** For real `X` and every real
`b`, `ψₙ(X/√2) = exp(X²/4 + b²/2 - X b) / (√(2π) √(n! √π))
∫ (b + i s)ⁿ exp(-s²/2 + i (b - X) s) ds`. Choosing `b` near the saddle point of the integrand
is the starting point of saddle-point asymptotics. -/
theorem hermiteFunction_div_sqrt_two_eq_integral (n : ℕ) (X b : ℝ) :
    (hermiteFunction n (X / √2) : ℂ) =
      (Real.exp (X ^ 2 / 4 + b ^ 2 / 2 - X * b) / (√(2 * π) * √(n ! * √π)) : ℝ) *
        ∫ s : ℝ, ((b : ℂ) + s * I) ^ n * cexp (-(s : ℂ) ^ 2 / 2 + (b - X) * s * I) := by
  have hpt (s : ℝ) : ((s : ℂ) + -(b * I)) ^ n *
      cexp (-((s : ℂ) + -(b * I)) ^ 2 / 2 - I * X * ((s : ℂ) + -(b * I))) =
      (-I) ^ n * cexp (b ^ 2 / 2 - X * b) *
        (((b : ℂ) + s * I) ^ n * cexp (-(s : ℂ) ^ 2 / 2 + (b - X) * s * I)) := by
    have h1 : (s : ℂ) + -(b * I) = -I * (b + s * I) := by linear_combination (s : ℂ) * I_sq
    have h2 : -((s : ℂ) + -(b * I)) ^ 2 / 2 - I * X * ((s : ℂ) + -(b * I)) =
        (b ^ 2 / 2 - X * b) + (-(s : ℂ) ^ 2 / 2 + (b - X) * s * I) := by
      linear_combination ((X : ℂ) * b - b ^ 2 / 2) * I_sq
    rw [h2, h1, mul_pow, Complex.exp_add]
    ring
  have h := integral_add_pow_mul_cexp_neg_sq_div_two_sub_I_mul n (-(b * I)) X
  simp_rw [hpt, integral_const_mul] at h
  have he : cexp (b ^ 2 / 2 - X * b) * cexp (-(b ^ 2 / 2 - X * b)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hint : ∫ s : ℝ, ((b : ℂ) + s * I) ^ n * cexp (-(s : ℂ) ^ 2 / 2 + (b - X) * s * I) =
      (√(2 * π) : ℝ) * aeval (X : ℂ) (hermite n) * cexp (-(X : ℂ) ^ 2 / 2) *
        cexp (-(b ^ 2 / 2 - X * b)) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (neg_ne_zero.2 I_ne_zero))
      (Complex.exp_ne_zero (b ^ 2 / 2 - X * b)))
    linear_combination h - ((√(2 * π) : ℝ) * (-I) ^ n * aeval (X : ℂ) (hermite n) *
      cexp (-(X : ℂ) ^ 2 / 2)) * he
  have hX : X / √2 * √2 = X := div_mul_cancel₀ X (Real.sqrt_ne_zero'.2 two_pos)
  have hX2 : (X / √2) ^ 2 / 2 = X ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  have hcast : aeval (X : ℂ) (hermite n) = ((aeval X (hermite n) : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply ℂ X (hermite n)
  have hpi : (√(2 * π) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have key : cexp (X ^ 2 / 4 + b ^ 2 / 2 - X * b) * (cexp (-(X : ℂ) ^ 2 / 2) *
      cexp (-(b ^ 2 / 2 - X * b))) = cexp (-(X ^ 2 / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hint, hermiteFunction_def, hX, hX2, hcast]
  push_cast
  rw [← key]
  field_simp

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

/-- The prefactor of the rescaled representation. -/
private def edgePref (n : ℕ) (r σ : ℝ) : ℝ :=
  2 ^ (-(1 / 4 : ℝ)) * √r * r * edgeB r σ ^ n *
    Real.exp (edgeX r σ ^ 2 / 4 + edgeB r σ ^ 2 / 2 - edgeX r σ * edgeB r σ) /
      (√(2 * π) * √(n ! * √π))

/-- The rescaled integrand, in the variable `τ = s / r`. -/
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

/-- The square of the prefactor in terms of `Λ` and Stirling's sequence. -/
private theorem edgePref_sq {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ : ℝ)
    (hD : 0 < edgeD r⁻¹ σ) :
    edgePref n r σ ^ 2 =
      Real.exp (2 * edgeLogPref n r σ) / (4 * π * √π * Stirling.stirlingSeq n) := by
  have hs : 0 < Stirling.stirlingSeq n := lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos)
    (Stirling.sqrt_pi_le_stirlingSeq hn)
  have hfact : (n ! : ℝ) = Stirling.stirlingSeq n * (√(2 * n) * (n / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀]
    positivity
  have h2 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (√2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Real.sqrt_eq_rpow,
      ← Real.rpow_neg zero_le_two]
    norm_num
  have hsqrt2n : √(2 * (n : ℝ)) = √2 * r ^ 3 := by
    rw [Real.sqrt_mul zero_le_two, ← hrn, show r ^ 6 = (r ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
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
    rw [mul_pow, mul_pow, mul_pow, mul_pow, h2, Real.sq_sqrt hr.le, hE2, edgeB_eq hr]
    ring
  have hden : (√(2 * π) * √(n ! * √π)) ^ 2 = 2 * π * (n ! * √π) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [edgePref, div_pow, hnum, hden, hfact, hsqrt2n, hpow, hexpΛ]
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  norm_num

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
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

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

/-- `Λ` in the variables `ε = r⁻¹` and `σ`: up to an error of size `ε² m⁴ / (1 - ε² |m|)` it is
`m³/3 - σ m + σ² ε²/4`. -/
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
  have hm : Tendsto (fun p => edgeM (ε p) p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 2) := by
    have := ((hσ.mul (hε.pow 2)).div_const 2).const_add 2
    simpa [edgeM] using this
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
  have hsq := (((Real.continuous_exp.tendsto _).comp ((tendsto_edgeLogPref σ₀).const_mul 2)).div
    (hs.const_mul (4 * π * √π)) (by positivity)).sqrt
  have hval : √(Real.exp (2 * (8 / 3 - 2 * σ₀)) / (4 * π * √π * √π)) =
      Real.exp (8 / 3 - 2 * σ₀) / (2 * π) := by
    have h4 : 4 * π * √π * √π = (2 * π) ^ 2 := by
      rw [mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
      ring
    have he : Real.exp (2 * (8 / 3 - 2 * σ₀)) = Real.exp (8 / 3 - 2 * σ₀) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h4, he, ← div_pow, Real.sqrt_sq (by positivity)]
  rw [Function.comp_def, hval] at hsq
  refine hsq.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 σ₀),
    (tendsto_edgeD σ₀).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hp hDp
  have hn : p.1 ≠ 0 := by omega
  have hr := edgeR_pos hn
  rw [Pi.div_apply, ← edgePref_sq hn hr (edgeR_pow_six p.1) p.2 hDp, Real.sqrt_sq]
  have hb : 0 < edgeB ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) p.2 := by
    rw [edgeB_eq hr]
    positivity
  rw [edgePref]
  positivity

/-! ### The limit of the integrand -/

/-- The real part of the exponent of the rescaled integrand, in the variables of the limit. -/
private theorem edge_re_eq {r : ℝ} (hr : 0 < r) (σ τ : ℝ) (hD : 0 < edgeD r⁻¹ σ) :
    r ^ 6 * (r * τ / edgeB r σ) ^ 2 / 2 - (r * τ) ^ 2 / 2 =
      -(τ ^ 2 / 2 * ((edgeD r⁻¹ σ + 1) * edgeM r⁻¹ σ / edgeD r⁻¹ σ ^ 2)) := by
  have hm : edgeM r⁻¹ σ = r ^ 2 * (edgeD r⁻¹ σ - 1) := by
    rw [edgeD]
    field_simp
    ring
  have hD0 := hD.ne'
  rw [edgeB_eq hr, hm]
  generalize edgeD r⁻¹ σ = D at hD0 ⊢
  field_simp
  ring

/-- The imaginary part of the exponent of the rescaled integrand, in the variables of the
limit. -/
private theorem edge_im_eq {r : ℝ} (hr : 0 < r) (σ τ : ℝ) (hD : 0 < edgeD r⁻¹ σ) :
    r ^ 6 * (r * τ / edgeB r σ) - r ^ 6 * (r * τ / edgeB r σ) ^ 3 / 3 +
        (edgeB r σ - edgeX r σ) * (r * τ) =
      τ * (edgeM r⁻¹ σ ^ 2 / edgeD r⁻¹ σ - σ) - τ ^ 3 / (3 * edgeD r⁻¹ σ ^ 3) := by
  have hm : edgeM r⁻¹ σ = r ^ 2 * (edgeD r⁻¹ σ - 1) := by
    rw [edgeD]
    field_simp
    ring
  have hD0 := hD.ne'
  rw [edgeB_eq hr, hm, edgeX]
  generalize edgeD r⁻¹ σ = D at hD0 ⊢
  field_simp
  ring

/-- The rescaled integrand as an exponential: the cubic Taylor polynomial of `n log(1 + u)`
combines with the Gaussian phase into the limit exponent, up to the Taylor remainder. -/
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
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, Complex.norm_add_mul_I, one_pow,
      Real.sqrt_le_left (Real.exp_pos _).le, sq (Real.exp (t ^ 2 / 2)), ← Real.exp_add,
      add_halves]
    linarith [Real.add_one_le_exp (t ^ 2)]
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
  have hneg : ∫ t : ℝ, edgeLimit σ (-t) = ∫ τ : ℝ, edgeLimit σ τ := by
    have := Measure.integral_comp_mul_left (fun τ => edgeLimit σ τ) (-1)
    simpa using this
  rw [hneg] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show ((Real.exp (8 / 3 - 2 * σ) / (2 * π) : ℝ) : ℂ) = (Real.exp (8 / 3 - 2 * σ) : ℂ) / (2 * π)
    by push_cast; ring, div_mul_eq_mul_div, h]
  field_simp

/-! ### The edge limit -/

/-- The point `√(2n) + σ / (√2 n^{1/6})` is `X / √2` for the edge point `X = 2 r³ + σ / r`. -/
private theorem edgeX_div_sqrt_two {n : ℕ} (hn : n ≠ 0) (σ : ℝ) :
    edgeX ((n : ℝ) ^ ((1 : ℝ) / 6)) σ / √2 = √(2 * n) + σ / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6)) := by
  have hr := edgeR_pos hn
  have h6 := edgeR_pow_six n
  generalize (n : ℝ) ^ ((1 : ℝ) / 6) = r at hr h6 ⊢
  rw [← h6, edgeX]
  have h2 : √(2 * r ^ 6) = √2 * r ^ 3 := by
    rw [Real.sqrt_mul zero_le_two, show r ^ 6 = (r ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  rw [h2]
  field_simp
  linear_combination (-r ^ 4) * hs

/-- **The soft-edge limit of the Hermite functions**, jointly in the edge variable: as `n → ∞`
and `σ → σ₀`, `2^{-1/4} n^{1/12} ψₙ(√(2n) + σ / (√2 n^{1/6})) → Ai(σ₀)`. -/
theorem tendsto_hermiteFunction_edge (σ₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => 2 ^ (-(1 / 4 : ℝ)) * (p.1 : ℝ) ^ ((1 : ℝ) / 12) *
      hermiteFunction p.1 (√(2 * p.1) + p.2 / (√2 * (p.1 : ℝ) ^ ((1 : ℝ) / 6))))
      (atTop ×ˢ 𝓝 σ₀) (𝓝 (Real.airyAi σ₀)) := by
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
  have hb : 0 < edgeB ((p.1 : ℝ) ^ ((1 : ℝ) / 6)) p.2 := by
    rw [edgeB_eq hr]
    positivity
  have h12 : (p.1 : ℝ) ^ ((1 : ℝ) / 12) = √((p.1 : ℝ) ^ ((1 : ℝ) / 6)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  simp only [Function.comp_apply]
  rw [← edge_rep p.1 hr p.2 hb, Complex.ofReal_re, edgeX_div_sqrt_two hn, h12]

/-- **Locally uniform soft-edge limit of the Hermite functions**:
`2^{-1/4} n^{1/12} ψₙ(√(2n) + σ / (√2 n^{1/6})) → Ai(σ)` locally uniformly in `σ`. -/
theorem tendstoLocallyUniformly_hermiteFunction_edge :
    TendstoLocallyUniformly (fun (n : ℕ) (σ : ℝ) => 2 ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) *
      hermiteFunction n (√(2 * n) + σ / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6)))) Real.airyAi atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro σ₀
  have h1 := (Real.differentiable_airyAi.continuous.tendsto σ₀).comp
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 σ₀))
  exact (h1.prodMk_nhds (tendsto_hermiteFunction_edge σ₀)).mono_right (nhds_le_uniformity _)

/-! ### The uniform exponential bound -/

/-- The prefactor is `exp Λ` over Stirling's normalization. -/
private theorem edgePref_eq {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ : ℝ)
    (hD : 0 < edgeD r⁻¹ σ) :
    edgePref n r σ = Real.exp (edgeLogPref n r σ) / √(4 * π * √π * Stirling.stirlingSeq n) := by
  have hb : 0 < edgeB r σ := by
    rw [edgeB_eq hr]
    positivity
  have h0 : 0 ≤ edgePref n r σ := by
    rw [edgePref]
    positivity
  have hs : 0 < Stirling.stirlingSeq n := lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos)
    (Stirling.sqrt_pi_le_stirlingSeq hn)
  rw [← Real.sqrt_sq h0, edgePref_sq hn hr hrn σ hD, Real.sqrt_div' _ (by positivity),
    show 2 * edgeLogPref n r σ = edgeLogPref n r σ + edgeLogPref n r σ by ring, Real.exp_add,
    Real.sqrt_mul_self (Real.exp_pos _).le]

/-- **Comparison of `Λ` along the edge variable**: since the line of integration moves with `X`,
`Λ(σ) ≤ Λ(0) - σ - σ / D₀ - σ² ε² / 8` with `D₀ = 1 + 2 ε²`. -/
private theorem edgeLogPref_le {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ 6 = n) (σ : ℝ)
    (hD : 0 < edgeD r⁻¹ σ) :
    edgeLogPref n r σ ≤ edgeLogPref n r 0 - σ - σ / edgeD r⁻¹ 0 - σ ^ 2 * r⁻¹ ^ 2 / 8 := by
  have hD0 : 0 < edgeD r⁻¹ 0 := by
    simp only [edgeD, edgeM]
    positivity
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
  have hm : 1 ≤ edgeM r⁻¹ σ := by
    have : -|s| ≤ σ := (neg_abs_le s).trans hσ
    simp only [edgeM]
    nlinarith [sq_nonneg r⁻¹]
  have hD : 0 < edgeD r⁻¹ σ := by
    simp only [edgeD]
    positivity
  refine (norm_edgeG_le hr hrn σ τ hD).trans ?_
  have hc : 1 ≤ (edgeD r⁻¹ σ + 1) * edgeM r⁻¹ σ / edgeD r⁻¹ σ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    simp only [edgeD]
    nlinarith [sq_nonneg r⁻¹, mul_nonneg (sq_nonneg r⁻¹) (sq_nonneg (edgeM r⁻¹ σ)),
      mul_le_mul_of_nonneg_left hm (sq_nonneg r⁻¹)]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg τ)]

/-- The bound at a single `n`: on `σ ≥ s`, for `ε² < 1/2` and `|s| ε² < 1`, the rescaled Hermite
function is at most `pref(n, 0) e^{|s|} √(2π) e^{-σ}`. -/
private theorem abs_edge_le {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) (h6 : r ^ 6 = n) {s σ : ℝ}
    (hσ : s ≤ σ) (hε : r⁻¹ ^ 2 < 1 / 2) (hεs : |s| * r⁻¹ ^ 2 < 1) :
    |2 ^ (-(1 / 4 : ℝ)) * √r * hermiteFunction n (edgeX r σ / √2)| ≤
      edgePref n r 0 * Real.exp |s| * √(2 * π) * Real.exp (-σ) := by
  have hm : 1 ≤ edgeM r⁻¹ σ := by
    have : -|s| ≤ σ := (neg_abs_le s).trans hσ
    simp only [edgeM]
    nlinarith [sq_nonneg r⁻¹]
  have hD : 0 < edgeD r⁻¹ σ := by
    simp only [edgeD]
    positivity
  have hD0 : 0 < edgeD r⁻¹ 0 := by
    simp only [edgeD, edgeM]
    positivity
  have hb : 0 < edgeB r σ := by
    rw [edgeB_eq hr]
    positivity
  have hint : ‖∫ τ : ℝ, edgeG n r σ τ‖ ≤ √(2 * π) := by
    refine (norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
      (ae_of_all _ fun τ => norm_edgeG_le_of_le hr h6 hσ hε.le
        (by rw [mul_comm]; exact hεs.le) τ)).trans_eq ?_
    rw [integral_gaussian]
    congr 1
    ring
  -- `Λ(σ) ≤ Λ(0) + |s| - σ`
  have hΛ : edgeLogPref n r σ ≤ edgeLogPref n r 0 + |s| - σ := by
    have h1 := edgeLogPref_le hr h6 σ hD
    have h2 : -σ / edgeD r⁻¹ 0 ≤ |s| := by
      rcases le_or_gt 0 σ with h | h
      · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le).trans (abs_nonneg s)
      · have hD1 : 1 ≤ edgeD r⁻¹ 0 := by
          simp only [edgeD, edgeM]
          nlinarith [sq_nonneg r⁻¹]
        calc -σ / edgeD r⁻¹ 0 ≤ -σ := div_le_self (by linarith) hD1
          _ ≤ |s| := by linarith [neg_abs_le s]
    have h3 : 0 ≤ σ ^ 2 * r⁻¹ ^ 2 / 8 := by positivity
    rw [neg_div] at h2
    linarith
  have hpref_le : edgePref n r σ ≤ edgePref n r 0 * Real.exp |s| * Real.exp (-σ) := by
    rw [edgePref_eq hn hr h6 σ hD, edgePref_eq hn hr h6 0 hD0, div_mul_eq_mul_div,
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
        mul_le_mul hpref_le hint (norm_nonneg _) (by rw [edgePref_eq hn hr h6 0 hD0]; positivity)
    _ = _ := by ring

/-- **Uniform exponential bound at the soft edge**: for every `s` there are `C` and `N` with
`|2^{-1/4} n^{1/12} ψₙ(√(2n) + σ / (√2 n^{1/6}))| ≤ C exp(-σ)` for all `n ≥ N` and `σ ≥ s`. -/
theorem exists_abs_hermiteFunction_edge_le (s : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ σ ≥ s, |2 ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) *
      hermiteFunction n (√(2 * n) + σ / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6)))| ≤
        C * Real.exp (-σ) := by
  have hpref := (tendsto_edgePref 0).comp
    ((tendsto_id (x := (atTop : Filter ℕ))).prodMk (tendsto_const_nhds (x := (0 : ℝ))))
  have hε2 := tendsto_edgeEps.pow 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((eventually_ge_atTop 1).and
    (hpref.eventually (gt_mem_nhds (lt_add_one _)))).and
    ((hε2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1 / 2))).and
    ((hε2.const_mul |s|).eventually (gt_mem_nhds (by norm_num : |s| * (0 : ℝ) ^ 2 < 1)))))
  refine ⟨(Real.exp (8 / 3 - 2 * 0) / (2 * π) + 1) * Real.exp |s| * √(2 * π), N,
    fun n hn σ hσ => ?_⟩
  obtain ⟨⟨hn1, hP⟩, hε, hεs⟩ := hN n hn
  simp only [Function.comp_apply, id] at hP
  have hn0 : n ≠ 0 := by omega
  have h12 : (n : ℝ) ^ ((1 : ℝ) / 12) = √((n : ℝ) ^ ((1 : ℝ) / 6)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [← edgeX_div_sqrt_two hn0, h12]
  refine (abs_edge_le hn0 (edgeR_pos hn0) (edgeR_pow_six n) hσ hε hεs).trans ?_
  gcongr

/-! ### The kernel along the diagonal -/

/-- **Derivative of the Hermite kernel along the diagonal.** The derivative of
`z ↦ ∑_{k<n} ψₖ(x + z) ψₖ(y + z)` telescopes by the ladder relation
`TauCeti.hasDerivAt_hermiteFunction` to
`-√(n/2) (ψₙ₋₁(x + z) ψₙ(y + z) + ψₙ(x + z) ψₙ₋₁(y + z))`. -/
theorem hasDerivAt_sum_hermiteFunction_add_mul (n : ℕ) (x y z : ℝ) :
    HasDerivAt
      (fun z => ∑ k ∈ Finset.range n, hermiteFunction k (x + z) * hermiteFunction k (y + z))
      (-(√((n : ℝ) / 2) * (hermiteFunction (n - 1) (x + z) * hermiteFunction n (y + z) +
        hermiteFunction n (x + z) * hermiteFunction (n - 1) (y + z)))) z := by
  have hd (k : ℕ) := ((hasDerivAt_hermiteFunction k (x + z)).comp_const_add x z).mul
    ((hasDerivAt_hermiteFunction k (y + z)).comp_const_add y z)
  refine (HasDerivAt.fun_sum fun k _ => hd k).congr_deriv ?_
  set T : ℕ → ℝ := fun k => √((k : ℝ) / 2) * (hermiteFunction (k - 1) (x + z) *
    hermiteFunction k (y + z) + hermiteFunction k (x + z) * hermiteFunction (k - 1) (y + z))
  have hT (k : ℕ) : (√((k : ℝ) / 2) * hermiteFunction (k - 1) (x + z) -
      √(((k : ℝ) + 1) / 2) * hermiteFunction (k + 1) (x + z)) * hermiteFunction k (y + z) +
      hermiteFunction k (x + z) * (√((k : ℝ) / 2) * hermiteFunction (k - 1) (y + z) -
      √(((k : ℝ) + 1) / 2) * hermiteFunction (k + 1) (y + z)) = T k - T (k + 1) := by
    simp only [T, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl fun k _ => hT k, Finset.sum_range_sub']
  simp [T]

/-- A product of translated Hermite functions is integrable. -/
private theorem integrable_hermiteFunction_add_mul (a b : ℕ) (x y : ℝ) :
    Integrable fun z => hermiteFunction a (x + z) * hermiteFunction b (y + z) := by
  refine (((memLp_two_hermiteFunction a).integrable_sq.comp_add_left x).add
    ((memLp_two_hermiteFunction b).integrable_sq.comp_add_left y)).mono'
    (Continuous.aestronglyMeasurable (((continuous_hermiteFunction a).comp
      (continuous_const.add continuous_id)).mul ((continuous_hermiteFunction b).comp
      (continuous_const.add continuous_id)))) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|hermiteFunction a (x + z)| - |hermiteFunction b (y + z)|),
    sq_abs (hermiteFunction a (x + z)), sq_abs (hermiteFunction b (y + z)),
    abs_nonneg (hermiteFunction a (x + z)), abs_nonneg (hermiteFunction b (y + z))]

/-- **The Hermite kernel as an integral along the diagonal**:
`∑_{k<n} ψₖ(x) ψₖ(y) = ∫₀^∞ √(n/2) (ψₙ₋₁(x + z) ψₙ(y + z) + ψₙ(x + z) ψₙ₋₁(y + z)) dz`.
It integrates `TauCeti.hasDerivAt_sum_hermiteFunction_add_mul`, the Hermite functions vanishing
at infinity. At the soft edge it writes the rescaled kernel through the functions of
`TauCeti.tendsto_hermiteFunction_edge`. -/
theorem sum_hermiteFunction_mul_eq_integral_Ioi (n : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range n, hermiteFunction k x * hermiteFunction k y =
      ∫ z in Ioi (0 : ℝ), √((n : ℝ) / 2) * (hermiteFunction (n - 1) (x + z) *
        hermiteFunction n (y + z) +
          hermiteFunction n (x + z) * hermiteFunction (n - 1) (y + z)) := by
  have hdecay (k : ℕ) (x : ℝ) : Tendsto (fun z => hermiteFunction k (x + z)) atTop (𝓝 0) := by
    have h := (hermiteSchwartzMap k).tendsto_cocompact.mono_left atTop_le_cocompact
    rw [coe_hermiteSchwartzMap] at h
    exact h.comp (tendsto_atTop_add_const_left _ x tendsto_id)
  have hlim : Tendsto (fun z => ∑ k ∈ Finset.range n,
      hermiteFunction k (x + z) * hermiteFunction k (y + z)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range n) fun k _ => (hdecay k x).mul (hdecay k y)
  have hint : IntegrableOn (fun z => -(√((n : ℝ) / 2) * (hermiteFunction (n - 1) (x + z) *
      hermiteFunction n (y + z) + hermiteFunction n (x + z) * hermiteFunction (n - 1) (y + z))))
      (Ioi 0) :=
    (((integrable_hermiteFunction_add_mul _ _ x y).add
      (integrable_hermiteFunction_add_mul _ _ x y)).const_mul _).neg.integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun z => ∑ k ∈ Finset.range n,
      hermiteFunction k (x + z) * hermiteFunction k (y + z))
    (Continuous.continuousWithinAt (continuous_finsetSum _ fun k _ =>
      ((continuous_hermiteFunction k).comp (continuous_const.add continuous_id)).mul
        ((continuous_hermiteFunction k).comp (continuous_const.add continuous_id))))
    (fun z _ => hasDerivAt_sum_hermiteFunction_add_mul n x y z) hint hlim
  rw [integral_neg, zero_sub, neg_inj] at h
  simpa only [add_zero] using h.symm

end TauCeti
