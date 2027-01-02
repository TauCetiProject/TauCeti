/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Auxiliary
import TauCeti.Analysis.LaplaceTransform.OneAddSqKernel
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Generalized.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.StieltjesTypeIntegrals

/-!
# The auxiliary functions of the sine and cosine integrals for large argument

The auxiliary functions `f` and `g` of the sine and cosine integrals are Laplace integrals
(DLMF 6.7.13–6.7.14),

`f(z) = ∫₀^∞ e^{−zt}/(t² + 1) dt` and `g(z) = ∫₀^∞ t e^{−zt}/(t² + 1) dt`, for `Re z > 0`.

Turning the ray of integration by an angle `θ` with `|θ| < π/2`, short of the poles at `t = ±i`,
gives representations for `|ph z + θ| < π/2`, and together these cover the slit plane
`|ph z| < π`. Expanding `1/(1 + t²)` in a finite geometric series gives the expansions of DLMF
§6.12(ii),

`f(z) ∼ ∑ (−1)^m (2m)!/z^{2m+1}` and `g(z) ∼ ∑ (−1)^m (2m+1)!/z^{2m+2}`,

with an exact remainder, bounds for that remainder, and validity in every sector `|ph z| ≤ π − δ`.
Through DLMF 6.2.19–6.2.20 these expansions describe
`si(z)` and `Ci(z)` for large `z`, for instance near their zeros.

DLMF writes the expansions with the prefactors `1/z` and `1/z²` taken out, as
`f(z) = z⁻¹ (∑_{m<n} (−1)^m (2m)!/z^{2m} + R_n^{(f)}(z))`; the remainders here are `R_n^{(f)}(z)/z`
and `R_n^{(g)}(z)/z²`, and the bounds below are DLMF's bounds for `R_n^{(f)}` and `R_n^{(g)}`
divided by `|z|` and `|z|²`.

## Main results

* `TauCeti.sinIntegralAuxF_eq_rayLaplace`, `TauCeti.sinIntegralAuxG_eq_rayLaplace`: the
  representations along a ray, for `z ≠ 0` with `|ph z + θ| < π/2`.
* `TauCeti.sinIntegralAuxF_eq_sum_add_integral`, `TauCeti.sinIntegralAuxG_eq_sum_add_integral`:
  the expansions with their remainders as integrals, for `Re z > 0` (DLMF 6.12.5–6.12.8).
* `TauCeti.norm_sinIntegralAuxF_sub_sum_le`, `TauCeti.norm_sinIntegralAuxG_sub_sum_le`: for
  `z ≠ 0` with `|ph z| ≤ π/4` the remainder is at most the first neglected term in modulus.
* `TauCeti.norm_sinIntegralAuxF_sub_sum_le_div_abs_sin`,
  `TauCeti.norm_sinIntegralAuxG_sub_sum_le_div_abs_sin`: for `0 < |ph z| < π/2` it is at most
  `csc (2 |ph z|)` times that term.
* `TauCeti.sinIntegralAuxF_ofReal_re_sub_sum_mem_uIcc`,
  `TauCeti.sinIntegralAuxG_ofReal_re_sub_sum_mem_uIcc`: for `x > 0` the remainder lies between `0`
  and the first neglected term, so it has the sign of that term.
* `TauCeti.hasAsymptoticExpansion_sinIntegralAuxF`,
  `TauCeti.hasAsymptoticExpansion_sinIntegralAuxG`: DLMF 6.12.3 and 6.12.4 in `|ph z| ≤ π − δ`.

## Implementation notes

By DLMF 8.21.1 at order `0`, `−Ci(z) ∓ i si(z) = Γ(0, z e^{∓πi/2})` on the logarithmic plane, so
`g ± i f = e^{∓iz} Γ(0, ∓iz)`. The ray form of DLMF 8.6.4 for `Γ(0, ·)`, turned by `±π/2`, has the
kernel `±i/(1 ± it) = (t ± i)/(1 + t²)`. The remainder is estimated for the kernels
`t^{a−1}/(1 + t²)` in `TauCeti.Analysis.LaplaceTransform.OneAddSqKernel`. On the ray `θ = −ph z`
the exponent `zt` is positive, which gives the remainder bounds; the ray `θ = −ph z/2` gives bounds
that are uniform in a sector `|ph z| ≤ π − δ`, which give the expansions. The argument follows the
treatment of the auxiliary Fresnel functions in
`TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Auxiliary`, with the Laplace variable `z` in place of
`πz²/2` and `Γ(0, ·)` in place of `Γ(½, ·)`.

## References

* *NIST Digital Library of Mathematical Functions*, 6.7.13–6.7.14, <https://dlmf.nist.gov/6.7.iii>,
  and 6.12.3–6.12.8, <https://dlmf.nist.gov/6.12.ii>.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (3.3.10), p. 37.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Real Topology Nat

namespace TauCeti

/-! ### The Laplace integrals along a ray -/

/-- `∫ e^{−zt} t^k/(1 + t²) dt` along the ray `ph t = θ`, at `z = e^{log z}`. -/
private def auxLaplace (k : ℕ) (θ : ℝ) (z : ℂ) : ℂ :=
  rayLaplace (fun t => t ^ k / (1 + t ^ 2)) θ (log z)

/-- For `s = ±1`, `g(z) + s i f(z) = e^{−siz} Γ(0, −siz)`, with `Γ(0, ·)` written as the Laplace
integral of `1/(1 + t)` along the ray `ph t = θ + sπ/2` and that ray turned back by `−sπ/2`. -/
private theorem sinIntegralAuxG_add_mul_sinIntegralAuxF_eq_smul_rayLaplace {s : ℝ}
    (hs : s = 1 ∨ s = -1) {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |arg z + θ| < π / 2) :
    sinIntegralAuxG z + s * I * sinIntegralAuxF z =
      (s * I : ℂ) • rayLaplace (fun t => 1 / (1 + t * (s * I))) θ (log z) := by
  have hj : (s * I : ℂ) ^ 2 = -1 := sign_mul_I_sq (by exact_mod_cast hs)
  have hsI : (s * I : ℂ) ≠ 0 := fun h0 => by simp [h0] at hj
  have hq : cexp ((s * π / 2 : ℝ) * I) = s * I := by
    simpa [mul_div_assoc] using exp_sign_mul_pi_div_two_mul_I hs
  have hw : cexp (log z - (s * π / 2 : ℝ) * I) = -(s * I * z) := by
    rw [sub_eq_add_neg, exp_add, exp_log hz, exp_neg, hq, mul_inv_eq_iff_eq_mul₀ hsI]
    linear_combination z * hj
  have him : (log z - ((s * π / 2 : ℝ) : ℂ) * I).im + (θ + s * π / 2) = arg z + θ := by
    simp [log_im]
  -- `e^{siz} (g + s i f) = Γ(0, −siz)`, and `Γ(0, ·)` as a Laplace integral along a ray
  have hrel := exp_mul_sinIntegralAuxG_add_mul_sinIntegralAuxF (s := (s : ℂ))
    (by rcases hs with rfl | rfl <;> simp) z
  rw [neg_cosIntegral_sub_mul_sinIntegralTail hs hz,
    upperIncompleteGammaLog_eq_exp_neg_div_Gamma_mul_rayLaplace (a := 0) (by simp)
      (θ := θ + s * π / 2)
      ((abs_add_le _ _).trans_lt (by rw [abs_sign_mul_pi_div_two hs]; linarith))
      (by rw [him]; exact h),
    hw, neg_neg, sub_zero, Gamma_one, div_one, rayLaplace_add_angle, hq] at hrel
  simp only [neg_zero, cpow_zero] at hrel
  exact mul_left_cancel₀ (exp_ne_zero _) hrel

/-- For `s = ±1`, `g(z) + s i f(z)` is the Laplace integral of `(t + s i)/(1 + t²)` along a ray. -/
private theorem sinIntegralAuxG_add_mul_sinIntegralAuxF {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ}
    (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2) (h : |arg z + θ| < π / 2) :
    sinIntegralAuxG z + s * I * sinIntegralAuxF z =
      auxLaplace 1 θ z + s * I * auxLaplace 0 θ z := by
  have hsplit := rayLaplace_cpow_div_one_add_mul_sign_mul_I (a := 1) (by simp) hs hθ
    (ζ := log z) (by rwa [log_im])
  simp only [sub_self, cpow_zero, add_sub_cancel_right, cpow_one] at hsplit
  rw [sinIntegralAuxG_add_mul_sinIntegralAuxF_eq_smul_rayLaplace hs hz hθ h, hsplit, auxLaplace,
    auxLaplace, smul_eq_mul]
  simp only [pow_zero, pow_one]
  linear_combination -rayLaplace (fun t => t / (1 + t ^ 2)) θ (log z) *
    sign_mul_I_sq (s := (s : ℂ)) (by exact_mod_cast hs)

/-- `f` and `g` as members `k = 0` and `k = 1` of the family `auxLaplace k θ`. -/
private theorem sinIntegralAuxF_eq_auxLaplace_and_sinIntegralAuxG_eq_auxLaplace {z : ℂ}
    (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2) (h : |arg z + θ| < π / 2) :
    sinIntegralAuxF z = auxLaplace 0 θ z ∧ sinIntegralAuxG z = auxLaplace 1 θ z := by
  have h₁ := sinIntegralAuxG_add_mul_sinIntegralAuxF (.inl rfl) hz hθ h
  have h₂ := sinIntegralAuxG_add_mul_sinIntegralAuxF (.inr rfl) hz hθ h
  push_cast at h₁ h₂
  constructor
  · linear_combination (-I / 2) * (h₁ - h₂) +
      (sinIntegralAuxF z - auxLaplace 0 θ z) * I_sq
  · linear_combination (h₁ + h₂) / 2

/-- **The auxiliary function `f` as a Laplace integral along a ray.** For `z ≠ 0`, `|θ| < π/2` and
`|ph z + θ| < π/2`, `f(z)` is the integral of `e^{−zt}/(1 + t²)` along the ray `ph t = θ`. For
`θ = 0` this is the second integral of DLMF 6.7.13. The integral is written with
`TauCeti.rayLaplace`, at the logarithm `log z` of `z`. -/
theorem sinIntegralAuxF_eq_rayLaplace {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |arg z + θ| < π / 2) :
    sinIntegralAuxF z = rayLaplace (fun t => 1 / (1 + t ^ 2)) θ (log z) := by
  simpa [auxLaplace] using
    (sinIntegralAuxF_eq_auxLaplace_and_sinIntegralAuxG_eq_auxLaplace hz hθ h).1

/-- **The auxiliary function `g` as a Laplace integral along a ray.** For `z ≠ 0`, `|θ| < π/2` and
`|ph z + θ| < π/2`, `g(z)` is the integral of `t e^{−zt}/(1 + t²)` along the ray `ph t = θ`. For
`θ = 0` this is the second integral of DLMF 6.7.14. The integral is written with
`TauCeti.rayLaplace`, at the logarithm `log z` of `z`. -/
theorem sinIntegralAuxG_eq_rayLaplace {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |arg z + θ| < π / 2) :
    sinIntegralAuxG z = rayLaplace (fun t => t / (1 + t ^ 2)) θ (log z) := by
  simpa [auxLaplace] using
    (sinIntegralAuxF_eq_auxLaplace_and_sinIntegralAuxG_eq_auxLaplace hz hθ h).2

/-! ### The large-argument expansions

`f` and `g` are treated together, as the members `j = 0` and `j = 1` of a family. The remainder of
the expansion of either after `n` terms is `±` the member `2n + j`. -/

/-- The exponents of the expansion at `a = j + 1`. -/
private theorem add_one_add_two_mul_eq (j m : ℕ) :
    (j + 1 + 2 * m : ℂ) = (2 * m + j : ℕ) + 1 := by
  push_cast
  ring

/-- The expansion with its exact remainder. -/
private theorem auxLaplace_eq_sum_add {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |arg z + θ| < π / 2) (j n : ℕ) :
    auxLaplace j θ z =
      ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / z ^ (2 * m + j + 1)) +
        (-1) ^ n * auxLaplace (2 * n + j) θ z := by
  have hs := rayLaplace_cpow_div_one_add_sq_eq_sum_add (a := j + 1)
    (by rw [add_re, natCast_re, one_re]; positivity) hθ (ζ := log z) (by rwa [log_im]) n
  simp only [add_one_add_two_mul_eq, add_sub_cancel_right, cpow_natCast,
    Gamma_natCast_add_one_mul_cexp_neg_mul_log hz] at hs
  rw [auxLaplace, hs, auxLaplace]

/-- The remainder of the expansion in the notation of
`TauCeti.norm_rayLaplace_cpow_div_one_add_sq_sub_sum_le`, at `a = j + 1`. -/
private theorem auxLaplace_sub_sum_eq {z : ℂ} (hz : z ≠ 0) (θ : ℝ) (j n : ℕ) :
    auxLaplace j θ z - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / z ^ (2 * m + j + 1)) =
      rayLaplace (fun t => t ^ (((j + 1 : ℝ) : ℂ) - 1) / (1 + t ^ 2)) θ (log z) -
        ∑ m ∈ Finset.range n, (-1) ^ m * (Gamma ((j + 1 : ℝ) + 2 * m) *
          cexp (-(((j + 1 : ℝ) + 2 * m) * log z))) := by
  push_cast
  simp only [auxLaplace, add_one_add_two_mul_eq, add_sub_cancel_right, cpow_natCast,
    Gamma_natCast_add_one_mul_cexp_neg_mul_log hz]

/-- The modulus of the first neglected term in the same notation. -/
private theorem norm_Gamma_mul_cexp_eq {z : ℂ} (hz : z ≠ 0) (j n : ℕ) :
    ‖Gamma ((j + 1 : ℝ) + 2 * n) * cexp (-(((j + 1 : ℝ) + 2 * n) * log z))‖ =
      (2 * n + j)! / ‖z‖ ^ (2 * n + j + 1) := by
  push_cast
  rw [add_one_add_two_mul_eq, Gamma_natCast_add_one_mul_cexp_neg_mul_log hz, norm_div, norm_pow,
    norm_natCast]

/-- Along the positive axis the members of the family are integrals over `(0, ∞)`. -/
private theorem auxLaplace_zero_angle {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    auxLaplace k 0 z = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-(z * t)) / (t ^ 2 + 1) := by
  rw [auxLaplace, rayLaplace_zero_angle, exp_log hz]
  congr 1 with t
  rw [smul_eq_mul, add_comm (1 : ℂ)]
  ring

section Remainder

variable {H : ℂ → ℂ} {j : ℕ}

/-- The remainder on the positive ray, for `Re z > 0`. -/
private theorem sub_sum_eq_integral
    (hH : ∀ z : ℂ, z ≠ 0 → ∀ θ : ℝ, |θ| < π / 2 → |arg z + θ| < π / 2 → H z = auxLaplace j θ z)
    {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    H z = ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / z ^ (2 * m + j + 1)) +
      (-1) ^ n * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * n + j) * cexp (-(z * t)) / (t ^ 2 + 1) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hθ : |(0 : ℝ)| < π / 2 := by simp [Real.pi_pos]
  have h : |arg z + 0| < π / 2 := by
    rw [add_zero]
    exact abs_arg_lt_pi_div_two_iff.2 (.inl hz)
  rw [hH z hz0 0 hθ h, auxLaplace_eq_sum_add hz0 hθ h j n, auxLaplace_zero_angle hz0]

private theorem norm_sub_sum_le
    (hH : ∀ z : ℂ, z ≠ 0 → ∀ θ : ℝ, |θ| < π / 2 → |arg z + θ| < π / 2 → H z = auxLaplace j θ z)
    {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π / 4) (n : ℕ) :
    ‖H z - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / z ^ (2 * m + j + 1))‖ ≤
      (2 * n + j)! / ‖z‖ ^ (2 * n + j + 1) := by
  have hb := norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le (a := j + 1) (by positivity)
    (ζ := log z) (by rwa [log_im]) n
  rwa [← auxLaplace_sub_sum_eq hz, norm_Gamma_mul_cexp_eq hz, log_im,
    ← hH z hz _ (by rw [abs_neg]; linarith [Real.pi_pos]) (by simp [Real.pi_pos])] at hb

private theorem norm_sub_sum_le_div_abs_sin
    (hH : ∀ z : ℂ, z ≠ 0 → ∀ θ : ℝ, |θ| < π / 2 → |arg z + θ| < π / 2 → H z = auxLaplace j θ z)
    {z : ℂ} (hz : arg z ≠ 0) (h : |arg z| < π / 2) (n : ℕ) :
    ‖H z - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / z ^ (2 * m + j + 1))‖ ≤
      (2 * n + j)! / ‖z‖ ^ (2 * n + j + 1) / |Real.sin (2 * arg z)| := by
  have hz0 : z ≠ 0 := fun h0 => hz (by rw [h0, arg_zero])
  have hb := norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le_div_abs_sin (a := j + 1)
    (by positivity) (ζ := log z) (by rwa [log_im]) (by rwa [log_im]) n
  rwa [← auxLaplace_sub_sum_eq hz0, norm_Gamma_mul_cexp_eq hz0, log_im,
    ← hH z hz0 _ (by rwa [abs_neg]) (by simp [Real.pi_pos])] at hb

/-- On the positive axis the remainder is `(−1)ⁿ` times a number between `0` and
`(2n + j)!/x^{2n+j+1}`, so it lies between `0` and the first neglected term. -/
private theorem re_sub_sum_mem_uIcc
    (hH : ∀ z : ℂ, z ≠ 0 → ∀ θ : ℝ, |θ| < π / 2 → |arg z + θ| < π / 2 → H z = auxLaplace j θ z)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (H x).re - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / x ^ (2 * m + j + 1)) ∈
      uIcc 0 ((-1) ^ n * ((2 * n + j)! / x ^ (2 * n + j + 1))) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set R : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (2 * n + j) * Real.exp (-(x * t)) / (t ^ 2 + 1) with hRdef
  have hR : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * n + j) * cexp (-(x * t)) / (t ^ 2 + 1)) =
      (R : ℂ) := by
    rw [hRdef, ← integral_complex_ofReal]
    congr 1 with t
    push_cast
    ring
  have hsum : ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / (x : ℂ) ^ (2 * m + j + 1)) =
      ((∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / x ^ (2 * m + j + 1)) : ℝ) : ℂ) := by
    push_cast
    ring
  have he := sub_sum_eq_integral hH (z := x) (by simpa using hx) n
  rw [hR, hsum] at he
  have hre : (H x).re - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / x ^ (2 * m + j + 1)) =
      (-1) ^ n * R := by
    rw [he, add_re, ofReal_re, add_sub_cancel_left, ← ofReal_one, ← ofReal_neg, ← ofReal_pow,
      re_ofReal_mul, ofReal_re]
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => by positivity
  -- the bound by the first neglected term, at `ph x = 0`
  have hb := norm_sub_sum_le hH hx0 (by rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity) n
  rw [hsum, sub_eq_iff_eq_add'.2 he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_real, Real.norm_of_nonneg hR0, norm_real, Real.norm_of_nonneg hx.le] at hb
  rw [hre]
  rcases neg_one_pow_eq_or ℝ n with h1 | h1 <;> rw [h1]
  · rw [one_mul, one_mul, uIcc_of_le (by positivity)]
    exact ⟨hR0, hb⟩
  · rw [uIcc_of_ge (by rw [neg_one_mul, neg_nonpos]; positivity)]
    constructor <;> linarith

/-- The expansion in the sector: on the ray `θ = −ph z/2` the bounds are uniform. -/
private theorem hasAsymptoticExpansion_of_eq_auxLaplace
    (hH : ∀ z : ℂ, z ≠ 0 → ∀ θ : ℝ, |θ| < π / 2 → |arg z + θ| < π / 2 → H z = auxLaplace j θ z)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun m z => (z ^ (2 * m + j + 1))⁻¹) (fun m => (-1) ^ m * ((2 * m + j)! : ℂ)) H := by
  refine .of_isBigO fun n => ?_
  -- it suffices to treat small `δ`
  obtain ⟨η, hη, hηδ, hηπ⟩ : ∃ η > 0, η ≤ δ ∧ η ≤ π / 2 :=
    ⟨min δ (π / 2), lt_min hδ (by positivity), min_le_left _ _, min_le_right _ _⟩
  refine .of_bound ((Real.sin η)⁻¹ * Real.sin (η / 2) ^ (-(j + 1 + 2 * n : ℝ)) * (2 * n + j)!) ?_
  filter_upwards [mem_inf_of_left (Bornology.eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ π - δ)
  have habs : |arg z / 2| = |arg z| / 2 := by rw [abs_div, abs_two]
  have hb := norm_rayLaplace_neg_im_div_two_cpow_div_one_add_sq_sub_sum_le (a := j + 1)
    (by positivity) hη (by linarith [Real.pi_pos]) (ζ := log z) (by rw [log_im]; linarith) n
  rw [← auxLaplace_sub_sum_eq hz0, norm_Gamma_mul_cexp_eq hz0, log_im,
    ← hH z hz0 _ (by rw [abs_neg]; linarith)
      (by rw [← sub_eq_add_neg, sub_half]; linarith)] at hb
  have hsum : ∑ m ∈ Finset.range n, (z ^ (2 * m + j + 1))⁻¹ • ((-1) ^ m * ((2 * m + j)! : ℂ)) =
      ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + j)! / z ^ (2 * m + j + 1)) :=
    Finset.sum_congr rfl fun m _ => by rw [smul_eq_mul]; ring
  rw [hsum, norm_inv, norm_pow, mul_assoc _ ((2 * n + j)! : ℝ), ← div_eq_mul_inv]
  exact hb

end Remainder

private theorem sinIntegralAuxF_eq_auxLaplace {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |arg z + θ| < π / 2) : sinIntegralAuxF z = auxLaplace 0 θ z :=
  (sinIntegralAuxF_eq_auxLaplace_and_sinIntegralAuxG_eq_auxLaplace hz hθ h).1

private theorem sinIntegralAuxG_eq_auxLaplace {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π / 2)
    (h : |arg z + θ| < π / 2) : sinIntegralAuxG z = auxLaplace 1 θ z :=
  (sinIntegralAuxF_eq_auxLaplace_and_sinIntegralAuxG_eq_auxLaplace hz hθ h).2

/-- **DLMF 6.12.5 with 6.12.7**: for `Re z > 0`,
`f(z) = ∑_{m<n} (−1)^m (2m)!/z^{2m+1} + (−1)ⁿ ∫₀^∞ e^{−zt} t^{2n}/(t² + 1) dt`. -/
theorem sinIntegralAuxF_eq_sum_add_integral {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    sinIntegralAuxF z = ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m)! / z ^ (2 * m + 1)) +
      (-1) ^ n * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * n) * cexp (-(z * t)) / (t ^ 2 + 1) :=
  sub_sum_eq_integral (j := 0) (fun _ hz _ => sinIntegralAuxF_eq_auxLaplace hz) hz n

/-- **DLMF 6.12.6 with 6.12.8**: for `Re z > 0`,
`g(z) = ∑_{m<n} (−1)^m (2m+1)!/z^{2m+2} + (−1)ⁿ ∫₀^∞ e^{−zt} t^{2n+1}/(t² + 1) dt`. -/
theorem sinIntegralAuxG_eq_sum_add_integral {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    sinIntegralAuxG z = ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + 1)! / z ^ (2 * m + 2)) +
      (-1) ^ n * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * n + 1) * cexp (-(z * t)) / (t ^ 2 + 1) :=
  sub_sum_eq_integral (j := 1) (fun _ hz _ => sinIntegralAuxG_eq_auxLaplace hz) hz n

/-- **The remainder of the expansion of `f` in `|ph z| ≤ π/4`, `z ≠ 0`,** (DLMF §6.12(ii)) is at
most the first neglected term `(2n)!/|z|^{2n+1}` in modulus. -/
theorem norm_sinIntegralAuxF_sub_sum_le {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π / 4) (n : ℕ) :
    ‖sinIntegralAuxF z - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m)! / z ^ (2 * m + 1))‖ ≤
      (2 * n)! / ‖z‖ ^ (2 * n + 1) :=
  norm_sub_sum_le (j := 0) (fun _ hz _ => sinIntegralAuxF_eq_auxLaplace hz) hz h n

/-- **The remainder of the expansion of `f` in `0 < |ph z| < π/2`** (DLMF §6.12(ii)) is at most
`csc (2 |ph z|)` times the first neglected term `(2n)!/|z|^{2n+1}` in modulus. For
`|ph z| ≤ π/4` the bound `TauCeti.norm_sinIntegralAuxF_sub_sum_le` is better. -/
theorem norm_sinIntegralAuxF_sub_sum_le_div_abs_sin {z : ℂ} (hz : arg z ≠ 0)
    (h : |arg z| < π / 2) (n : ℕ) :
    ‖sinIntegralAuxF z - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m)! / z ^ (2 * m + 1))‖ ≤
      (2 * n)! / ‖z‖ ^ (2 * n + 1) / |Real.sin (2 * arg z)| :=
  norm_sub_sum_le_div_abs_sin (j := 0) (fun _ hz _ => sinIntegralAuxF_eq_auxLaplace hz) hz h n

/-- **The remainder of the expansion of `g` in `|ph z| ≤ π/4`, `z ≠ 0`,** (DLMF §6.12(ii)) is at
most the first neglected term `(2n+1)!/|z|^{2n+2}` in modulus. -/
theorem norm_sinIntegralAuxG_sub_sum_le {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ π / 4) (n : ℕ) :
    ‖sinIntegralAuxG z - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + 1)! / z ^ (2 * m + 2))‖ ≤
      (2 * n + 1)! / ‖z‖ ^ (2 * n + 2) :=
  norm_sub_sum_le (j := 1) (fun _ hz _ => sinIntegralAuxG_eq_auxLaplace hz) hz h n

/-- **The remainder of the expansion of `g` in `0 < |ph z| < π/2`** (DLMF §6.12(ii)) is at most
`csc (2 |ph z|)` times the first neglected term `(2n+1)!/|z|^{2n+2}` in modulus. For
`|ph z| ≤ π/4` the bound `TauCeti.norm_sinIntegralAuxG_sub_sum_le` is better. -/
theorem norm_sinIntegralAuxG_sub_sum_le_div_abs_sin {z : ℂ} (hz : arg z ≠ 0)
    (h : |arg z| < π / 2) (n : ℕ) :
    ‖sinIntegralAuxG z - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + 1)! / z ^ (2 * m + 2))‖ ≤
      (2 * n + 1)! / ‖z‖ ^ (2 * n + 2) / |Real.sin (2 * arg z)| :=
  norm_sub_sum_le_div_abs_sin (j := 1) (fun _ hz _ => sinIntegralAuxG_eq_auxLaplace hz) hz h n

/-- **The sign of the remainder of the expansion of `f` on the positive axis** (DLMF §6.12(ii)):
for `x > 0` the remainder lies between `0` and the first neglected term
`(−1)ⁿ (2n)!/x^{2n+1}`, so the partial sums are alternately upper and lower bounds for `f(x)`. -/
theorem sinIntegralAuxF_ofReal_re_sub_sum_mem_uIcc {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (sinIntegralAuxF x).re - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m)! / x ^ (2 * m + 1)) ∈
      uIcc 0 ((-1) ^ n * ((2 * n)! / x ^ (2 * n + 1))) :=
  re_sub_sum_mem_uIcc (j := 0) (fun _ hz _ => sinIntegralAuxF_eq_auxLaplace hz) hx n

/-- **The sign of the remainder of the expansion of `g` on the positive axis** (DLMF §6.12(ii)):
for `x > 0` the remainder lies between `0` and the first neglected term
`(−1)ⁿ (2n+1)!/x^{2n+2}`, so the partial sums are alternately upper and lower bounds for
`g(x)`. -/
theorem sinIntegralAuxG_ofReal_re_sub_sum_mem_uIcc {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (sinIntegralAuxG x).re - ∑ m ∈ Finset.range n, (-1) ^ m * ((2 * m + 1)! / x ^ (2 * m + 2)) ∈
      uIcc 0 ((-1) ^ n * ((2 * n + 1)! / x ^ (2 * n + 2))) :=
  re_sub_sum_mem_uIcc (j := 1) (fun _ hz _ => sinIntegralAuxG_eq_auxLaplace hz) hx n

/-- **DLMF 6.12.3**: `f(z) ∼ ∑ (−1)^m (2m)!/z^{2m+1}` as `z → ∞` in `|ph z| ≤ π − δ`. -/
theorem hasAsymptoticExpansion_sinIntegralAuxF {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun m z => (z ^ (2 * m + 1))⁻¹) (fun m => (-1) ^ m * ((2 * m)! : ℂ)) sinIntegralAuxF :=
  hasAsymptoticExpansion_of_eq_auxLaplace (j := 0)
    (fun _ hz _ => sinIntegralAuxF_eq_auxLaplace hz) hδ

/-- **DLMF 6.12.4**: `g(z) ∼ ∑ (−1)^m (2m+1)!/z^{2m+2}` as `z → ∞` in `|ph z| ≤ π − δ`. -/
theorem hasAsymptoticExpansion_sinIntegralAuxG {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ})
      (fun m z => (z ^ (2 * m + 2))⁻¹) (fun m => (-1) ^ m * ((2 * m + 1)! : ℂ))
      sinIntegralAuxG :=
  hasAsymptoticExpansion_of_eq_auxLaplace (j := 1)
    (fun _ hz _ => sinIntegralAuxG_eq_auxLaplace hz) hδ

end TauCeti
