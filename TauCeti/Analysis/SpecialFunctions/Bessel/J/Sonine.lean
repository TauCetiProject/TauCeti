/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries

/-!
# Sonine's first finite integral

For complex orders with `Re μ > −1` and `Re a > −1`, Sonine's first finite integral is

`∫₀¹ J_μ(z t) t^{μ+1} (1 − t²)^a dt = 2^a Γ(a + 1) z^{−a−1} J_{μ+a+1}(z)`

for `z ≠ 0`, with principal powers. The substitution `t = sin θ` turns it into the trigonometric
form `∫₀^{π/2} J_μ(z sin θ) sin^{μ+1} θ cos^{2a+1} θ dθ` of DLMF 10.22.19.

In terms of the normalized Bessel function `𝔧_μ(z) = Γ(μ + 1) (z/2)^{−μ} J_μ(z)`, which is entire
in `z`, it reads

`∫₀¹ (1 − t²)^a t^{2μ+1} 𝔧_μ(z t) dt = Γ(μ + 1) Γ(a + 1) / (2 Γ(μ + a + 2)) 𝔧_{μ+a+1}(z)`

for every complex `z`. This form is proved first, by integrating the power series of `𝔧_μ` term by
term: the terms are the Beta integrals `∫₀¹ (1 − t²)^a t^{2μ+1+2k} dt`, and the factors
`Γ(μ + 1 + k)` they produce cancel those of the series of `𝔧_μ`, leaving the series of
`𝔧_{μ+a+1}`.

The integral raises the order of a Bessel function by `a + 1`. With `μ = n/2 − 1` it computes the
Fourier transform of the Bochner–Riesz function `(1 − ‖x‖²)₊^a` on an `n`-dimensional space, the
radial transform of which is a Hankel transform of order `n/2 − 1`.

## Main results

* `TauCeti.integral_one_sub_sq_cpow_mul_cpow_mul_besselJNormalized`: the normalized form.
* `Complex.integral_besselJ_mul_cpow_mul_one_sub_sq_cpow`: Sonine's first finite integral.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 4.11.1, (4.11.9)–(4.11.10), p. 217.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, Chapter XVII, Miscellaneous Example 23, p. 382.
* NIST *Digital Library of Mathematical Functions*, 10.22.19, <https://dlmf.nist.gov/10.22.E19>.
-/

public section

noncomputable section

open Complex Set
open scoped Nat Interval

namespace TauCeti

/-- **Sonine's first finite integral, normalized form.** For `Re μ > −1`, `Re a > −1` and every
complex `z`,
`∫₀¹ (1 − t²)^a t^{2μ+1} 𝔧_μ(z t) dt = Γ(μ + 1) Γ(a + 1) / (2 Γ(μ + a + 2)) 𝔧_{μ+a+1}(z)`,
where `𝔧_ν` is the normalized Bessel function `TauCeti.besselJNormalized`. -/
theorem integral_one_sub_sq_cpow_mul_cpow_mul_besselJNormalized {μ a : ℂ} (hμ : -1 < μ.re)
    (ha : -1 < a.re) (z : ℂ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ a * (t : ℂ) ^ (2 * μ + 1) *
        besselJNormalized μ (z * t) =
      Gamma (μ + 1) * Gamma (a + 1) / (2 * Gamma (μ + a + 2)) *
        besselJNormalized (μ + a + 1) z := by
  have hw : -1 < (2 * μ + 1).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
    linarith
  -- the series of `𝔧_μ(z t)` in powers of `t²`, integrated term by term against the weight
  have hser : ∀ t ∈ uIcc (0 : ℝ) 1, HasSum (fun k : ℕ ↦
      Gamma (μ + 1) / (k ! * Gamma (μ + 1 + k)) * (-(z / 2) ^ 2) ^ k * ((id t : ℝ) : ℂ) ^ (2 * k))
      (besselJNormalized μ (z * t)) := fun t _ ↦
    (hasSum_besselJNormalized μ (z * t)).congr_fun fun k ↦ by
      rw [id, pow_mul, mul_assoc, ← mul_pow]
      congr 2
      ring
  have hsum := (intervalIntegrable_one_sub_sq_cpow_mul_cpow ha hw).hasSum_integral_pow_mul
    continuousOn_id (fun k ↦ 2 * k) hser
  refine hsum.unique (((hasSum_besselJNormalized (μ + a + 1) z).mul_left _).congr_fun fun k ↦ ?_)
  -- each term is a Beta integral, whose `Γ(μ + 1 + k)` cancels that of the coefficient
  have hmom : ∫ t in (0 : ℝ)..1, ((id t : ℝ) : ℂ) ^ (2 * k) *
      ((1 - (t : ℂ) ^ 2) ^ a * (t : ℂ) ^ (2 * μ + 1)) =
      Gamma (μ + 1 + k) * Gamma (a + 1) / (2 * Gamma (μ + a + 2 + k)) := by
    have hwk : -1 < (2 * μ + 1 + 2 * k).re := by
      simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re, natCast_re,
        natCast_im, mul_zero]
      linarith [k.cast_nonneg (α := ℝ)]
    rw [show μ + a + 2 + k = (2 * μ + 1 + 2 * k + 1) / 2 + (a + 1) by ring,
      show μ + 1 + k = (2 * μ + 1 + 2 * k + 1) / 2 by ring,
      ← integral_one_sub_sq_cpow_mul_cpow ha hwk]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    rw [id, show 2 * μ + 1 + 2 * k = 2 * μ + 1 + ((2 * k : ℕ) : ℂ) by push_cast; ring,
      cpow_add (2 * μ + 1) _ ht0, cpow_natCast]
    ring
  have hΓk : Gamma (μ + 1 + k) ≠ 0 := Gamma_ne_zero_of_re_pos <| by
    simp only [add_re, one_re, natCast_re]
    linarith [k.cast_nonneg (α := ℝ)]
  have hΓ : Gamma (μ + a + 2) ≠ 0 := Gamma_ne_zero_of_re_pos <| by
    simp only [add_re, re_ofNat]
    linarith
  rw [hmom, show μ + a + 1 + 1 = μ + a + 2 by ring]
  field_simp

end TauCeti

namespace Complex

/-- **Sonine's first finite integral** (DLMF 10.22.19, in the variable `t = sin θ`). For
`Re μ > −1`, `Re a > −1` and `z ≠ 0`,
`∫₀¹ J_μ(z t) t^{μ+1} (1 − t²)^a dt = 2^a Γ(a + 1) z^{−a−1} J_{μ+a+1}(z)`, with principal
powers. -/
theorem integral_besselJ_mul_cpow_mul_one_sub_sq_cpow {μ a : ℂ} (hμ : -1 < μ.re)
    (ha : -1 < a.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ t in (0 : ℝ)..1, besselJ μ (z * t) * (t : ℂ) ^ (μ + 1) * (1 - (t : ℂ) ^ 2) ^ a =
      2 ^ a * Gamma (a + 1) * z ^ (-a - 1) * besselJ (μ + a + 1) z := by
  have hΓμ : Gamma (μ + 1) ≠ 0 := Gamma_ne_zero_of_re_pos <| by
    simp only [add_re, one_re]
    linarith
  have hΓ : Gamma (μ + a + 1 + 1) ≠ 0 := Gamma_ne_zero_of_re_pos <| by
    simp only [add_re, one_re]
    linarith
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  -- on `(0, 1)`, `J_μ(z t) t^{μ+1} = Γ(μ + 1)⁻¹ (z/2)^μ t^{2μ+1} 𝔧_μ(z t)`
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
      besselJ μ (z * t) * (t : ℂ) ^ (μ + 1) * (1 - (t : ℂ) ^ 2) ^ a =
        (Gamma (μ + 1))⁻¹ * (z / 2) ^ μ * ((1 - (t : ℂ) ^ 2) ^ a * (t : ℂ) ^ (2 * μ + 1) *
          TauCeti.besselJNormalized μ (z * t)) := fun t ht ↦ by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    have hsplit : (z * t / 2) ^ μ = (z / 2) ^ μ * (t : ℂ) ^ μ := by
      rw [mul_div_right_comm, mul_comm, ofReal_mul_cpow ht.1.le, mul_comm]
    have hJ := TauCeti.cpow_mul_besselJNormalized μ (z * t)
    rw [hsplit] at hJ
    rw [show 2 * μ + 1 = μ + (μ + 1) by ring, cpow_add μ (μ + 1) ht0]
    field_simp
    linear_combination (t : ℂ) ^ (μ + 1) * (1 - (t : ℂ) ^ 2) ^ a * hJ.symm
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hcongr,
    intervalIntegral.integral_const_mul,
    TauCeti.integral_one_sub_sq_cpow_mul_cpow_mul_besselJNormalized hμ ha,
    TauCeti.besselJNormalized_eq_mul_besselJ _ hz]
  -- the powers combine to `(z/2)^{−a−1} = 2^{a+1} z^{−a−1}`
  have hpow : (z / 2) ^ μ * (z / 2) ^ (-(μ + a + 1)) = 2 * 2 ^ a * z ^ (-a - 1) := by
    rw [← cpow_add _ _ hz2, show μ + -(μ + a + 1) = -a - 1 by ring,
      ← ofReal_ofNat, TauCeti.div_ofReal_cpow (by norm_num), ofReal_ofNat,
      show -a - 1 = -(a + 1) by ring, cpow_neg (2 : ℂ), cpow_add a 1 two_ne_zero, cpow_one]
    field_simp
  rw [show μ + a + 2 = μ + a + 1 + 1 by ring]
  field_simp
  linear_combination (Gamma (a + 1) * besselJ (μ + a + 1) z) * hpow

end Complex
