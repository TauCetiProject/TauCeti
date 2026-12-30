/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Laplace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Laplace and Mellin transforms of the regularized Kummer function

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z`. We use principal powers throughout.

## Main results

* `Complex.integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_self`:
  `∫₀^∞ t^{b-1} e^{-zt} 𝐌(a, b, t) dt = z^{-b} (1 - z⁻¹)^{-a}` for `Re b > 0`, `Re z > 1`
  (DLMF 13.10.4).
* `Complex.integrableOn_cpow_mul_exp_neg_mul_regularizedHGFun`,
  `Complex.integral_cpow_mul_exp_neg_mul_regularizedHGFun`:
  `∫₀^∞ t^{b-1} e^{-t} 𝐌(a, c, t) dt = Γ(b) Γ(c - a - b) / (Γ(c - a) Γ(c - b))` for
  `0 < Re b < Re(c - a)` (DLMF 13.10.5).
* `Complex.integrableOn_cpow_mul_regularizedHGFun_neg`,
  `Complex.integral_cpow_mul_regularizedHGFun_neg`: the Mellin transform
  `∫₀^∞ t^{s-1} 𝐌(a, b, -t) dt = Γ(s) Γ(a - s) / (Γ(a) Γ(b - s))` for `0 < Re s < Re a`
  (DLMF 13.10.10).

## Implementation notes

The Laplace transforms of `𝐌` integrate its series term by term against the Gamma integral with
complex rate; the absolute convergence needed for the interchange is that of a Gauss series with
the real parameter `Re b`, on the open unit disk for 13.10.4 and at `1` for 13.10.5, where Gauss's
summation theorem evaluates the sum. Kummer's transformation `𝐌(a, b, -t) = e^{-t} 𝐌(b - a, b, t)`
turns 13.10.10 into 13.10.5.

## References

* NIST Digital Library of Mathematical Functions, §13.10, <https://dlmf.nist.gov/13.10>.
* W. Magnus, F. Oberhettinger, R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §6.1.2, pp. 266–267, and §6.6.1, pp. 278–282.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, Exercise 7.12, p. 191 (DLMF 13.10.4).
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §4.2,
  p. 192 (DLMF 13.10.10).

The statements and the proof strategies are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Confluent/Integrals/Laplace.lean`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

/-- The extra upper parameter of the Laplace series gives the second Gauss parameter. -/
private theorem regularizedHGFunCoeff_cons_singleton (a b c : ℂ) (n : ℕ) :
    regularizedHGFunCoeff (b ::ₘ {a}) {c} n = (regularizedGaussHGFunSeries a b c).coeff n := by
  rw [regularizedGaussHGFunSeries_symm, regularizedGaussHGFunSeries, regularizedHGFunSeries_coeff]
  rfl

/-- **The Laplace transform of `𝐌`** (DLMF 13.10.4): for `Re b > 0` and `Re z > 1`,
`∫₀^∞ t^{b-1} e^{-zt} 𝐌(a, b, t) dt = z^{-b} (1 - z⁻¹)^{-a}`, for every `a`. -/
theorem integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_self (a : ℂ) {b z : ℂ}
    (hb : 0 < b.re) (hz : 1 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * exp (-(z * t)) * regularizedHGFun {a} {b} t =
      z ^ (-b) * (1 - z⁻¹) ^ (-a) := by
  have hz0 : 0 < z.re := zero_lt_one.trans hz
  have hz1 : ‖(1 : ℂ) / z‖ < 1 := by
    rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 fun h => by simp [h] at hz0)]
    exact hz.trans_le (re_le_norm z)
  have h := TauCeti.integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi
    (a := {a}) (b := {b}) (z := 1) (by simp) hb hz0 (fun _ => by simpa using hz)
  simp only [one_mul, one_div, ← Multiset.insert_eq_cons, Multiset.pair_comm b a,
    ← regularizedGaussHGFun_eq_regularizedHGFun] at h
  rw [h, regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma a b (by simpa using hz1)]
  field_simp [Gamma_ne_zero_of_re_pos hb]

/-- Absolute convergence of the Laplace transform at rate one in DLMF 13.10.5.
The proof also gives the transform. -/
private theorem laplace_regularizedHGFun_one {a b c : ℂ} (hb : 0 < b.re)
    (hbc : b.re < (c - a).re) :
    IntegrableOn (fun t : ℝ =>
      (t : ℂ) ^ (b - 1) * exp (-(t : ℂ)) * regularizedHGFun {a} {c} t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * exp (-(t : ℂ)) * regularizedHGFun {a} {c} t =
      Gamma b * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  have hre : 0 < (c - a - b).re := by simp only [sub_re] at hbc ⊢; linarith
  have hsum : Summable fun n : ℕ =>
      ‖regularizedHGFunCoeff ((b.re : ℂ) ::ₘ {a}) {c} n * ((1 : ℂ) / (1 : ℂ).re) ^ n‖ := by
    simpa [regularizedHGFunCoeff_cons_singleton] using
      summable_norm_coeff_regularizedGaussHGFunSeries_mul_pow_of_re_pos (a := a)
        (b := b.re) (c := c) (z := 1) (by simp) (by simpa using hbc)
  have hc : ({a} : Multiset ℂ).card ≤ ({c} : Multiset ℂ).card := by simp
  constructor
  · simpa only [one_mul] using
      TauCeti.integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi_of_summable hc hb
        (w := 1) (by simp) hsum
  have h := TauCeti.hasSum_integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi hc hb (w := 1)
    (by simp) hsum
  simp only [one_mul, one_cpow, div_one, one_pow, mul_one,
    regularizedHGFunCoeff_cons_singleton] at h
  rw [h.unique ((hasSum_coeff_regularizedGaussHGFunSeries_one hre).mul_left (Gamma b)),
    mul_div_assoc]

/-- Absolute convergence of the Laplace transform at rate one in DLMF 13.10.5. -/
theorem integrableOn_cpow_mul_exp_neg_mul_regularizedHGFun {a b c : ℂ} (hb : 0 < b.re)
    (hbc : b.re < (c - a).re) :
    IntegrableOn (fun t : ℝ =>
      (t : ℂ) ^ (b - 1) * exp (-(t : ℂ)) * regularizedHGFun {a} {c} t) (Ioi 0) :=
  (laplace_regularizedHGFun_one hb hbc).1

/-- **The Laplace transform of `𝐌` at the rate `1`** (DLMF 13.10.5): for `0 < Re b < Re(c - a)`,
`∫₀^∞ t^{b-1} e^{-t} 𝐌(a, c, t) dt = Γ(b) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`, for every `c`,
including the poles of `Γ`. -/
theorem integral_cpow_mul_exp_neg_mul_regularizedHGFun {a b c : ℂ} (hb : 0 < b.re)
    (hbc : b.re < (c - a).re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * exp (-(t : ℂ)) * regularizedHGFun {a} {c} t =
      Gamma b * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) :=
  (laplace_regularizedHGFun_one hb hbc).2

/-- Absolute convergence of the Mellin transform in DLMF 13.10.10. -/
theorem integrableOn_cpow_mul_regularizedHGFun_neg {a : ℂ} (b : ℂ) {s : ℂ} (hs : 0 < s.re)
    (hsa : s.re < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * regularizedHGFun {a} {b} (-(t : ℂ)))
      (Ioi 0) := by
  refine (integrableOn_cpow_mul_exp_neg_mul_regularizedHGFun (a := b - a) (c := b) hs
    (by simpa using hsa)).congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [regularizedHGFun_singleton_eq_exp_mul a b, neg_neg, ← mul_assoc]

/-- **The Mellin transform of `𝐌(a, b, -t)`** (DLMF 13.10.10): for `0 < Re s < Re a`,
`∫₀^∞ t^{s-1} 𝐌(a, b, -t) dt = Γ(s) Γ(a - s) / (Γ(a) Γ(b - s))`, for every `b`, including the
poles of `Γ`. -/
theorem integral_cpow_mul_regularizedHGFun_neg {a : ℂ} (b : ℂ) {s : ℂ} (hs : 0 < s.re)
    (hsa : s.re < a.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * regularizedHGFun {a} {b} (-(t : ℂ)) =
      Gamma s * Gamma (a - s) * (Gamma a)⁻¹ * (Gamma (b - s))⁻¹ := by
  -- Kummer's transformation turns the integrand into that of DLMF 13.10.5 at `(b - a, s, b)`.
  have h := integral_cpow_mul_exp_neg_mul_regularizedHGFun (a := b - a) (c := b) hs
    (by simpa using hsa)
  rw [sub_sub_cancel, div_eq_mul_inv, mul_inv, ← mul_assoc] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [regularizedHGFun_singleton_eq_exp_mul, neg_neg]
  ring

end Complex
