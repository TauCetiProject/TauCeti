/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralSwap
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.HalfLine
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Primitives, Laplace and Mellin transforms of the Kummer and Tricomi functions

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` for Olver's regularized Kummer function
and `U(a, b, z) = Complex.kummerU a b z` for Tricomi's function. This file proves the primitives
of DLMF §13.10(i) and Laplace and Mellin transforms from DLMF §13.10(ii)–(v), with principal
powers throughout.

## Main results

* `Complex.hasDerivAt_regularizedHGFun_sub_one_div`, `Complex.hasDerivAt_neg_kummerU_sub_one_div`:
  for `a ≠ 1`, `𝐌(a - 1, b - 1, ·)/(a - 1)` and `-U(a - 1, b - 1, ·)/(a - 1)` are primitives of
  `𝐌(a, b, ·)` and, on the slit plane, of `U(a, b, ·)` (DLMF 13.10.1, 13.10.2).
* `Complex.integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun`,
  `Complex.hasSum_integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun`: termwise integration of
  `∫₀^∞ t^{b-1} e^{-zt} 𝐌(a, c, k t) dt` into the series of `Γ(b) z^{-b} 𝐅(a, b; c; k / z)`,
  under the convergence of a majorant series.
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
* `Complex.integrableOn_cpow_mul_exp_neg_mul_mul_kummerU`,
  `Complex.integral_cpow_mul_exp_neg_mul_mul_kummerU`: the Laplace transform
  `∫₀^∞ t^{b-1} e^{-zt} U(a, c, t) dt = Γ(b) Γ(b - c + 1) z^{-b} 𝐅(a, b; a + b - c + 1; 1 - z⁻¹)`
  for `Re b > max(Re c - 1, 0)`, `Re z > 0` and every `a` (DLMF 13.10.7).
* `Complex.integral_cpow_mul_kummerU`: the Mellin transform
  `∫₀^∞ t^{s-1} U(a, b, t) dt = Γ(s) Γ(a - s) Γ(s - b + 1) / (Γ(a) Γ(a - b + 1))` for
  `max(Re b - 1, 0) < Re s < Re a` (DLMF 13.10.11).

## Implementation notes

The Laplace transforms of `𝐌` integrate its series term by term against the Gamma integral with
complex rate; the absolute convergence needed for the interchange is that of a Gauss series with
the real parameter `Re b`, on the open unit disk for 13.10.4 and at `1` for 13.10.5, where Gauss's
summation theorem evaluates the sum. Kummer's transformation `𝐌(a, b, -t) = e^{-t} 𝐌(b - a, b, t)`
turns 13.10.10 into 13.10.5.

For `Re a > 0`, the Laplace integral of `U` (DLMF 13.4.4) and Fubini's theorem
(`Complex.integral_integral_cpow_mul_exp_neg_mul_mul`) reduce the transforms of `U` to integrals
over the half-line: a Beta integral for 13.10.11, and Euler's integral (DLMF 15.6.2_5) for
`𝐅(b, a; a + b - c + 1; 1 - z⁻¹)` for 13.10.7. Tricomi's contiguous relation DLMF 13.3.10 and the
shift relation DLMF 15.5.15 of `𝐅` then remove the condition `Re a > 0` from 13.10.7, in the form
`Γ(b) Γ(b - c + 1) 𝐅(b, b - c + 1; a + b - c + 1; 1 - z)` that Pfaff's transformation relates to
DLMF's.

## References

* NIST Digital Library of Mathematical Functions, §13.10, <https://dlmf.nist.gov/13.10>.
* W. Magnus, F. Oberhettinger, R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §6.1.2, pp. 266–267, and §6.6.1, pp. 278–282.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, Exercise 7.12, p. 191 (DLMF 13.10.4).
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §4.2,
  p. 192 (DLMF 13.10.10).

The statements and the proof strategies are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Confluent/Integrals/Laplace.lean` and
`DLMF/Confluent/TricomiLaplace.lean`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

/-! ### Primitives -/

/-- **A primitive of `𝐌`** (DLMF 13.10.1): for `a ≠ 1`, the function `𝐌(a - 1, b - 1, ·)/(a - 1)`
has derivative `𝐌(a, b, z)` at every `z`, for every `b`. -/
theorem hasDerivAt_regularizedHGFun_sub_one_div {a : ℂ} (ha : a ≠ 1) (b z : ℂ) :
    HasDerivAt (fun w => regularizedHGFun {a - 1} {b - 1} w / (a - 1))
      (regularizedHGFun {a} {b} z) z := by
  have h := (hasDerivAt_regularizedHGFun_singleton (a - 1) (b - 1) z).div_const (a - 1)
  rwa [sub_add_cancel, sub_add_cancel, mul_div_cancel_left₀ _ (sub_ne_zero.2 ha)] at h

/-- **A primitive of `U`** (DLMF 13.10.2): for `a ≠ 1`, the function `-U(a - 1, b - 1, ·)/(a - 1)`
has derivative `U(a, b, z)` at every `z` in the slit plane, for every `b`. -/
theorem hasDerivAt_neg_kummerU_sub_one_div {a : ℂ} (ha : a ≠ 1) (b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => -kummerU (a - 1) (b - 1) w / (a - 1)) (kummerU a b z) z := by
  have h := (hasDerivAt_kummerU (a - 1) (b - 1) hz).neg.div_const (a - 1)
  rwa [sub_add_cancel, sub_add_cancel, neg_mul, neg_neg,
    mul_div_cancel_left₀ _ (sub_ne_zero.2 ha)] at h

/-! ### Laplace transforms of `𝐌` -/

/-- Absolute convergence of the Laplace transform of `𝐌` under the Gauss majorant condition.
The proof also gives the transform. -/
private theorem laplace_regularizedHGFun {a b c k z : ℂ}
    (hb : 0 < b.re) (hz : 0 < z.re)
    (hs : Summable fun n : ℕ => ‖(regularizedGaussHGFunSeries a b.re c).coeff n * (k / z.re) ^ n‖) :
    IntegrableOn (fun t : ℝ =>
      (t : ℂ) ^ (b - 1) * exp (-(z * t)) * regularizedHGFun {a} {c} (k * t)) (Ioi 0) ∧
    HasSum (fun n : ℕ => Gamma b * z ^ (-b) * ((regularizedGaussHGFunSeries a b c).coeff n *
        (k / z) ^ n))
      (∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (b - 1) * exp (-(z * t)) * regularizedHGFun {a} {c} (k * t)) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hbn (n : ℕ) : 0 < (b + n).re := by simp only [add_re, natCast_re]; positivity
  -- the coefficients of `𝐅(a, x; c; ·)` are `(x)ₙ` times those of `𝐌(a, c, ·)`
  have hcoeff (x : ℂ) (n : ℕ) : (regularizedGaussHGFunSeries a x c).coeff n =
      (ascPochhammer ℂ n).eval x * regularizedHGFunCoeff {a} {c} n := by
    simp only [regularizedGaussHGFunSeries, regularizedHGFunSeries_coeff, regularizedHGFunCoeff,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
      Multiset.prod_singleton]
    ring
  set F : ℕ → ℝ → ℂ := fun n t =>
    regularizedHGFunCoeff {a} {c} n * k ^ n * ((t : ℂ) ^ (b + n - 1) * exp (-(z * t))) with hF
  have hint (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 0)) :=
    (integrableOn_cpow_mul_exp_neg_mul_Ioi (hbn n) hz).const_mul _
  -- the integral of `‖F n‖` is the `n`-th majorant term times `Γ(Re b) (Re z)^{-Re b}`
  have hnorm (n : ℕ) : ∫ t in Ioi (0 : ℝ), ‖F n t‖ = Real.Gamma b.re * (1 / z.re) ^ b.re *
      ‖(regularizedGaussHGFunSeries a b.re c).coeff n * (k / z.re) ^ n‖ := by
    simp only [hF, norm_mul (_ * _) (_ * _)]
    rw [integral_const_mul, TauCeti.integral_norm_cpow_mul_exp_neg_mul_Ioi (hbn n) hz, add_re,
      natCast_re, Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul
        (fun m => by linarith [m.cast_nonneg (α := ℝ)]), hcoeff, Real.rpow_add (one_div_pos.2 hz),
      Real.rpow_natCast]
    simp only [norm_mul, norm_pow, ← ascPochhammer_eval_ofReal, norm_real,
      Real.norm_of_nonneg (ascPochhammer_pos n b.re hb).le, norm_div, Real.norm_of_nonneg hz.le,
      div_pow]
    ring
  have hsum : Summable fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp only [hnorm]
    exact hs.mul_left _
  have hval (n : ℕ) : ∫ t in Ioi (0 : ℝ), F n t =
      Gamma b * z ^ (-b) * ((regularizedGaussHGFunSeries a b c).coeff n * (k / z) ^ n) := by
    rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (hbn n) hz,
      Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hb),
      hcoeff, neg_add, cpow_add _ _ hz0, cpow_neg z (n : ℂ),
      cpow_natCast, div_pow]
    field_simp
  have hpt : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n => F n t)
      ((t : ℂ) ^ (b - 1) * exp (-(z * t)) * regularizedHGFun {a} {c} (k * t)) := by
    intro t (ht : 0 < t)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    refine ((hasSum_regularizedHGFun (by simp) (k * t)).mul_left
      ((t : ℂ) ^ (b - 1) * exp (-(z * t)))).congr_fun fun n => ?_
    simp only [hF]
    rw [show b + n - 1 = b - 1 + n by ring, cpow_add _ _ ht0, cpow_natCast, mul_pow]
    ring
  refine ⟨TauCeti.integrable_of_hasSum_of_summable_integral_norm hint hsum
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hpt)), ?_⟩
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hpt t ht).tsum_eq)] at h
  simpa only [hval] using h

/-- Absolute convergence of the Laplace transform of `𝐌` under the Gauss majorant condition. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun {a b c k z : ℂ}
    (hb : 0 < b.re) (hz : 0 < z.re)
    (hs : Summable fun n : ℕ => ‖(regularizedGaussHGFunSeries a b.re c).coeff n * (k / z.re) ^ n‖) :
    IntegrableOn (fun t : ℝ =>
      (t : ℂ) ^ (b - 1) * exp (-(z * t)) * regularizedHGFun {a} {c} (k * t)) (Ioi 0) :=
  (laplace_regularizedHGFun hb hz hs).1

/-- **The Laplace transform of `𝐌` as a Gauss series.** For `Re b > 0` and `Re z > 0`, if the
majorant series `∑ ‖𝐅ₙ(a, Re b; c) (k / Re z)ⁿ‖` converges, where `𝐅ₙ(a, x; c)` are the
coefficients of `𝐅(a, x; c; ·)`, then `∫₀^∞ t^{b-1} e^{-zt} 𝐌(a, c, k t) dt` is the sum of
`Γ(b) z^{-b} 𝐅ₙ(a, b; c) (k / z)ⁿ`. -/
theorem hasSum_integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun {a b c k z : ℂ}
    (hb : 0 < b.re) (hz : 0 < z.re)
    (hs : Summable fun n : ℕ => ‖(regularizedGaussHGFunSeries a b.re c).coeff n * (k / z.re) ^ n‖) :
    HasSum (fun n : ℕ => Gamma b * z ^ (-b) * ((regularizedGaussHGFunSeries a b c).coeff n *
        (k / z) ^ n))
      (∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (b - 1) * exp (-(z * t)) * regularizedHGFun {a} {c} (k * t)) :=
  (laplace_regularizedHGFun hb hz hs).2

/-- **The Laplace transform of `𝐌`** (DLMF 13.10.4): for `Re b > 0` and `Re z > 1`,
`∫₀^∞ t^{b-1} e^{-zt} 𝐌(a, b, t) dt = z^{-b} (1 - z⁻¹)^{-a}`, for every `a`. -/
theorem integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_self (a : ℂ) {b z : ℂ}
    (hb : 0 < b.re) (hz : 1 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * exp (-(z * t)) * regularizedHGFun {a} {b} t =
      z ^ (-b) * (1 - z⁻¹) ^ (-a) := by
  have hz0 : 0 < z.re := zero_lt_one.trans hz
  have hlt : ‖(1 : ℂ) / z.re‖ < 1 := by
    rw [norm_div, norm_one, norm_real, Real.norm_of_nonneg hz0.le, div_lt_one hz0]
    exact hz
  have hz1 : ‖(1 : ℂ) / z‖ < 1 := by
    rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 fun h => by simp [h] at hz0)]
    exact hz.trans_le (re_le_norm z)
  have h := hasSum_integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun (a := a) (c := b) hb hz0
    (summable_norm_regularizedGaussHGFun a b.re b hlt)
  simp only [one_mul] at h
  rw [← h.tsum_eq, tsum_mul_left, ← regularizedGaussHGFun_eq_tsum_coeff_mul_pow,
    regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma a b hz1, one_div]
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
  have h := laplace_regularizedHGFun (a := a) (c := c) (k := 1)
    (z := 1) hb (by simp) (by
      simpa using summable_norm_coeff_regularizedGaussHGFunSeries_mul_pow_of_re_pos (a := a)
        (b := b.re) (c := c) (z := 1) (by simp) (by simpa using hbc))
  simp only [one_mul, one_cpow, div_one, one_pow, mul_one] at h
  obtain ⟨hi, h⟩ := h
  refine ⟨hi, ?_⟩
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

/-! ### Laplace and Mellin transforms of `U` -/

/-- The norm of the weight of the Laplace integral of `U(a, c, ·)` at `u > 0`. -/
private theorem norm_kummerU_weight (a c : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖(Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (c - a - 1))‖ =
      ‖(Gamma a)⁻¹‖ * (u ^ (a.re - 1) * (1 + u) ^ (c.re - a.re - 1)) := by
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, ← ofReal_one, ← ofReal_add,
    norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

/-- For `Re a > 0` and `t > 0`, the Laplace integral of `U(a, c, t)` (DLMF 13.4.4) puts the
weighted integrand `t^{s-1} e^{-zt} U(a, c, t)` in the form of a double integral. -/
private theorem cpow_mul_exp_neg_mul_mul_kummerU_eq_integral {a : ℂ} (ha : 0 < a.re) (c s z : ℂ)
    {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (s - 1) * exp (-(z * t)) * kummerU a c t = ∫ u in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * exp (-((z + u) * t)) *
        ((Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (c - a - 1))) := by
  rw [kummerU_eq_integral ha (by simpa using ht), ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [show -((z + u) * t) = -(z * t) + -((t : ℂ) * u) by ring, exp_add]
  ring

/-- For `Re a > 0`, Fubini's theorem turns the Laplace transform of `U(a, c, ·)` into the single
integral `Γ(b) ∫₀^∞ (z + u)^{-b} Γ(a)⁻¹ u^{a-1} (1 + u)^{c-a-1} du`, and the weighted integrand
is integrable. -/
private theorem laplace_kummerU_eq_integral_of_re_pos {a b c z : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hbc : (c - 1).re < b.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (b - 1) * exp (-(z * t)) * kummerU a c t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * exp (-(z * t)) * kummerU a c t =
        Gamma b * ∫ u in Ioi (0 : ℝ),
          (z + u) ^ (-b) * ((Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (c - a - 1))) := by
  have hbc' : 0 < b.re - c.re + 1 := by simp only [sub_re, one_re] at hbc; linarith
  -- `(Re z + u)^{-Re b} ≤ m^{-Re b} (1 + u)^{-Re b}` with `m = min (Re z) 1`
  have hgi : IntegrableOn (fun u : ℝ => (z.re + u) ^ (-b.re) *
      ‖(Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (c - a - 1))‖) (Ioi 0) := by
    have hm : 0 < min z.re 1 := lt_min hz one_pos
    refine Integrable.mono' (((TauCeti.integrableOn_rpow_mul_one_add_rpow ha hbc').const_mul
      (min z.re 1 ^ (-b.re) * ‖(Gamma a)⁻¹‖))) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hle : (z.re + u) ^ (-b.re) ≤ (min z.re 1 * (1 + u)) ^ (-b.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by nlinarith [min_le_left z.re 1, min_le_right z.re 1]) (by linarith)
    rw [Real.mul_rpow hm.le (by positivity)] at hle
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity), norm_kummerU_weight a c hu,
      show -(a.re + (b.re - c.re + 1)) = (c.re - a.re - 1) + -b.re by ring,
      Real.rpow_add (by positivity)]
    calc (z.re + u) ^ (-b.re) * (‖(Gamma a)⁻¹‖ * (u ^ (a.re - 1) * (1 + u) ^ (c.re - a.re - 1)))
        ≤ min z.re 1 ^ (-b.re) * (1 + u) ^ (-b.re) *
          (‖(Gamma a)⁻¹‖ * (u ^ (a.re - 1) * (1 + u) ^ (c.re - a.re - 1))) := by gcongr
      _ = _ := by ring
  obtain ⟨hint, hval⟩ := integral_integral_cpow_mul_exp_neg_mul_mul hb hz.le hgi
  have hpt := fun t (ht : t ∈ Ioi (0 : ℝ)) =>
    cpow_mul_exp_neg_mul_mul_kummerU_eq_integral ha c b z ht
  refine ⟨hint.congr_fun (fun t ht => (hpt t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hval]

/-- Euler's integral over the half-line evaluates the single integral of
`laplace_kummerU_eq_integral_of_re_pos`: for `Re a > 0`, `Re(b - c + 1) > 0` and `Re z > 0`,
`∫₀^∞ (z + u)^{-b} Γ(a)⁻¹ u^{a-1} (1 + u)^{c-a-1} du` equals
`Γ(b - c + 1) 𝐅(b, b - c + 1; a + b - c + 1; 1 - z)`. -/
private theorem integral_cpow_neg_mul_kummerU_weight {a b c z : ℂ} (ha : 0 < a.re)
    (hbc : (c - 1).re < b.re) (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ),
        (z + u) ^ (-b) * ((Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (c - a - 1))) =
      Gamma (b - c + 1) * regularizedGaussHypergeometric b (b - c + 1) (a + b - c + 1) (1 - z) := by
  have hz' : z ∈ slitPlane := Or.inl hz
  have hz0 := slitPlane_ne_zero hz'
  have hzi : 0 < z⁻¹.re := by rw [inv_re]; exact div_pos hz (normSq_pos.2 hz0)
  -- Euler's integral for `𝐅(b, a; a + b - c + 1; 1 - z⁻¹)`, then Pfaff's transformation
  have hE := regularizedGaussHypergeometric_eq_eulerIntegral (a := b) (b := a)
    (c := a + b - c + 1) (z := 1 - z⁻¹) (by rwa [sub_sub_cancel, inv_mem_slitPlane_iff]) ha
    (by simp only [sub_re, add_re, one_re] at hbc ⊢; linarith)
  rw [eulerIntegral_eq_integral_Ioi, ← regularizedGaussHypergeometric_comm,
    regularizedGaussHypergeometric_one_sub_inv,
    show a + b - c + 1 - a = b - c + 1 by ring] at hE
  have hG := Gamma_ne_zero_of_re_pos (show 0 < (b - c + 1).re by
    simp only [sub_re, add_re, one_re] at hbc ⊢; linarith)
  have hzb : z ^ b ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hz0)
  have hE' : regularizedGaussHypergeometric b (b - c + 1) (a + b - c + 1) (1 - z) =
      (z ^ b)⁻¹ * ((Gamma a * Gamma (b - c + 1))⁻¹ *
        ∫ v in Ioi (0 : ℝ), hypergeometricLoopInfinityRay b a (a + b - c + 1) (1 - z⁻¹) v) := by
    rw [← hE, inv_mul_cancel_left₀ hzb]
  have hpt : ∀ u ∈ Ioi (0 : ℝ), (z + u) ^ (-b) *
      ((Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (c - a - 1))) = (Gamma a)⁻¹ *
        (z ^ b)⁻¹ * hypergeometricLoopInfinityRay b a (a + b - c + 1) (1 - z⁻¹) u := by
    intro u (hu : 0 < u)
    have hw : 0 < (1 + z⁻¹ * u).re := by
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; positivity
    have hzu : (z + u) ^ (-b) = z ^ (-b) * (1 + z⁻¹ * u) ^ (-b) := by
      rw [← TauCeti.mul_cpow_of_re_pos hz hw, mul_add, mul_one, mul_inv_cancel_left₀ hz0]
    rw [hypergeometricLoopInfinityRay_def, hzu, cpow_neg z b,
      show (1 : ℂ) + u - (1 - z⁻¹) * u = 1 + z⁻¹ * u by ring,
      show b - (a + b - c + 1) = c - a - 1 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hE']
  field_simp

/-- The Laplace transform of `U` in the Pfaff-transformed form, with the integrability of its
integrand. Tricomi's contiguous relation DLMF 13.3.10 and the shift DLMF 15.5.15 of `𝐅` lower `a`
from the case `Re a > 0`. -/
private theorem laplace_kummerU {a b c z : ℂ} (hb : 0 < b.re) (hbc : (c - 1).re < b.re)
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (b - 1) * exp (-(z * t)) * kummerU a c t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * exp (-(z * t)) * kummerU a c t =
        Gamma b * Gamma (b - c + 1) *
          regularizedGaussHypergeometric b (b - c + 1) (a + b - c + 1) (1 - z) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-a.re)
  induction N generalizing a b c with
  | zero =>
    obtain ⟨hi, hv⟩ := laplace_kummerU_eq_integral_of_re_pos (by simpa using hN) hb hbc hz
    rw [hv, integral_cpow_neg_mul_kummerU_weight (by simpa using hN) hbc hz, mul_assoc]
    exact ⟨hi, rfl⟩
  | succ N ih =>
    obtain ⟨hi₁, hv₁⟩ := ih (a := a + 1) (b := b + 1) (c := c + 1)
      (by simp only [add_re, one_re]; linarith)
      (by simp only [add_re, sub_re, one_re] at hbc ⊢; linarith)
      (by simp only [add_re, one_re, Nat.cast_succ] at hN ⊢; linarith)
    obtain ⟨hi₂, hv₂⟩ := ih (a := a + 1) (b := b) (c := c) hb hbc
      (by simp only [add_re, one_re, Nat.cast_succ] at hN ⊢; linarith)
    -- `U(a, c, t) = t U(a + 1, c + 1, t) + (a + 1 - c) U(a + 1, c, t)` (DLMF 13.3.10)
    have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * exp (-(z * t)) * kummerU a c t =
        (t : ℂ) ^ (b + 1 - 1) * exp (-(z * t)) * kummerU (a + 1) (c + 1) t +
          (a + 1 - c) * ((t : ℂ) ^ (b - 1) * exp (-(z * t)) * kummerU (a + 1) c t) := by
      intro t (ht : 0 < t)
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
      have hU := kummerU_contiguous_upper_sub_one_lower_add_one (a + 1) c ht0
      rw [add_sub_cancel_right] at hU
      rw [show b + 1 - 1 = b - 1 + 1 by ring, cpow_add _ _ ht0, cpow_one]
      linear_combination ((t : ℂ) ^ (b - 1) * exp (-(z * t))) * hU
    refine ⟨(hi₁.add (hi₂.const_mul (a + 1 - c))).congr_fun (fun t ht => (hpt t ht).symm)
      measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hi₁ (hi₂.const_mul _),
      integral_const_mul, hv₁, hv₂, show b + 1 - (c + 1) + 1 = b - c + 1 by ring,
      show a + 1 + (b + 1) - (c + 1) + 1 = a + b - c + 1 + 1 by ring,
      show a + 1 + b - c + 1 = a + b - c + 1 + 1 by ring,
      regularizedGaussHypergeometric_shift_c b (b - c + 1) (a + b - c + 1) (1 - z),
      Gamma_add_one b (ne_zero_of_re_pos hb)]
    ring

/-- The weighted integrand `t^{b-1} e^{-zt} U(a, c, t)` of the Laplace transform of `U` is
integrable on `(0, ∞)` for `Re b > max(Re c - 1, 0)` and `Re z > 0`, for every `a`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_kummerU (a : ℂ) {b c z : ℂ} (hb : 0 < b.re)
    (hbc : (c - 1).re < b.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (b - 1) * exp (-(z * t)) * kummerU a c t) (Ioi 0) :=
  (laplace_kummerU hb hbc hz).1

/-- **The Laplace transform of `U`** (DLMF 13.10.7): for `Re b > max(Re c - 1, 0)` and
`Re z > 0`,
`∫₀^∞ t^{b-1} e^{-zt} U(a, c, t) dt = Γ(b) Γ(b - c + 1) z^{-b} 𝐅(a, b; a + b - c + 1; 1 - z⁻¹)`,
for every `a`. -/
theorem integral_cpow_mul_exp_neg_mul_mul_kummerU (a : ℂ) {b c z : ℂ} (hb : 0 < b.re)
    (hbc : (c - 1).re < b.re) (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * exp (-(z * t)) * kummerU a c t =
      Gamma b * Gamma (b - c + 1) * z ^ (-b) *
        regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z⁻¹) := by
  have hz' : z ∈ slitPlane := Or.inl hz
  rw [(laplace_kummerU hb hbc hz).2,
    regularizedGaussHypergeometric_one_sub_inv, show a + b - c + 1 - a = b - c + 1 by ring,
    cpow_neg, mul_assoc (Gamma b * Gamma (b - c + 1)), inv_mul_cancel_left₀
      (cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero hz')))]

/-- **The Mellin transform of `U`** (DLMF 13.10.11): for `max(Re b - 1, 0) < Re s < Re a`,
`∫₀^∞ t^{s-1} U(a, b, t) dt = Γ(s) Γ(a - s) Γ(s - b + 1) / (Γ(a) Γ(a - b + 1))`. -/
theorem integral_cpow_mul_kummerU {a b s : ℂ} (hs : 0 < s.re) (hbs : (b - 1).re < s.re)
    (hsa : s.re < a.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * kummerU a b t =
      Gamma s * Gamma (a - s) * Gamma (s - b + 1) * (Gamma a)⁻¹ * (Gamma (a - b + 1))⁻¹ := by
  have ha : 0 < a.re := hs.trans hsa
  have has : 0 < (a - s).re := by simpa using hsa
  have hsb : 0 < (s - b + 1).re := by simp only [sub_re, add_re, one_re] at hbs ⊢; linarith
  set g : ℝ → ℂ := fun u => (Gamma a)⁻¹ * ((u : ℂ) ^ (a - 1) * (1 + (u : ℂ)) ^ (b - a - 1))
    with hg
  have hgi : IntegrableOn (fun u : ℝ => ((0 : ℂ).re + u) ^ (-s.re) * ‖g u‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_one_add_rpow has hsb).const_mul
      ‖(Gamma a)⁻¹‖) (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
    rw [zero_re, zero_add, hg, norm_kummerU_weight a b hu, show (a - s).re - 1 = -s.re + (a.re - 1)
      by simp; ring, Real.rpow_add hu, show -((a - s).re + (s - b + 1).re) = b.re - a.re - 1 by
      simp; ring]
    ring
  obtain ⟨-, hval⟩ := integral_integral_cpow_mul_exp_neg_mul_mul hs le_rfl hgi
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * kummerU a b t = ∫ u in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * exp (-((0 + u) * t)) * g u := fun t ht => by
    simpa using cpow_mul_exp_neg_mul_mul_kummerU_eq_integral ha b s 0 ht
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hval]
  have hpt' : ∀ u ∈ Ioi (0 : ℝ), (0 + (u : ℂ)) ^ (-s) * g u = (Gamma a)⁻¹ *
      ((u : ℂ) ^ (a - s - 1) * ((1 + u : ℝ) : ℂ) ^ (-(a - s + (s - b + 1)))) := by
    intro u (hu : 0 < u)
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
    rw [zero_add, hg, show a - s - 1 = -s + (a - 1) by ring, cpow_add _ _ hu0, ofReal_add,
      ofReal_one, show -(a - s + (s - b + 1)) = b - a - 1 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt', integral_const_mul,
    integral_cpow_mul_add_cpow has hsb one_pos, show a - s + (s - b + 1) = a - b + 1 by ring,
    ofReal_one, one_cpow]
  ring

end Complex
