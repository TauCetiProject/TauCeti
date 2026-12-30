/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Gauss
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Shift
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CoefficientAsymptotics
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The fractional (Beta) integral of the Gauss function on the cut plane

For `0 < Re d < Re c` and `z` in the cut plane `1 − z ∈ slitPlane`, the principal branch of the
regularized Gauss function satisfies (DLMF 15.6.8)

```text
𝐅(a, b; c; z) = Γ(c − d)⁻¹ ∫₀¹ 𝐅(a, b; d; z t) t^{d−1} (1 − t)^{c−d−1} dt,
```

with principal powers. For `t ∈ [0, 1]` the argument `z t` lies in the cut plane when `z` does.
At `z = 1`, on the cut, the integral still converges when also `Re(c − a − b) > 0`, and its value is
Gauss's sum (DLMF 15.4.20):

```text
∫₀¹ 𝐅(a, b; d; t) t^{d−1} (1 − t)^{c−d−1} dt = Γ(c − d) Γ(c − a − b) / (Γ(c − a) Γ(c − b)).
```

## Main results

* `Complex.regularizedGaussHypergeometric_eq_integral_15_6_8`: DLMF 15.6.8.
* `Complex.integral_regularizedGaussHypergeometric_mul_cpow_mul_one_sub_cpow`: the integral at
  `z = 1`.

## Implementation notes

This is Euler's integral for the generalized hypergeometric function
(`Complex.regularizedGeneralizedHypergeometric_eq_eulerIntegral`, DLMF 16.5.2) with the upper
parameter `d` and the lower parameter `c` added to `𝐅({a, b}; {d}; ·)`: the upper `d` then cancels
against the lower `d` up to the factor `Γ(d)⁻¹`
(`TauCeti.regularizedGeneralizedHypergeometric_cons_cons_self`), and `𝐅({a, b}; {c}; ·)` is the
Gauss function (`Complex.regularizedGeneralizedHypergeometric_pair_singleton`).

At `z = 1` the Gauss series is integrated term by term against the Beta weight. The interchange
needs the convergence of `∑ₙ |(a)ₙ (b)ₙ / (n! Γ(d + n))| Γ(Re d + n) / Γ(Re c + n)`, whose terms are
`O(n^{Re(a + b − c) − 1})`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 2.2.4, p. 68.
* NIST Digital Library of Mathematical Functions, equation 15.6.8,
  <https://dlmf.nist.gov/15.6.E8>.

The statement follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/PrincipalBetaTransform.lean`
(`regularizedGaussHypergeometric_eq_beta_integral`); the proof is new.
-/

public section

open MeasureTheory Set TauCeti

namespace Complex

/-- **The fractional integral of the Gauss function** (DLMF 15.6.8): for `0 < Re d < Re c` and
`1 − z ∈ slitPlane`,
`𝐅(a, b; c; z) = Γ(c − d)⁻¹ ∫₀¹ 𝐅(a, b; d; z t) t^{d−1} (1 − t)^{c−d−1} dt`, for all `a`, `b`. -/
theorem regularizedGaussHypergeometric_eq_integral_15_6_8 (a b : ℂ) {c d z : ℂ} (hd : 0 < d.re)
    (hdc : d.re < c.re) (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z = (Gamma (c - d))⁻¹ *
      ∫ t in (0 : ℝ)..1, regularizedGaussHypergeometric a b d (z * t) * (t : ℂ) ^ (d - 1) *
        (1 - (t : ℂ)) ^ (c - d - 1) := by
  -- Euler's integral adds the upper parameter `d` and the lower parameter `c` to `𝐅({a, b}; {d})`
  have he := regularizedGeneralizedHypergeometric_eq_eulerIntegral (a₀ := d) (b₀ := c)
    (a := {a, b}) (b := {d}) (by simp) hd hdc (fun _ => hz)
  rw [show (c ::ₘ {d} : Multiset ℂ) = d ::ₘ {c} from Multiset.cons_swap c d 0,
    regularizedGeneralizedHypergeometric_cons_cons_self, mul_inv, mul_assoc] at he
  simp only [regularizedGeneralizedHypergeometric_pair_singleton] at he
  rw [mul_left_cancel₀ (inv_ne_zero (Gamma_ne_zero_of_re_pos hd)) he]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => (mul_rotate _ _ _).symm

/-- The moments of the Beta weight `t ^ (d - 1) (1 - t) ^ (c - d - 1)`. -/
private theorem integral_betaWeight_mul_pow {c d : ℂ} (hd : 0 < d.re) (hdc : d.re < c.re) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c - d - 1) * (t : ℂ) ^ n =
      Gamma (c - d) * (Gamma (d + n) / Gamma (c + n)) := by
  have h := (hasSum_unique _).unique (hasSum_inv_Gamma_mul_integral_of_hasSum_mul_pow
    (ι := Unit) (k := fun _ => n) (d := fun _ => 1) (z := 1) (g := fun t => (t : ℂ) ^ n) hd hdc
    Summable.of_finite fun t _ => by simp)
  have hd₀ := Gamma_ne_zero_of_re_pos hd
  have hcd₀ : Gamma (c - d) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hdc)
  rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hd₀ hcd₀)] at h
  rw [← h, ← Gamma_add_nat_div_Gamma_eq d (ne_neg_natCast_of_re_pos hd)]
  simp only [one_pow, mul_one, one_mul]
  field_simp

/-- The integrals of the moduli of the terms `(a)ₙ (b)ₙ / (n! Γ(d + n)) tⁿ` of the Gauss series
against the Beta weight are summable. -/
private theorem summable_integral_norm_betaWeight_mul {a b c d : ℂ} (hd : 0 < d.re)
    (hdc : d.re < c.re) (h : 0 < (c - a - b).re) :
    Summable fun n : ℕ => ∫ t in Ioc (0 : ℝ) 1, ‖(t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c - d - 1) *
      ((regularizedGaussHGFunSeries a b d).coeff n * (t : ℂ) ^ n)‖ := by
  have hO := (isBigO_coeff_regularizedGaussHGFunSeries a b d).norm_left.mul
    (isBigO_coeff_regularizedGaussHGFunSeries d.re 1 c.re).norm_left
  have hs : Summable fun n : ℕ => ‖(regularizedGaussHGFunSeries a b d).coeff n‖ *
      ‖(regularizedGaussHGFunSeries d.re 1 c.re).coeff n‖ := by
    refine summable_of_isBigO_nat ((Real.summable_nat_rpow
      (p := (a + b - d - 1).re + ((d.re : ℂ) + 1 - c.re - 1).re)).mpr ?_) (hO.congr' .rfl ?_)
    · simp only [sub_re, add_re, one_re, ofReal_re] at h ⊢
      linarith
    · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      rw [← Real.rpow_add (by exact_mod_cast hn)]
  refine (hs.mul_left ‖Gamma (c.re - d.re : ℂ) * Gamma (d.re : ℂ)‖).congr fun n => ?_
  have hn : ((∫ t in Ioc (0 : ℝ) 1, ‖(t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c - d - 1) *
      ((regularizedGaussHGFunSeries a b d).coeff n * (t : ℂ) ^ n)‖ : ℝ) : ℂ) =
      ‖(regularizedGaussHGFunSeries a b d).coeff n‖ *
        (Gamma (c.re - d.re : ℂ) * (Gamma (d.re + n : ℂ) / Gamma (c.re + n : ℂ))) := by
    rw [← integral_betaWeight_mul_pow (c := c.re) (d := d.re) (by simpa) (by simpa),
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      ← integral_complex_ofReal, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h₁ : (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
    simp only [h₁, norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos ht.1,
      norm_cpow_eq_rpow_re_of_pos (sub_pos.2 ht.2), Complex.norm_of_nonneg ht.1.le, ofReal_mul,
      ofReal_pow, ofReal_cpow ht.1.le, ofReal_cpow (sub_pos.2 ht.2).le, sub_re, one_re]
    push_cast
    ring
  have hnn : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, ‖(t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c - d - 1) *
      ((regularizedGaussHGFunSeries a b d).coeff n * (t : ℂ) ^ n)‖ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [← Complex.norm_of_nonneg hnn, hn, coeff_regularizedGaussHGFunSeries (a := (d.re : ℂ)),
    ascPochhammer_eval_one, ← Gamma_add_nat_div_Gamma_eq (d.re : ℂ)
      (ne_neg_natCast_of_re_pos (by simpa))]
  simp only [norm_mul, norm_div, norm_real, norm_norm]
  have : ‖Gamma (d.re : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 (Gamma_ne_zero_of_re_pos (by simpa))
  have : ‖(n.factorial : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 (by exact_mod_cast n.factorial_ne_zero)
  field_simp

/-- **The fractional integral of the Gauss function at `z = 1`**: DLMF 15.6.8 together with Gauss's
summation theorem 15.4.20. For `0 < Re d < Re c` and `Re(c - a - b) > 0`,
`∫₀¹ 𝐅(a, b; d; t) t^{d−1} (1 − t)^{c−d−1} dt = Γ(c − d) Γ(c − a − b) / (Γ(c − a) Γ(c − b))`. -/
theorem integral_regularizedGaussHypergeometric_mul_cpow_mul_one_sub_cpow {a b c d : ℂ}
    (hd : 0 < d.re) (hdc : d.re < c.re) (h : 0 < (c - a - b).re) :
    ∫ t in (0 : ℝ)..1, regularizedGaussHypergeometric a b d t * (t : ℂ) ^ (d - 1) *
        (1 - (t : ℂ)) ^ (c - d - 1) =
      Gamma (c - d) * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  have hint (n : ℕ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c - d - 1) *
      ((regularizedGaussHGFunSeries a b d).coeff n * (t : ℂ) ^ n)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((betaIntegral_convergent hd (by simpa using hdc)).mul_continuousOn (by fun_prop))
  have hsum := hasSum_integral_of_summable_integral_norm hint
    (summable_integral_norm_betaWeight_mul hd hdc h)
  have hterm (n : ℕ) : ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (d - 1) * (1 - (t : ℂ)) ^ (c - d - 1) *
      ((regularizedGaussHGFunSeries a b d).coeff n * (t : ℂ) ^ n) =
      Gamma (c - d) * (regularizedGaussHGFunSeries a b c).coeff n := by
    have hdn : Gamma (d + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simpa using add_pos_of_pos_of_nonneg hd n.cast_nonneg)
    simp_rw [mul_left_comm _ ((regularizedGaussHGFunSeries a b d).coeff n)]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_betaWeight_mul_pow hd hdc, coeff_regularizedGaussHGFunSeries,
      coeff_regularizedGaussHGFunSeries]
    field_simp
  simp only [hterm] at hsum
  rw [mul_div_assoc, ← hsum.unique ((hasSum_coeff_regularizedGaussHGFunSeries_one h).mul_left _),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht' : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg ht.1.le]; exact ht.2
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ ht',
    ((hasSum_regularizedGaussHGFun a b d ht').mul_left _).tsum_eq]
  ring

end Complex
