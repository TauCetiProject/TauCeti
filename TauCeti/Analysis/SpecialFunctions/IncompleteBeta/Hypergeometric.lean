/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The incomplete beta function as a hypergeometric function

For `a > 0` the incomplete beta function `B_x(a, b) = ∫₀ˣ t^{a−1} (1 − t)^{b−1} dt` is, up to an
elementary factor, a Gauss hypergeometric function in each of the forms

* `B_x(a, b) = x^a / a · ₂F₁(a, 1 − b; a + 1; x)` (DLMF 8.17.7);
* `B_x(a, b) = x^a (1 − x)^b / a · ₂F₁(a + b, 1; a + 1; x)` (DLMF 8.17.8);
* `B_x(a, b) = x^a (1 − x)^{b−1} / a · ₂F₁(1, 1 − b; a + 1; x / (x − 1))` (DLMF 8.17.9).

The first is the binomial series of `(1 − t)^{b−1}` integrated term by term against `t^{a−1}`. The
other two follow by Euler's and Pfaff's transformations of `₂F₁`.

Mathlib's `₂F₁` is the sum of the hypergeometric series, so the first two are stated for `|x| < 1`
and the third for `−1 < x < 1/2`, where also `|x / (x − 1)| < 1`. No condition on the real
parameter `b` is needed. All three remain true at `a = 0`, where both sides are `0`: the
integral diverges, and `x / 0 = 0`. For `x < 0` the powers `t^{a−1}` and `x^a` are Mathlib's real
powers of negative numbers.

## Main results

* `TauCeti.incompleteBeta_eq_hypergeometric`: DLMF 8.17.7.
* `TauCeti.incompleteBeta_eq_hypergeometric_euler`: DLMF 8.17.8.
* `TauCeti.incompleteBeta_eq_hypergeometric_pfaff`: DLMF 8.17.9.

## References

* NIST Digital Library of Mathematical Functions, §8.17(ii), <https://dlmf.nist.gov/8.17.ii>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.3, equation (11.34), p. 289.

The statements of the second and third form, and their derivation from the first by Euler's and
Pfaff's transformations, follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/IncompleteGamma/Beta.lean`
(`incompleteBeta_hypergeometric_euler`, `incompleteBeta_hypergeometric_pfaff`), where the first
form is the definition of the incomplete beta function.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {a x : ℝ}

/-- The binomial series of `(1 - t) ^ (b - 1)` integrated term by term against `t ^ (a - 1)`:
`B_x(a, b) = ∑ₙ (1 - b)ₙ / n! ∫₀ˣ t ^ (a - 1) tⁿ dt`. -/
private theorem hasSum_integral_rpow_mul_multichoose_mul_pow (ha : 0 < a) (b : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (Ring.multichoose (1 - b) n * t ^ n))
      (incompleteBeta a b x) := by
  have hw : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hle {t : ℝ} (ht : t ∈ uIoc 0 x) : |t| ≤ |x| := by
    simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)
  have hsum : Summable fun n : ℕ => |Ring.multichoose (1 - b) n| * |x| ^ n := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs] using
      (hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 - b) (x := |x|)
        (by rwa [abs_abs])).summable.norm
  rw [incompleteBeta_def]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t => ‖t ^ (a - 1)‖ * (|Ring.multichoose (1 - b) n| * |x| ^ n)) (fun n => ?_)
    (fun n => ae_of_all _ fun t ht => ?_) (ae_of_all _ fun t _ => hsum.mul_left _) ?_
    (ae_of_all _ fun t ht => ?_)
  · exact (hw.mul_continuousOn (by fun_prop)).def'.aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs (Ring.multichoose _ _), Real.norm_eq_abs t]
    gcongr _ * (_ * ?_ ^ n)
    exact hle ht
  · simp_rw [tsum_mul_left]
    exact hw.norm.mul_const _
  · have ht1 := (hle ht).trans_lt hx
    have h := hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 - b) ht1
    rw [one_div, ← Real.rpow_neg (by linarith [(abs_lt.1 ht1).2]), neg_sub] at h
    exact h.mul_left _

/-- **The incomplete beta function as a hypergeometric function** (DLMF 8.17.7):
`B_x(a, b) = x ^ a / a * ₂F₁(a, 1 - b; a + 1; x)` for `0 ≤ a`, real `b` and `|x| < 1`. At `a = 0`
both sides are `0`. -/
theorem incompleteBeta_eq_hypergeometric (ha : 0 ≤ a) (b : ℝ) (hx : |x| < 1) :
    incompleteBeta a b x = x ^ a / a * ₂F₁ a (1 - b) (a + 1) x := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [incompleteBeta_zero_left, div_zero, zero_mul]
  refine (hasSum_integral_rpow_mul_multichoose_mul_pow ha b hx).unique
    (((hasSum_ordinaryHypergeometric a (1 - b) (a + 1)
      (by rwa [Real.norm_eq_abs])).mul_left (x ^ a / a)).congr_fun fun n => ?_)
  have hn : a + n ≠ 0 := by positivity
  simp_rw [mul_left_comm (_ ^ (a - 1)) (Ring.multichoose (1 - b) n)]
  rw [intervalIntegral.integral_const_mul, integral_rpow_sub_one_mul_pow ha,
    ordinaryHypergeometricCoefficient_self_add_one (a := a) (n := n)
      (fun k _ => Real.ne_neg_natCast_of_pos ha k), smul_eq_mul]
  field_simp

/-- **The incomplete beta function after Euler's transformation** (DLMF 8.17.8):
`B_x(a, b) = x ^ a * (1 - x) ^ b / a * ₂F₁(a + b, 1; a + 1; x)` for `0 ≤ a`, real `b` and `|x| < 1`.
At `a = 0` both sides are `0`. -/
theorem incompleteBeta_eq_hypergeometric_euler (ha : 0 ≤ a) (b : ℝ) (hx : |x| < 1) :
    incompleteBeta a b x = x ^ a * (1 - x) ^ b / a * ₂F₁ (a + b) 1 (a + 1) x := by
  have h₁ : a + 1 - a - (1 - b) = b := by ring
  have h₂ : a + 1 - a = 1 := by ring
  have h₃ : a + 1 - (1 - b) = a + b := by ring
  rw [incompleteBeta_eq_hypergeometric ha b hx, Real.ordinaryHypergeometric_euler _ _
    (Real.ne_neg_natCast_of_pos (by linarith)) hx, h₁, h₂, h₃, ordinaryHypergeometric_symm]
  ring

/-- **The incomplete beta function after Pfaff's transformation** (DLMF 8.17.9):
`B_x(a, b) = x ^ a * (1 - x) ^ (b - 1) / a * ₂F₁(1, 1 - b; a + 1; x / (x - 1))` for `0 ≤ a`, real
`b` and `-1 < x < 1 / 2`. At `a = 0` both sides are `0`. -/
theorem incompleteBeta_eq_hypergeometric_pfaff (ha : 0 ≤ a) (b : ℝ) (hx : -1 < x)
    (hx' : x < 1 / 2) :
    incompleteBeta a b x =
      x ^ a * (1 - x) ^ (b - 1) / a * ₂F₁ 1 (1 - b) (a + 1) (x / (x - 1)) := by
  have h₁ : a + 1 - a = 1 := by ring
  rw [incompleteBeta_eq_hypergeometric ha b (abs_lt.2 ⟨hx, by linarith⟩),
    ordinaryHypergeometric_symm, Real.ordinaryHypergeometric_pfaff _ _
      (Real.ne_neg_natCast_of_pos (by linarith)) hx hx', h₁, neg_sub,
    ordinaryHypergeometric_symm 1]
  ring

end TauCeti
