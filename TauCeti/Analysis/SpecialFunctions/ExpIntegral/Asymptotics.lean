/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ei
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.LargeArgument
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RemainderBounds
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The expansions of `E₁`, `Ei` and `li` for large argument

As `z → ∞` in `|ph z| ≤ 3π/2 − δ`, `E₁(z) ∼ (e^{−z}/z) ∑ (−1)^k k!/z^k` (DLMF 6.12.1), and as
`x → +∞`, `Ei(x) ∼ (eˣ/x) ∑ k!/x^k` (DLMF 6.12.2). Both series diverge, so their use depends on
bounds for the remainder after `n` terms, that is, after the terms with `k < n`. Relative to the
first neglected term, `n!/|z|ⁿ` in the normalization by `z e^z` or `x e^{−x}`, the remainder is

* at most `1` times that term for `E₁` when `Re z ≥ 0`, and of the same sign for `z > 0`;
* at most `|z| / |Im z| = csc |ph z|` times that term for `E₁` when `z` is not real, which is the
  bound used in the left half-plane;
* at most `1 + χ(n + 1)` times that term for `Ei` when `x > 0`, with
  `χ(ν) = √π Γ(ν/2 + 1) / Γ(ν/2 + ½)` (DLMF 9.7.3).

The function `Ei` is, up to sign, the real part of `E₁` on the banks of the cut, where the bound
`csc |ph z|` is infinite. There the first neglected term alone is not a bound: at `n = 0` it is `1`,
while `x e^{−x} Ei(x) > 1.4` at `x = 3`. For `li(x) = Ei(ln x)` the bound for `Ei` gives an explicit
error for `li(x) ∼ (x / ln x) ∑ k!/(ln x)^k`, whose qualitative form is
`TauCeti.Real.isBigO_li_sub_mul_sum`.

## Main results

* `TauCeti.hasAsymptoticExpansion_expIntegralELog_one`: DLMF 6.12.1 in `|ph z| ≤ 3π/2 − δ`, on the
  logarithmic plane;
* `TauCeti.norm_mul_exp_mul_expIntegralE_one_sub_sum_le`,
  `TauCeti.norm_mul_exp_mul_expIntegralE_one_sub_sum_le_norm_div_abs_im_mul`: the bounds for the
  remainder of `E₁` for `Re z ≥ 0` and for `Im z ≠ 0`;
* `TauCeti.mul_exp_mul_re_expIntegralE_one_sub_sum_mem_uIcc`: for `x > 0` the remainder of `E₁`
  lies between `0` and the first neglected term;
* `TauCeti.Real.hasAsymptoticExpansion_expIntegralEi`: DLMF 6.12.2;
* `TauCeti.Real.abs_mul_exp_neg_mul_expIntegralEi_sub_sum_le`: the bound for the remainder of `Ei`;
* `TauCeti.Real.abs_log_div_mul_li_sub_sum_le`: the bound for the remainder of `li`.

## References

* NIST *Digital Library of Mathematical Functions*, §6.12(i), <https://dlmf.nist.gov/6.12.i>, and
  9.7.3, <https://dlmf.nist.gov/9.7.E3>.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, §3.2, (3.2.1)–(3.2.4),
  pp. 32–33.
* R. Wong, *Asymptotic Approximations of Integrals*, SIAM, 2001, Ch. I, §4, Example 1, pp. 14–15.
-/

public section

open Asymptotics Complex Filter Finset Polynomial
open scoped Nat Real

namespace TauCeti

/-! ### The exponential integral `E₁` -/

/-- **DLMF 6.12.1**: as `z → ∞` in `|ph z| ≤ 3π/2 − δ`, `z e^z E₁(z) ∼ ∑ (−1)^k k!/z^k`. The
function is the continuation of `E₁`, in the logarithmic coordinate `w` of `z = e^w`: the remainder
after `n` terms is `O(e^{−nw})` as `Re w → ∞` with `|Im w| ≤ 3π/2 − δ`. -/
theorem hasAsymptoticExpansion_expIntegralELog_one {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ})
      (fun k w => cexp (-(k * w))) (fun k => (-1) ^ k * (k ! : ℂ))
      (fun w => cexp (w + cexp w) * expIntegralELog 1 w) :=
  (hasAsymptoticExpansion_expIntegralELog 1 hδ).congr_coeff fun k => by
    rw [ascPochhammer_eval_one]

/-- `(−1)(−2)⋯(−k) = (−1)^k k!`, the coefficient of the expansion of `Γ(0, z)`. -/
private theorem descPochhammer_eval_zero_sub_one (R : Type*) [Ring R] (k : ℕ) :
    (descPochhammer R k).eval (0 - 1) = (-1) ^ k * (k ! : R) := by
  rw [zero_sub, descPochhammer_eval_neg, ascPochhammer_eval_one]

/-- The remainder of the expansion of `Γ(0, z)` is that of `E₁`. -/
private theorem cpow_mul_exp_mul_upperIncompleteGamma_zero_sub_sum (z : ℂ) (n : ℕ) :
    z ^ (1 - (0 : ℝ) : ℂ) * cexp z * upperIncompleteGamma (0 : ℝ) z -
        ∑ k ∈ range n, (z ^ k)⁻¹ * (descPochhammer ℂ k).eval ((0 : ℝ) - 1 : ℂ) =
      z * cexp z * expIntegralE 1 z - ∑ k ∈ range n, (-1) ^ k * (k ! : ℂ) / z ^ k := by
  simp_rw [ofReal_zero, descPochhammer_eval_zero_sub_one, inv_mul_eq_div, sub_zero, cpow_one,
    expIntegralE_one_left]

/-- The first neglected term of the expansion of `Γ(0, z)`. -/
private theorem abs_descPochhammer_eval_zero_sub_one (n : ℕ) :
    |(descPochhammer ℝ n).eval (0 - 1)| = n ! := by
  rw [descPochhammer_eval_zero_sub_one, abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast]

/-- **The remainder of 6.12.1 for `|ph z| ≤ π/2`** (DLMF §6.12(i)): for `z ≠ 0` with `Re z ≥ 0`, the
remainder of the expansion of `z e^z E₁(z)` after `n` terms is at most the first neglected term
`n!/|z|ⁿ`. -/
theorem norm_mul_exp_mul_expIntegralE_one_sub_sum_le {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re)
    (n : ℕ) :
    ‖z * cexp z * expIntegralE 1 z - ∑ k ∈ range n, (-1) ^ k * (k ! : ℂ) / z ^ k‖ ≤
      n ! / ‖z‖ ^ n := by
  have h := norm_cpow_mul_exp_mul_upperIncompleteGamma_sub_sum_le (a := 0) (n := n)
    (by linarith [n.cast_nonneg (α := ℝ)]) hz hre
  rwa [cpow_mul_exp_mul_upperIncompleteGamma_zero_sub_sum,
    abs_descPochhammer_eval_zero_sub_one] at h

/-- **The remainder of 6.12.1 off the real axis** (DLMF §6.12(i)): for `Im z ≠ 0`, the remainder of
the expansion of `z e^z E₁(z)` after `n` terms is at most `|z| / |Im z| = csc |ph z|` times the
first neglected term `n!/|z|ⁿ`. DLMF states this for `π/2 ≤ |ph z| < π`; for `|ph z| < π/2`,
`TauCeti.norm_mul_exp_mul_expIntegralE_one_sub_sum_le` is sharper. -/
theorem norm_mul_exp_mul_expIntegralE_one_sub_sum_le_norm_div_abs_im_mul {z : ℂ} (hz : z.im ≠ 0)
    (n : ℕ) :
    ‖z * cexp z * expIntegralE 1 z - ∑ k ∈ range n, (-1) ^ k * (k ! : ℂ) / z ^ k‖ ≤
      ‖z‖ / |z.im| * (n ! / ‖z‖ ^ n) := by
  have h := norm_cpow_mul_exp_mul_upperIncompleteGamma_sub_sum_le_norm_div_abs_im_mul (a := 0)
    (n := n) (by linarith [n.cast_nonneg (α := ℝ)]) hz
  rwa [cpow_mul_exp_mul_upperIncompleteGamma_zero_sub_sum,
    abs_descPochhammer_eval_zero_sub_one] at h

/-- **The remainder of 6.12.1 on the positive axis** (DLMF §6.12(i)): for `x > 0`, the remainder of
the expansion of `x eˣ E₁(x)` after `n` terms lies between `0` and the first neglected term
`(−1)ⁿ n!/xⁿ`. -/
theorem mul_exp_mul_re_expIntegralE_one_sub_sum_mem_uIcc {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x * Real.exp x * (expIntegralE 1 x).re - ∑ k ∈ range n, (-1) ^ k * (k ! : ℝ) / x ^ k ∈
      Set.uIcc 0 ((-1) ^ n * (n ! : ℝ) / x ^ n) := by
  have h := exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_sub_sum_mem_uIcc (a := 0) hx (n := n)
    (by linarith [n.cast_nonneg (α := ℝ)])
  simp_rw [descPochhammer_eval_zero_sub_one, sub_zero, Real.rpow_one, ofReal_zero,
    ← expIntegralE_one_left] at h
  rwa [mul_comm x]

namespace Real

/-! ### The exponential integral `Ei` -/

/-- **The remainder of 6.12.2** (DLMF §6.12(i)): for `x > 0`, the remainder of the expansion of
`x e^{−x} Ei(x)` after `n` terms is at most `1 + χ(n + 1)` times the first neglected term `n!/xⁿ`,
with `χ(ν) = √π Γ(ν/2 + 1) / Γ(ν/2 + ½)`. -/
theorem abs_mul_exp_neg_mul_expIntegralEi_sub_sum_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |x * Real.exp (-x) * expIntegralEi x - ∑ k ∈ range n, (k ! : ℝ) / x ^ k| ≤
      (1 + √π * Real.Gamma ((n + 1) / 2 + 1) / Real.Gamma ((n + 1) / 2 + 1 / 2)) *
        (n ! / x ^ n) := by
  -- the upper bank of the cut, where `E₁ = −Ei(x) − πi`
  set w : ℂ := Real.log x + π * I
  have hw : cexp w = -x := by
    rw [Complex.exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log hx, mul_neg_one]
  have hre : w.re = Real.log x := by simp [w]
  have him : w.im = π := by simp [w]
  have h := norm_exp_mul_upperIncompleteGammaLog_sub_sum_le (a := 0) (n := n)
    (by linarith [n.cast_nonneg (α := ℝ)]) (w := w) (by rw [him, abs_of_pos Real.pi_pos])
  have hterm (k : ℕ) : cexp (-(k * w)) * (descPochhammer ℂ k).eval ((0 : ℝ) - 1 : ℂ) =
      ((k ! / x ^ k : ℝ) : ℂ) := by
    have hsign : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [ofReal_zero, descPochhammer_eval_zero_sub_one, Complex.exp_neg, exp_natCast_mul, hw,
      neg_pow, mul_inv, ← inv_pow, inv_neg_one]
    push_cast
    linear_combination (k ! / (x : ℂ) ^ k) * hsign
  have hexp : Real.exp (-(n * w.re)) = (x ^ n)⁻¹ := by
    rw [hre, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hx]
  have hfun : cexp ((1 - (0 : ℝ)) * w + cexp w) * upperIncompleteGammaLog (0 : ℝ) w =
      ((x * Real.exp (-x) * expIntegralEi x : ℝ) : ℂ) + (x * Real.exp (-x) * π : ℝ) * I := by
    rw [ofReal_zero, sub_zero, one_mul, ← expIntegralELog_one_left,
      expIntegralELog_one_log_add_pi_mul_I hx, Complex.exp_add, hw]
    push_cast
    ring
  simp_rw [hterm, hfun, abs_descPochhammer_eval_zero_sub_one, hexp, sub_zero,
    ← div_eq_mul_inv, ← ofReal_sum] at h
  simpa only [sub_re, add_re, mul_I_re, ofReal_re, ofReal_im, neg_zero, add_zero] using
    (abs_re_le_norm _).trans h

/-- **DLMF 6.12.2**: as `x → +∞`, `x e^{−x} Ei(x) ∼ ∑ k!/x^k`. -/
theorem hasAsymptoticExpansion_expIntegralEi :
    HasAsymptoticExpansion atTop (fun k x => (x ^ k)⁻¹) (fun k => (k ! : ℝ))
      (fun x => x * Real.exp (-x) * expIntegralEi x) := by
  refine .of_isBigO fun n => .of_bound
    ((1 + √π * Real.Gamma ((n + 1) / 2 + 1) / Real.Gamma ((n + 1) / 2 + 1 / 2)) * n !) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp_rw [smul_eq_mul, inv_mul_eq_div]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_assoc _ (n ! : ℝ),
    ← div_eq_mul_inv]
  exact abs_mul_exp_neg_mul_expIntegralEi_sub_sum_le hx n

/-! ### The logarithmic integral -/

/-- **The remainder of the expansion of `li`**: for `x > 1`, the remainder of the expansion of
`(ln x / x) li(x)` after `n` terms is at most `1 + χ(n + 1)` times the first neglected term
`n!/(ln x)ⁿ`, with `χ(ν) = √π Γ(ν/2 + 1) / Γ(ν/2 + ½)`. -/
theorem abs_log_div_mul_li_sub_sum_le {x : ℝ} (hx : 1 < x) (n : ℕ) :
    |Real.log x / x * li x - ∑ k ∈ range n, (k ! : ℝ) / Real.log x ^ k| ≤
      (1 + √π * Real.Gamma ((n + 1) / 2 + 1) / Real.Gamma ((n + 1) / 2 + 1 / 2)) *
        (n ! / Real.log x ^ n) := by
  have h := abs_mul_exp_neg_mul_expIntegralEi_sub_sum_le (Real.log_pos hx) n
  rwa [Real.exp_neg, Real.exp_log (by linarith), ← li_eq_expIntegralEi_log,
    ← div_eq_mul_inv] at h

end Real

end TauCeti
