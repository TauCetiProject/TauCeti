/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Basic.Real.ConjExponents
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Lebesgue.InvIoi

/-!
# The constant of a kernel homogeneous of degree `-1`

A kernel `K : ℝ → ℝ → ℝ≥0∞` is homogeneous of degree `-1` on `(0, ∞)²` when
`K (c x) (c y) = c⁻¹ K x y` for all `c, x, y > 0`. For an exponent `p`, its constant is

`kernelConstant K p = ∫₀^∞ K(x, 1) x ^ (-1/p) dx`,

the constant `k` of the Hardy–Littlewood–Pólya theorems on such kernels; it may be `∞`. For `K`
homogeneous of degree `-1` and conjugate exponents `p` and `q`, the constant can also be computed in
the second variable: `kernelConstant K p = ∫₀^∞ K(1, y) y ^ (-1/q) dy`. For the Hardy kernel
`K(x, y) = y⁻¹ 1_{x ≤ y}` and `p > 1` the constant is `p / (p - 1)`.

## Main definitions

* `TauCeti.kernelConstant`: the constant `∫₀^∞ K(x, 1) x ^ (-1/p) dx` of a kernel.

## Main results

* `TauCeti.kernelConstant_def`: the defining formula of `kernelConstant`.
* `TauCeti.kernelConstant_eq_lintegral_one_left`: for `K` homogeneous of degree `-1` and conjugate
  exponents `p`, `q`, `kernelConstant K p = ∫₀^∞ K(1, y) y ^ (-1/q) dy`.
* `TauCeti.kernelConstant_hardy`: the Hardy kernel `y⁻¹ 1_{x ≤ y}` has constant `p / (p - 1)` for
  `p > 1`.

## Proof route

The second form substitutes `x = y⁻¹` (`MeasureTheory.setLIntegral_Ioi_comp_inv`), uses
homogeneity at `c = y⁻¹`, which gives `K(y⁻¹, 1) = y K(1, y)`, and the exponent identity
`y⁻² · y · y ^ (1/p) = y ^ (-1/q)`, which holds because `1/p + 1/q = 1`. The Hardy kernel reduces to
`∫₀¹ x ^ (-1/p) dx = p / (p - 1)` (`TauCeti.lintegral_ofReal_rpow_Ioo`).

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 318 (ii), p. 227; remark (1) to Theorem 318, p. 228; Theorem 319, p. 229.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The constant `k = ∫₀^∞ K(x, 1) x ^ (-1/p) dx` of a kernel `K` on `(0, ∞)²` for the exponent
`p`. It may be `∞`. -/
noncomputable def kernelConstant (K : ℝ → ℝ → ℝ≥0∞) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi 0, K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))

/-- `kernelConstant K p = ∫₀^∞ K(x, 1) x ^ (-1/p) dx`. -/
theorem kernelConstant_def (K : ℝ → ℝ → ℝ≥0∞) (p : ℝ) :
    kernelConstant K p = ∫⁻ x in Ioi 0, K x 1 * ENNReal.ofReal (x ^ (-p⁻¹)) :=
  (rfl)

/-- **The constant in the second variable.** If `K` is homogeneous of degree `-1` on `(0, ∞)²` and
`p`, `q` are conjugate exponents, then `kernelConstant K p = ∫₀^∞ K(1, y) y ^ (-1/q) dy`. -/
theorem kernelConstant_eq_lintegral_one_left {K : ℝ → ℝ → ℝ≥0∞}
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    kernelConstant K p = ∫⁻ y in Ioi 0, K 1 y * ENNReal.ofReal (y ^ (-q⁻¹)) := by
  have hcv := setLIntegral_Ioi_comp_inv fun y ↦ K y⁻¹ 1 * ENNReal.ofReal (y⁻¹ ^ (-p⁻¹))
  simp only [inv_inv] at hcv
  rw [kernelConstant_def, hcv]
  refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun y (hy : 0 < y) ↦ ?_
  -- Homogeneity at `c = y⁻¹`: `K y⁻¹ 1 = y K 1 y`.
  have hKy : K y⁻¹ 1 = ENNReal.ofReal y * K 1 y := by
    simpa [inv_mul_cancel₀ hy.ne', ENNReal.ofReal_inv_of_pos hy] using
      hK y⁻¹ 1 y (inv_pos.2 hy) one_pos hy
  -- Exponents: `y⁻² · y · (y⁻¹) ^ (-1/p) = y ^ (-1/q)`, since `1/p + 1/q = 1`.
  have hreal : (y ^ 2)⁻¹ * y * y⁻¹ ^ (-p⁻¹) = y ^ (-q⁻¹) := by
    have hsq : (y ^ 2)⁻¹ * y = y ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      field_simp
    have hinv : y⁻¹ ^ (-p⁻¹) = y ^ p⁻¹ := by
      rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg]
    have hexp : -q⁻¹ = -1 + p⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
    rw [hsq, hinv, hexp, Real.rpow_add hy]
  calc ENNReal.ofReal (y ^ 2)⁻¹ * (K y⁻¹ 1 * ENNReal.ofReal (y⁻¹ ^ (-p⁻¹)))
      = K 1 y * (ENNReal.ofReal ((y ^ 2)⁻¹ * y) * ENNReal.ofReal (y⁻¹ ^ (-p⁻¹))) := by
        rw [hKy, ENNReal.ofReal_mul (by positivity)]
        ring
    _ = K 1 y * ENNReal.ofReal (y ^ (-q⁻¹)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hreal]

/-- **The constant of the Hardy kernel.** For `p > 1`, the kernel `K(x, y) = y⁻¹ 1_{x ≤ y}` has
constant `p / (p - 1)`. -/
theorem kernelConstant_hardy {p : ℝ} (hp : 1 < p) :
    kernelConstant (fun x y ↦ if x ≤ y then (ENNReal.ofReal y)⁻¹ else 0) p =
      ENNReal.ofReal (p / (p - 1)) := by
  have hr : -1 < -p⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hp]
  -- On `(0, ∞)` the integrand is `x ^ (-1/p)` on `(0, 1]` and `0` beyond.
  have hind : ∀ x : ℝ, (if x ≤ 1 then (ENNReal.ofReal 1)⁻¹ else 0) * ENNReal.ofReal (x ^ (-p⁻¹)) =
      (Iic (1 : ℝ)).indicator (fun x ↦ ENNReal.ofReal (x ^ (-p⁻¹))) x := fun x ↦ by
    by_cases hx : x ≤ 1 <;> simp [hx]
  have hset : ∫⁻ x in Ioi 0, (Iic (1 : ℝ)).indicator (fun x ↦ ENNReal.ofReal (x ^ (-p⁻¹))) x =
      ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x ^ (-p⁻¹)) := by
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi]
    exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
  have hexp : (1 : ℝ) ^ (-p⁻¹ + 1) / (-p⁻¹ + 1) = p / (p - 1) := by
    have hp0 : p ≠ 0 := by linarith
    have hsum : -p⁻¹ + 1 = (p - 1) / p := by
      field_simp
      ring
    rw [Real.one_rpow, hsum, one_div_div]
  simp only [kernelConstant_def, hind]
  rw [hset, lintegral_ofReal_rpow_Ioo hr zero_le_one, hexp]

end TauCeti
