/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Factorial moment bounds from square-root growth of the seminorms

If the `L^{2k}` seminorm of `f` is at most `√k` times a constant `C`, then the even moment
`∫⁻ ‖f‖ₑ ^ (2k)` is at most `k ^ k C ^ (2k) ≤ k! (e C²) ^ k`, since `k ^ k ≤ e ^ k k!`. Square-root
growth of the seminorms in the exponent is thus turned into factorial growth of the even moments,
which is the form that can be summed against a power series.

The constant is written as `C = K ‖f‖_p` for a reference exponent `p`, as it arises from moment
comparisons such as the Khintchine and Kahane–Khintchine inequalities, where usually `p = 2`.

## Main results

* `MeasureTheory.MemLp.lintegral_enorm_pow_le_factorial_mul_pow_of_eLpNorm_le_sqrt_natCast_mul`:
  if `‖f‖_{2k} ≤ K √k ‖f‖_p < ∞` and `k ≠ 0`, then `∫⁻ ‖f‖ₑ ^ (2k) ≤ k! (e K² ‖f‖_p²) ^ k`.
-/

public section

open Real
open scoped ENNReal NNReal Nat

namespace MeasureTheory

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε] [ENorm ε]
  {f : α → ε} {p : ℝ≥0∞}

/-- **Factorial moment bound from square-root growth.** Let `f` be in `Lᵖ` and `k ≠ 0`. If
`‖f‖_{2k} ≤ K √k ‖f‖_p`, then `∫⁻ ‖f‖ₑ ^ (2k) ≤ k! (e K² ‖f‖_p²) ^ k`. The comparison is needed only
for the given `k`, and the measure is arbitrary. -/
theorem MemLp.lintegral_enorm_pow_le_factorial_mul_pow_of_eLpNorm_le_sqrt_natCast_mul
    (hf : MemLp f p μ) {k : ℕ} (hk : k ≠ 0) (K : ℝ≥0)
    (hmom : eLpNorm f (2 * k) μ ≤ K * ENNReal.ofReal √k * eLpNorm f p μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 * k) ∂μ ≤
      ENNReal.ofReal (k ! * (exp 1 * K ^ 2 * (eLpNorm f p μ).toReal ^ 2) ^ k) := by
  set v := (eLpNorm f p μ).toReal
  rw [TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (n := 2 * k) (by omega)
    hf.aestronglyMeasurable, Nat.cast_mul, Nat.cast_ofNat]
  calc (eLpNorm f (2 * k) μ) ^ (2 * k)
      ≤ (ENNReal.ofReal (K * √k) * ENNReal.ofReal v) ^ (2 * k) := by
        rw [ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ENNReal.ofReal_mul K.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
        gcongr
    _ = ENNReal.ofReal (((K : ℝ) ^ 2 * v ^ 2) ^ k * (k : ℝ) ^ k) := by
        have hsq : (K * √k * v) ^ 2 = (K : ℝ) ^ 2 * v ^ 2 * k := by
          rw [mul_pow, mul_pow, sq_sqrt k.cast_nonneg]
          ring
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [pow_mul, hsq, mul_pow]
    _ ≤ ENNReal.ofReal (k ! * (exp 1 * K ^ 2 * v ^ 2) ^ k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        grw [TauCeti.pow_le_factorial_mul_exp_one_pow k]
        exact le_of_eq (by ring)

end MeasureTheory
