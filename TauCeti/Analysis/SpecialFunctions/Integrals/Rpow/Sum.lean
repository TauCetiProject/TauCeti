/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating differences of real powers

`TauCeti.mul_integral_rpow_sub_sum` expresses the error in approximating a power by a finite
linear combination of powers as an integral of the corresponding derivative error.
`TauCeti.abs_rpow_sub_sum_le_of_eLpNorm_le` turns it into a uniform bound on `[0, 1]` by the
`Lᵖ[0, 1]` norm of the derivative error, for any `1 ≤ p`.

The identity `TauCeti.mul_integral_rpow_sub_sum` is the integration step in the Müntz–Szász theorem
(P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, §4.2, p. 173), adapted from
B. Braams, `lean-CKMA`, `CKMA/Analysis/Approximation/Polynomial/Muntz.lean`,
`integral_muntzResidual`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} {lam : ι → ℝ}

/-- The antiderivative identity behind the derivative trick: for positive exponents, `q` times the
integral over `[0, x]` of `t ^ (q - 1) - ∑ cₖ t ^ (λₖ - 1)` is `x ^ q - ∑ (q cₖ / λₖ) x ^ λₖ`. -/
theorem mul_integral_rpow_sub_sum {q : ℝ} (hq : 0 < q) (s : Finset ι)
    (hlam : ∀ k ∈ s, 0 < lam k) (c : ι → ℝ) (x : ℝ) :
    q * ∫ t in (0 : ℝ)..x, (t ^ (q - 1) - ∑ k ∈ s, c k * t ^ (lam k - 1)) =
      x ^ q - ∑ k ∈ s, q * c k / lam k * x ^ lam k := by
  have hint {r : ℝ} (hr : 0 < r) : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval {r : ℝ} (hr : 0 < r) : ∫ t in (0 : ℝ)..x, t ^ (r - 1) = x ^ r / r := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
  have hterm (k : ι) (hk : k ∈ s) :
      IntervalIntegrable (fun t : ℝ ↦ c k * t ^ (lam k - 1)) volume 0 x :=
    (hint (hlam k hk)).const_mul (c k)
  have hsum : IntervalIntegrable (fun t : ℝ ↦ ∑ k ∈ s, c k * t ^ (lam k - 1)) volume 0 x := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s hterm
  rw [intervalIntegral.integral_sub (hint hq) hsum,
    intervalIntegral.integral_finsetSum hterm, hval hq,
    mul_sub, mul_div_cancel₀ _ hq.ne', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intervalIntegral.integral_const_mul, hval (hlam k hk)]
  field_simp [(hlam k hk).ne']

/-- **Uniform bound from an `Lᵖ` bound on the derivative error.** For `1 ≤ p` and positive
exponents, if `t ^ (q - 1) - ∑ cₖ t ^ (λₖ - 1)` has `Lᵖ[0, 1]` norm at most `B`, then
`|x ^ q - ∑ (q cₖ / λₖ) x ^ λₖ| ≤ q B` for every `x ∈ [0, 1]`. -/
theorem abs_rpow_sub_sum_le_of_eLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 0 < q)
    {s : Finset ι} (hlam : ∀ k ∈ s, 0 < lam k) (c : ι → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : eLpNorm (fun t ↦ t ^ (q - 1) - ∑ k ∈ s, c k * t ^ (lam k - 1)) p
      (volume.restrict (Icc 0 1)) ≤ ENNReal.ofReal B)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x ^ q - ∑ k ∈ s, q * c k / lam k * x ^ lam k| ≤ q * B := by
  rw [← mul_integral_rpow_sub_sum hq s hlam c x, abs_mul, abs_of_pos hq, ← Real.norm_eq_abs,
    intervalIntegral.integral_of_le hx.1]
  refine mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_of_eLpNorm_one_le hB0 ?_) hq.le
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hx.2)) le_rfl)).trans
      ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans hB)

end TauCeti
