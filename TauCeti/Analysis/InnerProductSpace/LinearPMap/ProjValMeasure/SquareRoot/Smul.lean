/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SquareRoot

/-!
# Positive scaling of positive-part square roots

Positive real scaling commutes with the positive-part square root of an arbitrary
self-adjoint partial operator, including its whole first-moment domain and action.
Zero is excluded because scaling a partial map by zero retains its original domain.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Sections 4.3 and 5.3.
-/

public noncomputable section

open MeasureTheory TauCeti

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- A nonzero real multiple of a self-adjoint partial operator is self-adjoint.
Nonzero scaling is necessary for equality of the full adjoint domains. -/
theorem _root_.IsSelfAdjoint.ofReal_smul (hA : IsSelfAdjoint A) {r : ℝ} (hr : r ≠ 0) :
    IsSelfAdjoint ((r : ℂ) • A) := by
  rw [isSelfAdjoint_def, adjoint_smul A (Complex.ofReal_ne_zero.mpr hr),
    isSelfAdjoint_def.mp hA]
  simp

private theorem ofReal_smul_eq_spectralIntegral (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : r ≠ 0) :
    (r : ℂ) • A = (A.spectralPVM hA).spectralIntegral
      (fun t : ℝ ↦ ((r * t : ℝ) : ℂ)) (by fun_prop) := by
  conv_lhs => rw [← hA.spectralIntegral_ofReal_spectralPVM]
  refine ((A.spectralPVM hA).spectralIntegral_smul
    (Complex.ofReal_ne_zero.mpr hr) Complex.continuous_ofReal.measurable).symm.trans ?_
  apply (A.spectralPVM hA).spectralIntegral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

/-- Positive real scaling commutes with the full positive-part square root.
No positivity assumption is imposed on the original self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.sqrtPosPart_ofReal_smul (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) • A).sqrtPosPart (hA.ofReal_smul hr.ne') =
      (Real.sqrt r : ℂ) • A.sqrtPosPart hA := by
  have hP := (hA.ofReal_smul hr.ne').spectralPVM_eq_map_of_spectralIntegral_ofReal_eq
    (A.spectralPVM hA) (f := fun t : ℝ ↦ r * t) (by fun_prop)
    (ofReal_smul_eq_spectralIntegral hA hr.ne').symm
  rw [(hA.ofReal_smul hr.ne').sqrtPosPart_eq_spectralIntegral_ofReal, hP,
    ProjValMeasure.spectralIntegral_map, hA.sqrtPosPart_eq_spectralIntegral_ofReal]
  calc
    _ = (A.spectralPVM hA).spectralIntegral
        ((Real.sqrt r : ℂ) • (fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ))) (by fun_prop) := by
      apply (A.spectralPVM hA).spectralIntegral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ by
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        have hm : max (r * t) 0 = r * max t 0 := by
          by_cases ht : 0 ≤ t
          · rw [max_eq_left ht, max_eq_left (mul_nonneg hr.le ht)]
          · have ht' : t ≤ 0 := le_of_not_ge ht
            rw [max_eq_right ht', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le ht'),
              mul_zero]
        rw [hm, Real.sqrt_mul hr.le, Complex.ofReal_mul]
    _ = _ := (A.spectralPVM hA).spectralIntegral_smul
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr).ne') (by fun_prop)

/-- Positive scaling preserves the entire first-moment root domain. -/
theorem _root_.IsSelfAdjoint.mem_sqrtPosPart_ofReal_smul_domain_iff (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : 0 < r) (x : H) :
    x ∈ (((r : ℂ) • A).sqrtPosPart (hA.ofReal_smul hr.ne')).domain ↔
      x ∈ (A.sqrtPosPart hA).domain := by
  rw [hA.sqrtPosPart_ofReal_smul hr, smul_domain]

/-- The scaled root action uses independently chosen witnesses in the full root domains. -/
theorem _root_.IsSelfAdjoint.sqrtPosPart_ofReal_smul_apply (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : 0 < r) (x : H)
    (hx : x ∈ (((r : ℂ) • A).sqrtPosPart (hA.ofReal_smul hr.ne')).domain)
    (hx' : x ∈ (A.sqrtPosPart hA).domain) :
    ((r : ℂ) • A).sqrtPosPart (hA.ofReal_smul hr.ne') ⟨x, hx⟩ =
      (Real.sqrt r : ℂ) • A.sqrtPosPart hA ⟨x, hx'⟩ := by
  exact LinearPMap.congr_fun (hA.sqrtPosPart_ofReal_smul hr) hx hx'

end LinearPMap
