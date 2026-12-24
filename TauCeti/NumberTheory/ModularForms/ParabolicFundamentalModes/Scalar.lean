/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFundamentalModes.Core
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Scalar normalized parabolic modes

This file records the one-dimensional modes and their closed forms, and identifies them with the
matrix modes of `ParabolicFundamentalModes.Core` for the zero nilpotent part
(`KAtOne_zero_eq_smul_one`, `KAtTop_zero_eq_smul_one`). At zero exponent the height-one
primitive is the normalized power primitive `resonantPowerPrimitive (-k)`, which is the logarithm
at weight one (`scalarJAtOne_zero`, `scalarJAtOne_one_zero`). For a nilpotent part, the matrix
primitive at zero semisimple exponent is the finite power/logarithm formula
`JAtOne_zero_eq_nilpotentJAtOneFormula`.

The `k = 1`, `β = 0` logarithmic mode and nilpotent power/logarithm resonance specialize the
Bruinier–Funke §3 and Knopp–Mason §2.2 constructions cited in
`ParabolicFundamentalModes.Core`.
-/

public section

noncomputable section

open scoped Interval
open MeasureTheory Set

namespace TauCeti
namespace ParabolicFundamentalModes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar height-one primitive. -/
def scalarJAtOne (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  ∫ t in (1 : ℝ)..y, scalarKernel k β t

/-- The height-one primitive integrates the kernel from one to the given height. -/
theorem scalarJAtOne_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarJAtOne k β y = ∫ t in (1 : ℝ)..y, scalarKernel k β t := (rfl)

/-- The scalar height-one normalized second mode. -/
def scalarKAtOne (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * y) * β) * scalarJAtOne k β y

/-- The height-one second mode multiplies its primitive by the first mode. -/
theorem scalarKAtOne_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarKAtOne k β y = Complex.exp ((-2 * Real.pi * y) * β) * scalarJAtOne k β y := (rfl)

/-- The scalar negative-frequency primitive. -/
def scalarJAtTop (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  -∫ t in Ioi y, scalarKernel k β t

/-- The negative-frequency primitive is the negative tail integral of the kernel. -/
theorem scalarJAtTop_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarJAtTop k β y = -∫ t in Ioi y, scalarKernel k β t := (rfl)

/-- The scalar negative-frequency second mode. -/
def scalarKAtTop (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * y) * β) * scalarJAtTop k β y

/-- The negative-frequency second mode multiplies its primitive by the first mode. -/
theorem scalarKAtTop_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarKAtTop k β y = Complex.exp ((-2 * Real.pi * y) * β) * scalarJAtTop k β y := (rfl)

/-- For a negative frequency, the scalar kernel of any real weight is integrable on every
positive half-line. -/
theorem integrableOn_scalarKernel {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    {y : ℝ} (hy : 0 < y) : IntegrableOn (scalarKernel k β) (Ioi y) := by
  have hz : 0 < (-(((4 * Real.pi : ℝ) : ℂ) * β)).re := by
    simpa using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
  refine (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi_of_pos ((-k : ℝ) : ℂ) hz hy).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← Complex.ofReal_cpow (hy.trans ht).le, scalarKernel_def, Complex.real_smul]
  congr 1
  push_cast
  ring_nf

/-- At zero exponent and positive height, the scalar height-one primitive is the normalized power
primitive of `y ^ (-k)`. -/
theorem scalarJAtOne_zero (k : ℝ) {y : ℝ} (hy : 0 < y) :
    scalarJAtOne k 0 y = resonantPowerPrimitive (-k) y := by
  have hkernel : scalarKernel k 0 = fun t : ℝ ↦ ((t ^ (-k) : ℝ) : ℂ) := by
    funext t
    simp [scalarKernel_def, Complex.real_smul]
  rw [scalarJAtOne, hkernel, intervalIntegral.integral_ofReal,
    integral_rpow_one_eq_resonantPowerPrimitive _ hy]

/-- At zero exponent and positive height, the scalar height-one second mode is the normalized
power primitive of `y ^ (-k)`. -/
theorem scalarKAtOne_zero (k : ℝ) {y : ℝ} (hy : 0 < y) :
    scalarKAtOne k 0 y = resonantPowerPrimitive (-k) y := by
  simp [scalarKAtOne, scalarJAtOne_zero k hy]

/-- At zero exponent and weight one, the scalar height-one primitive is the logarithm. -/
@[simp]
theorem scalarJAtOne_one_zero {y : ℝ} (hy : 0 < y) :
    scalarJAtOne 1 0 y = Real.log y := by
  rw [scalarJAtOne_zero 1 hy, resonantPowerPrimitive_neg_one]

/-- At zero exponent and weight one, the scalar height-one second mode is the logarithm. -/
@[simp]
theorem scalarKAtOne_one_zero {y : ℝ} (hy : 0 < y) :
    scalarKAtOne 1 0 y = Real.log y := by
  rw [scalarKAtOne_zero 1 hy, resonantPowerPrimitive_neg_one]

private theorem scalarKernel_zero_eq (β : ℂ) :
    scalarKernel 0 β = fun t : ℝ ↦ Complex.exp (((4 * Real.pi : ℝ) : ℂ) * β * t) := by
  funext t
  simp only [scalarKernel_def, neg_zero, Real.rpow_zero, one_smul]
  congr 1
  push_cast
  ring

/-- The negative-frequency scalar primitive at weight zero has its expected closed form. -/
theorem scalarJAtTop_zero {β : ℂ} (hβ : β.re < 0) (y : ℝ) :
    scalarJAtTop 0 β y =
      Complex.exp (((4 * Real.pi : ℝ) : ℂ) * β * y) /
        (((4 * Real.pi : ℝ) : ℂ) * β) := by
  have ha : ((((4 * Real.pi : ℝ) : ℂ) * β).re) < 0 := by
    simpa using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
  rw [scalarJAtTop, scalarKernel_zero_eq, integral_exp_mul_complex_Ioi ha]
  ring

/-- At negative exponent and weight zero, the second scalar mode is the decaying exponential with
the normalization inherited from the improper integral. -/
theorem scalarKAtTop_zero {β : ℂ} (hβ : β.re < 0) (y : ℝ) :
    scalarKAtTop 0 β y =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * β * y) /
        (((4 * Real.pi : ℝ) : ℂ) * β) := by
  rw [scalarKAtTop, scalarJAtTop_zero hβ, ← mul_div_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- For the zero nilpotent part, the height-one matrix mode is the scalar mode times the identity
matrix. -/
theorem KAtOne_zero_eq_smul_one {ell : ℕ} (hell : 0 < ell) (k : ℝ) (β : ℂ) (y : ℝ) :
    KAtOne k β (0 : Block ι) ell y = scalarKAtOne k β y • (1 : Block ι) := by
  have hJ : JAtOne k β (0 : Block ι) ell y = scalarJAtOne k β y • (1 : Block ι) := by
    ext i j
    simp only [JAtOne_apply, kernel_zero_right hell, Matrix.smul_apply, smul_eq_mul,
      intervalIntegral.integral_mul_const, scalarJAtOne]
  rw [KAtOne_def, E_def, modeExp_zero_right hell, hJ, smul_mul_smul, mul_one, scalarKAtOne]
  congr 3
  push_cast
  ring

/-- For the zero nilpotent part, the negative-frequency matrix mode is the scalar mode times the
identity matrix. -/
theorem KAtTop_zero_eq_smul_one {ell : ℕ} (hell : 0 < ell) (k : ℝ) (β : ℂ) (y : ℝ) :
    KAtTop k β (0 : Block ι) ell y = scalarKAtTop k β y • (1 : Block ι) := by
  have hJ : JAtTop k β (0 : Block ι) ell y = scalarJAtTop k β y • (1 : Block ι) := by
    ext i j
    simp only [JAtTop_apply, kernel_zero_right hell, Matrix.smul_apply, smul_eq_mul,
      integral_mul_const, scalarJAtTop, neg_mul]
  rw [KAtTop_def, E_def, modeExp_zero_right hell, hJ, smul_mul_smul, mul_one, scalarKAtTop]
  congr 3
  push_cast
  ring

/-- The finite nilpotent primitive at zero semisimple exponent: the coefficient of `N ^ m` is
`(4π) ^ m / m!` times `resonantPowerPrimitive ((m : ℝ) - k) y`, which is `(4π) ^ m / m!` times `log y` at
resonance `m - k + 1 = 0`. -/
def nilpotentJAtOneFormula (k : ℝ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  ∑ m ∈ Finset.range ell,
    ((((resonantPowerPrimitive ((m : ℝ) - k) y : ℝ) : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial)) • N ^ m)

theorem nilpotentJAtOneFormula_def (k : ℝ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    nilpotentJAtOneFormula k N ell y = ∑ m ∈ Finset.range ell,
      ((((resonantPowerPrimitive ((m : ℝ) - k) y : ℝ) : ℂ) *
        (((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial)) • N ^ m) := (rfl)

/-- At zero semisimple exponent, the height-one primitive is the finite nilpotent
power/logarithm formula. -/
theorem JAtOne_zero_eq_nilpotentJAtOneFormula (k : ℝ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) :
    JAtOne k 0 N ell y = nilpotentJAtOneFormula k N ell y := by
  have hpos : ∀ t ∈ [[(1 : ℝ), y]], 0 < t := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ht | ht
    · exact zero_lt_one.trans_le ht.1
    · exact hy.trans_le ht.1
  ext i j
  have hint : ∀ m ∈ Finset.range ell, IntervalIntegrable (fun t : ℝ ↦
      ((t ^ ((m : ℝ) - k) : ℝ) : ℂ) * ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j))
      volume 1 y := fun m _ ↦ ContinuousOn.intervalIntegrable fun t ht ↦
    ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const t _
      (Or.inl (hpos t ht).ne'))).mul continuousAt_const).continuousWithinAt
  have hkernel (t : ℝ) (ht : 0 < t) :
      kernel k 0 N ell t i j = ∑ m ∈ Finset.range ell,
        ((t ^ ((m : ℝ) - k) : ℝ) : ℂ) *
          ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j) := by
    rw [kernel_apply_eq_sum k 0 N ell ht i j]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_cpow ht.le]
    exact mul_comm _ _
  rw [JAtOne_apply, intervalIntegral.integral_congr (fun t ht ↦ hkernel t (hpos t ht)),
    intervalIntegral.integral_finsetSum hint]
  simp only [nilpotentJAtOneFormula, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    intervalIntegral_ofReal_rpow_mul _ _ hy, mul_assoc]

end ParabolicFundamentalModes
end TauCeti
