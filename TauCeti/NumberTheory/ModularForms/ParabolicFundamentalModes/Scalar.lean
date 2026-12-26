/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFundamentalModes.Jordan
public import TauCeti.Analysis.SpecialFunctions.Integrals.RpowPrimitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Matrix.Exponential.Diagonal
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Scalar parabolic modes and nilpotent power primitives

The scalar modes agree with the arbitrary-matrix modes on scalar matrices.
The height-one primitive at zero exponent is logarithmic at weight one.
The finite nilpotent expansion gives the corresponding power/logarithm formula.
These real-weight statements are independent extensions of the scalar reduction of order
in Bruinier–Funke §3, which assumes `k ∈ ½ℤ` and excludes `k = 1`.
-/

public section

noncomputable section

open scoped Interval
open MeasureTheory Set

namespace TauCeti
namespace ParabolicFundamentalModes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar reduction-of-order kernel. -/
def scalarKernel (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  y ^ (-k) • Complex.exp ((4 * Real.pi * y) * β)

theorem scalarKernel_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarKernel k β y = y ^ (-k) • Complex.exp ((4 * Real.pi * y) * β) := (rfl)

/-- The exponential of a scalar generator is the scalar exponential times the identity. -/
@[simp↓] theorem modeExp_scalar (β : ℂ) (c y : ℝ) :
    modeExp (Matrix.scalar ι β) c y =
      Complex.exp (β * ((c * y : ℝ) : ℂ)) • (1 : Block ι) := by
  have hscalar : (c * y) • Matrix.scalar ι β =
      Matrix.scalar ι (((c * y : ℝ) : ℂ) * β) := by
    simp only [Matrix.scalar_apply, ← Matrix.diagonal_smul, Pi.smul_def,
      Complex.real_smul]
  rw [modeExp_def, hscalar, Matrix.exp_scalar, ← Complex.exp_eq_exp_ℂ]
  rw [mul_comm]

/-- The first mode on a scalar matrix is a scalar exponential. -/
@[simp↓] theorem firstMode_scalar (β : ℂ) (y : ℝ) :
    firstMode (Matrix.scalar ι β) y =
      Complex.exp (β * ((-2 * Real.pi * y : ℝ) : ℂ)) • (1 : Block ι) := by
  rw [firstMode_def, modeExp_scalar]

/-- The matrix kernel on a scalar generator is the scalar kernel times the identity. -/
@[simp↓] theorem reductionKernel_scalar (k : ℝ) (β : ℂ) (y : ℝ) :
    reductionKernel k (Matrix.scalar ι β) y = scalarKernel k β y • (1 : Block ι) := by
  rw [reductionKernel_def, modeExp_scalar, scalarKernel, smul_assoc]
  congr 3
  push_cast
  ring

private theorem continuousAt_scalarKernel (k : ℝ) (β : ℂ) {y : ℝ} (hy : y ≠ 0) :
    ContinuousAt (scalarKernel k β) y := by
  simpa only [reductionKernel_scalar, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] using!
    continuousAt_reductionKernel_apply k (Matrix.scalar (Fin 1) β) hy 0 0

private theorem intervalIntegrable_scalarKernel (k : ℝ) (β : ℂ) {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable (scalarKernel k β) volume 1 y := by
  simpa only [reductionKernel_scalar, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] using!
    intervalIntegrable_reductionKernel_apply k (Matrix.scalar (Fin 1) β) hy 0 0

/-- The scalar height-one primitive. -/
def scalarPrimitiveAtOne (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  ∫ t in (1 : ℝ)..y, scalarKernel k β t

/-- The height-one primitive integrates the kernel from one to the given height. -/
theorem scalarPrimitiveAtOne_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarPrimitiveAtOne k β y = ∫ t in (1 : ℝ)..y, scalarKernel k β t := (rfl)

/-- The scalar height-one normalized second mode. -/
def scalarSecondModeAtOne (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * y) * β) * scalarPrimitiveAtOne k β y

/-- The height-one second mode multiplies its primitive by the first mode. -/
theorem scalarSecondModeAtOne_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarSecondModeAtOne k β y =
      Complex.exp ((-2 * Real.pi * y) * β) * scalarPrimitiveAtOne k β y := (rfl)

/-- The scalar negative-frequency primitive. -/
def scalarPrimitiveAtTop (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  -∫ t in Ioi y, scalarKernel k β t

/-- The negative-frequency primitive is the negative tail integral of the kernel. -/
theorem scalarPrimitiveAtTop_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarPrimitiveAtTop k β y = -∫ t in Ioi y, scalarKernel k β t := (rfl)

/-- The scalar negative-frequency second mode. -/
def scalarSecondModeAtTop (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * y) * β) * scalarPrimitiveAtTop k β y

/-- The negative-frequency second mode multiplies its primitive by the first mode. -/
theorem scalarSecondModeAtTop_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarSecondModeAtTop k β y =
      Complex.exp ((-2 * Real.pi * y) * β) * scalarPrimitiveAtTop k β y := (rfl)

/-- The scalar kernel inherits integrability from the scalar-matrix specialization. -/
theorem integrableOn_scalarKernel {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    {y : ℝ} (hy : 0 < y) : IntegrableOn (scalarKernel k β) (Ioi y) := by
  simpa only [exponentBlock_zero_nilpotent_part, reductionKernel_scalar, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] using!
    integrableOn_reductionKernel_exponentBlock_apply hβ (0 : Matrix (Fin 1) (Fin 1) ℂ)
      1 (by simp) hy 0 0

@[simp] theorem scalarPrimitiveAtOne_one (k : ℝ) (β : ℂ) :
    scalarPrimitiveAtOne k β 1 = 0 := by simp [scalarPrimitiveAtOne]

@[simp] theorem scalarSecondModeAtOne_one (k : ℝ) (β : ℂ) :
    scalarSecondModeAtOne k β 1 = 0 := by simp [scalarSecondModeAtOne]

theorem hasDerivAt_scalarPrimitiveAtOne (k : ℝ) (β : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (scalarPrimitiveAtOne k β) (scalarKernel k β y) y :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_scalarKernel k β hy)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun _ hx ↦ continuousAt_scalarKernel k β (ne_of_gt hx)) y hy)
    (continuousAt_scalarKernel k β hy.ne')

theorem hasDerivAt_scalarPrimitiveAtTop {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (scalarPrimitiveAtTop k β) (scalarKernel k β y) y := by
  simpa only [scalarPrimitiveAtTop, neg_neg] using!
    (MeasureTheory.hasDerivAt_integral_Ioi_of_continuousOn
      (fun t ht ↦ integrableOn_scalarKernel hβ ht)
      (fun t ht ↦ (continuousAt_scalarKernel k β ht.ne').continuousWithinAt) hy).fun_neg

/-- At zero exponent and positive height, the scalar height-one primitive is the normalized power
primitive of `y ^ (-k)`. -/
theorem scalarPrimitiveAtOne_zero (k : ℝ) {y : ℝ} (hy : 0 < y) :
    scalarPrimitiveAtOne k 0 y = resonantPowerPrimitive (-k) y := by
  have hkernel : scalarKernel k 0 = fun t : ℝ ↦ ((t ^ (-k) : ℝ) : ℂ) := by
    funext t
    simp [scalarKernel_def, Complex.real_smul]
  rw [scalarPrimitiveAtOne, hkernel, intervalIntegral.integral_ofReal,
    integral_rpow_eq_resonantPowerPrimitive _ hy]

/-- At zero exponent and positive height, the scalar height-one second mode is the normalized
power primitive of `y ^ (-k)`. -/
theorem scalarSecondModeAtOne_zero (k : ℝ) {y : ℝ} (hy : 0 < y) :
    scalarSecondModeAtOne k 0 y = resonantPowerPrimitive (-k) y := by
  simp [scalarSecondModeAtOne, scalarPrimitiveAtOne_zero k hy]

/-- At zero exponent and weight one, the scalar height-one primitive is the logarithm. -/
@[simp]
theorem scalarPrimitiveAtOne_one_zero {y : ℝ} (hy : 0 < y) :
    scalarPrimitiveAtOne 1 0 y = Real.log y := by
  rw [scalarPrimitiveAtOne_zero 1 hy, resonantPowerPrimitive_neg_one]

/-- At zero exponent and weight one, the scalar height-one second mode is the logarithm. -/
@[simp]
theorem scalarSecondModeAtOne_one_zero {y : ℝ} (hy : 0 < y) :
    scalarSecondModeAtOne 1 0 y = Real.log y := by
  rw [scalarSecondModeAtOne_zero 1 hy, resonantPowerPrimitive_neg_one]

private theorem scalarKernel_zero_eq (β : ℂ) :
    scalarKernel 0 β = fun t : ℝ ↦ Complex.exp (((4 * Real.pi : ℝ) : ℂ) * β * t) := by
  funext t
  simp only [scalarKernel_def, neg_zero, Real.rpow_zero, one_smul]
  congr 1
  push_cast
  ring

/-- The negative-frequency scalar primitive at weight zero has its expected closed form. -/
theorem scalarPrimitiveAtTop_zero {β : ℂ} (hβ : β.re < 0) (y : ℝ) :
    scalarPrimitiveAtTop 0 β y =
      Complex.exp (((4 * Real.pi : ℝ) : ℂ) * β * y) /
        (((4 * Real.pi : ℝ) : ℂ) * β) := by
  have ha : ((((4 * Real.pi : ℝ) : ℂ) * β).re) < 0 := by
    simpa using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
  rw [scalarPrimitiveAtTop, scalarKernel_zero_eq, integral_exp_mul_complex_Ioi ha]
  ring

/-- At negative exponent and weight zero, the second scalar mode is the decaying exponential with
the normalization inherited from the improper integral. -/
theorem scalarSecondModeAtTop_zero {β : ℂ} (hβ : β.re < 0) (y : ℝ) :
    scalarSecondModeAtTop 0 β y =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * β * y) /
        (((4 * Real.pi : ℝ) : ℂ) * β) := by
  rw [scalarSecondModeAtTop, scalarPrimitiveAtTop_zero hβ, ← mul_div_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The height-one primitive of a scalar matrix is the scalar primitive times the identity. -/
@[simp↓] theorem primitiveAtOne_scalar (k : ℝ) (β : ℂ) (y : ℝ) :
    primitiveAtOne k (Matrix.scalar ι β) y =
      scalarPrimitiveAtOne k β y • (1 : Block ι) := by
  ext i j
  simp only [primitiveAtOne_apply, reductionKernel_scalar, Matrix.smul_apply,
    smul_eq_mul, intervalIntegral.integral_mul_const, scalarPrimitiveAtOne]

/-- The tail primitive of a scalar matrix is the scalar tail primitive times the identity. -/
@[simp↓] theorem primitiveAtTop_scalar (k : ℝ) (β : ℂ) (y : ℝ) :
    primitiveAtTop k (Matrix.scalar ι β) y = scalarPrimitiveAtTop k β y • (1 : Block ι) := by
  ext i j
  simp only [primitiveAtTop_apply, reductionKernel_scalar, Matrix.smul_apply,
    smul_eq_mul, integral_mul_const, scalarPrimitiveAtTop, neg_mul]

private theorem scalar_secondMode_eq (β : ℂ) (y : ℝ) (j : ℂ) :
    firstMode (Matrix.scalar ι β) y * (j • (1 : Block ι)) =
      (Complex.exp ((-2 * Real.pi * y) * β) * j) • (1 : Block ι) := by
  have he : Complex.exp (β * ((-2 * Real.pi * y : ℝ) : ℂ)) =
      Complex.exp ((-2 * Real.pi * y) * β) := by
    congr 1
    push_cast
    ring
  rw [firstMode_scalar, smul_mul_smul, mul_one, he]

@[simp↓] theorem secondModeAtOne_scalar (k : ℝ) (β : ℂ) (y : ℝ) :
    secondModeAtOne k (Matrix.scalar ι β) y = scalarSecondModeAtOne k β y • (1 : Block ι) := by
  rw [secondModeAtOne_def, primitiveAtOne_scalar, scalarSecondModeAtOne]
  exact scalar_secondMode_eq β y _

@[simp↓] theorem secondModeAtTop_scalar (k : ℝ) (β : ℂ) (y : ℝ) :
    secondModeAtTop k (Matrix.scalar ι β) y = scalarSecondModeAtTop k β y • (1 : Block ι) := by
  rw [secondModeAtTop_def, primitiveAtTop_scalar, scalarSecondModeAtTop]
  exact scalar_secondMode_eq β y _

/-- The finite nilpotent primitive at zero semisimple exponent: the coefficient of `N ^ m` is
`(4π) ^ m / m!` times `resonantPowerPrimitive ((m : ℝ) - k) y`, which is
`(4π) ^ m / m!` times `log y` at resonance `m - k + 1 = 0`. -/
def nilpotentPrimitiveAtOneFormula (k : ℝ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  ∑ m ∈ Finset.range ell,
    ((((resonantPowerPrimitive ((m : ℝ) - k) y : ℝ) : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial)) • N ^ m)

theorem nilpotentPrimitiveAtOneFormula_def (k : ℝ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    nilpotentPrimitiveAtOneFormula k N ell y = ∑ m ∈ Finset.range ell,
      ((((resonantPowerPrimitive ((m : ℝ) - k) y : ℝ) : ℂ) *
        (((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial)) • N ^ m) := (rfl)

/-- At zero semisimple exponent, the height-one primitive is the finite nilpotent
power/logarithm formula. -/
theorem primitiveAtOne_nilpotent_eq_formula (k : ℝ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) :
    primitiveAtOne k N y = nilpotentPrimitiveAtOneFormula k N ell y := by
  have hpos : ∀ t ∈ [[(1 : ℝ), y]], 0 < t := fun _ ht ↦
    ordConnected_Ioi.uIcc_subset zero_lt_one hy ht
  ext i j
  have hint : ∀ m ∈ Finset.range ell, IntervalIntegrable (fun t : ℝ ↦
      ((t ^ ((m : ℝ) - k) : ℝ) : ℂ) * ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j))
      volume 1 y := fun m _ ↦
    (by
      have hr : IntervalIntegrable (fun t : ℝ ↦ t ^ ((m : ℝ) - k)) volume 1 y :=
        intervalIntegral.intervalIntegrable_rpow
          (Or.inr (notMem_uIcc_of_lt zero_lt_one hy))
      have hc : IntervalIntegrable (fun t : ℝ ↦ Complex.ofRealCLM (t ^ ((m : ℝ) - k)))
          volume 1 y :=
        ⟨Complex.ofRealCLM.integrable_comp hr.1, Complex.ofRealCLM.integrable_comp hr.2⟩
      simpa only [Complex.ofRealCLM_apply] using hc.mul_const _)
  have hkernel (t : ℝ) (ht : 0 < t) :
      reductionKernel k N t i j = ∑ m ∈ Finset.range ell,
        ((t ^ ((m : ℝ) - k) : ℝ) : ℂ) *
          ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j) := by
    have hblock : exponentBlock 0 N = N := exponentBlock_zero_scalar_part N
    rw [← hblock, reductionKernel_exponentBlock_apply_eq_sum k 0 N ell ht hN i j]
    simp only [exponentBlock_zero_scalar_part]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_cpow ht.le]
    exact mul_comm _ _
  simp only [primitiveAtOne_apply]
  rw [intervalIntegral.integral_congr (fun t ht ↦ hkernel t (hpos t ht)),
    intervalIntegral.integral_finsetSum hint]
  simp only [nilpotentPrimitiveAtOneFormula, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    integral_ofReal_rpow_mul_eq_resonantPowerPrimitive_mul _ _ hy, mul_assoc]

end ParabolicFundamentalModes
end TauCeti
