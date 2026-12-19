/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ParabolicFundamentalModesCore

/-!
# Standalone scalar analogues of normalized parabolic modes

This file records standalone one-dimensional analogues and their closed forms. It also proves the
matrix-valued nilpotent power/logarithm formula `JAtOne_zero_eq_nilpotentJAtOneFormula`.

The `k = 1`, `β = 0` logarithmic mode and nilpotent power/logarithm resonance specialize the
Bruinier–Funke §3 and Knopp–Mason §2.2 constructions cited in
`ParabolicFundamentalModesCore`.
-/

public section

noncomputable section

open scoped Interval
open MeasureTheory Set

namespace TauCeti
namespace ParabolicFundamentalModes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar integrand for the standalone one-dimensional analogues. -/
def scalarKernel (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  y ^ (-k) • Complex.exp ((4 * Real.pi * y) * β)
/-- The scalar height-one primitive. -/
def scalarJAtOne (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  ∫ t in (1 : ℝ)..y, scalarKernel k β t
/-- The scalar height-one normalized second mode. -/
def scalarKAtOne (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * y) * β) * scalarJAtOne k β y
/-- The scalar negative-frequency primitive. -/
def scalarJAtTop (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  -(∫ t in Ici y, scalarKernel k β t)
/-- The scalar negative-frequency second mode. -/
def scalarKAtTop (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * y) * β) * scalarJAtTop k β y
/-- For a negative frequency, the scalar kernel of any real weight is integrable on every
positive half-line. -/
theorem integrableOn_scalarKernel {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    {y : ℝ} (hy : 0 < y) : IntegrableOn (scalarKernel k β) (Ici y) := by
  have hz : ((((4 * Real.pi : ℝ) : ℂ) * β).re) < 0 := by
    simpa using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
  have h := integrableOn_rpow_mul_cexp_Ici (-k) hz hy
  refine h.congr ?_
  filter_upwards with t
  simp only [scalarKernel, RCLike.real_smul_eq_coe_mul]
  congr 1
  push_cast
  ring_nf
/-- At zero exponent and weight one, the normalized second scalar mode is the logarithm. -/
theorem scalarJAtOne_one_zero {y : ℝ} (hy : 0 < y) :
    scalarJAtOne 1 0 y = Real.log y := by
  have hkernel : scalarKernel 1 0 = fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) := by
    funext t
    simp [scalarKernel, Real.rpow_neg_one]
  rw [scalarJAtOne, hkernel, intervalIntegral.integral_ofReal,
    integral_inv_of_pos zero_lt_one hy]
  simp
/-- The independent normalized scalar mode at `β = 0`, `k = 1` is `log y`. -/
theorem scalarKAtOne_one_zero {y : ℝ} (hy : 0 < y) :
    scalarKAtOne 1 0 y = Real.log y := by
  simp [scalarKAtOne, scalarJAtOne_one_zero hy]

private theorem scalarKernel_zero_eq (β : ℂ) :
    scalarKernel 0 β = fun t : ℝ ↦ Complex.exp (((4 * Real.pi : ℝ) : ℂ) * β * t) := by
  funext t
  simp only [scalarKernel, neg_zero, Real.rpow_zero, one_smul]
  congr 1
  push_cast
  ring
/-- For negative real part, the weight-zero scalar kernel is integrable at infinity. -/
theorem integrableOn_scalarKernel_zero {β : ℂ} (hβ : β.re < 0) (y : ℝ) :
    IntegrableOn (scalarKernel 0 β) (Ici y) := by
  rw [scalarKernel_zero_eq, integrableOn_Ici_iff_integrableOn_Ioi]
  apply integrableOn_exp_mul_complex_Ioi
  simpa using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
/-- The negative-frequency scalar primitive at weight zero has its expected closed form. -/
theorem scalarJAtTop_zero {β : ℂ} (hβ : β.re < 0) (y : ℝ) :
    scalarJAtTop 0 β y =
      Complex.exp (((4 * Real.pi : ℝ) : ℂ) * β * y) /
        (((4 * Real.pi : ℝ) : ℂ) * β) := by
  have ha : ((((4 * Real.pi : ℝ) : ℂ) * β).re) < 0 := by
    simpa using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
  rw [scalarJAtTop, scalarKernel_zero_eq, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi ha]
  ring
/-- At negative exponent and weight zero, the second scalar mode is the independent decaying
exponential with the exact normalization inherited from the improper integral. -/
theorem scalarKAtTop_zero {β : ℂ} (hβ : β.re < 0) (y : ℝ) :
    scalarKAtTop 0 β y =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * β * y) /
        (((4 * Real.pi : ℝ) : ℂ) * β) := by
  rw [scalarKAtTop, scalarJAtTop_zero hβ, ← mul_div_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring
/-- The primitive of `y ^ a` normalized to vanish at height one. The exceptional exponent
`a = -1` is kept as a logarithm rather than discarded by division by zero. -/
def resonantPowerPrimitive (a y : ℝ) : ℝ :=
  if a = -1 then Real.log y else (y ^ (a + 1) - 1) / (a + 1)
/-- The normalized primitive formula, including the logarithmic resonance at exponent `-1`. -/
theorem integral_rpow_one_eq_resonantPowerPrimitive (a : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ t in (1 : ℝ)..y, t ^ a) = resonantPowerPrimitive a y := by
  by_cases ha : a = -1
  · subst a
    simp [resonantPowerPrimitive, Real.rpow_neg_one, integral_inv_of_pos zero_lt_one hy]
  · rw [integral_rpow (Or.inr ⟨ha, notMem_uIcc_of_lt zero_lt_one hy⟩)]
    simp [resonantPowerPrimitive, ha]
/-- The coefficient primitive for the `m`-th nilpotent term at weight `k`. -/
def nilpotentPowerPrimitive (k : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  resonantPowerPrimitive (m - k) y
/-- A nilpotent term is logarithmic exactly when its exponent satisfies `m - k + 1 = 0`. -/
theorem nilpotentPowerPrimitive_of_resonance (k : ℝ) (m : ℕ) (y : ℝ)
    (hres : (m : ℝ) - k + 1 = 0) :
    nilpotentPowerPrimitive k m y = Real.log y := by
  have hm : (m : ℝ) - k = -1 := by linarith
  simp [nilpotentPowerPrimitive, resonantPowerPrimitive, hm]

private theorem intervalIntegral_ofReal_rpow_mul (a : ℝ) (c : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ t in (1 : ℝ)..y, ((t ^ a : ℝ) : ℂ) * c) =
      ((resonantPowerPrimitive a y : ℝ) : ℂ) * c := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_rpow_one_eq_resonantPowerPrimitive a hy]
/-- The finite nilpotent primitive at zero semisimple exponent. Every summand is retained;
when `m - k + 1 = 0`, its scalar coefficient is the corresponding logarithm. -/
def nilpotentJAtOneFormula (k : ℝ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  ∑ m ∈ Finset.range ell,
    ((((resonantPowerPrimitive (m - k) y : ℝ) : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial)) • N ^ m)
/-- At zero semisimple exponent, the height-one primitive is the exact finite nilpotent
power/logarithm formula. -/
theorem JAtOne_zero_eq_nilpotentJAtOneFormula (k : ℝ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) :
    JAtOne k 0 N ell y = nilpotentJAtOneFormula k N ell y := by
  classical
  ext i j
  simp only [JAtOne, matrixIntervalIntegral, kernel, modeExp, blockExp, nilpotentExp,
    nilpotentJAtOneFormula, Matrix.sum_apply, Matrix.smul_apply, zero_mul,
    Complex.exp_zero, one_mul, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
  simp_rw [Finset.mul_sum, mul_pow]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    let c : ℂ := (((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j
    calc
      (∫ x in (1 : ℝ)..y,
          ((x ^ (-k) : ℝ) : ℂ) *
            (((4 * Real.pi : ℝ) : ℂ) ^ m * (x : ℂ) ^ m /
              m.factorial * (N ^ m) i j)) =
          ∫ x in (1 : ℝ)..y, (((x ^ ((m : ℝ) - k) : ℝ) : ℂ) * c) := by
            apply intervalIntegral.integral_congr
            intro x hx
            have hxpos : 0 < x := by
              rcases Set.mem_uIcc.mp hx with hx | hx
              · exact zero_lt_one.trans_le hx.1
              · exact hy.trans_le hx.1
            change ((x ^ (-k) : ℝ) : ℂ) *
                (((4 * Real.pi : ℝ) : ℂ) ^ m * (x : ℂ) ^ m /
                  m.factorial * (N ^ m) i j) =
              ((x ^ ((m : ℝ) - k) : ℝ) : ℂ) * c
            rw [show (m : ℝ) - k = -k + m by ring,
              Real.rpow_add hxpos (-k) m, Real.rpow_natCast]
            simp only [c]
            push_cast
            ring
      _ = ((resonantPowerPrimitive ((m : ℝ) - k) y : ℝ) : ℂ) * c :=
        intervalIntegral_ofReal_rpow_mul ((m : ℝ) - k) c hy
      _ = ((resonantPowerPrimitive ((m : ℝ) - k) y : ℝ) : ℂ) *
          (((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j := by
        simp only [c]
        ring
  · intro m _
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have htpos : 0 < t := by
      rcases Set.mem_uIcc.mp ht with ht | ht
      · exact zero_lt_one.trans_le ht.1
      · exact hy.trans_le ht.1
    have hr : ContinuousAt (fun u : ℝ ↦ u ^ (-k)) t :=
      Real.continuousAt_rpow_const t (-k) (Or.inl htpos.ne')
    have hrC : ContinuousAt (fun u : ℝ ↦ ((u ^ (-k) : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp hr
    have hmC : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ m) t :=
      Complex.continuous_ofReal.continuousAt.pow m
    have hterm : ContinuousAt
        (fun u : ℝ ↦ ((4 * Real.pi : ℝ) : ℂ) ^ m * (u : ℂ) ^ m /
          m.factorial * (N ^ m) i j) t :=
      ((continuousAt_const.mul hmC).div_const _).mul_const _
    exact (hrC.mul hterm).continuousWithinAt.congr (fun _ _ ↦ rfl) rfl

end ParabolicFundamentalModes
end TauCeti
