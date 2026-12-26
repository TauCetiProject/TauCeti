/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFundamentalModes.Core
public import TauCeti.Analysis.Matrix.Exponential.Nilpotent
import TauCeti.Analysis.Matrix.Exponential.Diagonal
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Jordan-block normalization of parabolic modes

For `B = β I + N` with nilpotent `N`, the kernel has a finite expansion.
For `β.re < 0` the expansion is integrable on every positive half-line, so its
primitive is normalized at infinity. Otherwise the primitive is normalized at height one.

Knopp–Mason, *Logarithmic vector-valued modular forms*, arXiv:0910.3976v1,
§2.2, pp. 4–6, motivates polynomial factors from holomorphic Jordan-block transformation
laws. It does not state the real-height harmonic equation proved here.
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace TauCeti
namespace ParabolicFundamentalModes
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix with scalar semisimple part and a chosen nilpotent part. -/
def exponentBlock (β : ℂ) (N : Block ι) : Block ι := Matrix.scalar ι β + N

theorem exponentBlock_def (β : ℂ) (N : Block ι) :
    exponentBlock β N = Matrix.scalar ι β + N := (rfl)

@[simp] theorem exponentBlock_zero_nilpotent_part (β : ℂ) :
    exponentBlock β (0 : Block ι) = Matrix.scalar ι β := by simp [exponentBlock]

@[simp] theorem exponentBlock_zero_scalar_part (N : Block ι) :
    exponentBlock 0 N = N := by simp [exponentBlock]

/-- Under a nilpotence bound, the real-rate exponential has a finite block expansion. -/
theorem modeExp_exponentBlock_eq (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ)
    (hN : N ^ ell = 0) :
    modeExp (exponentBlock β N) c y =
      Complex.exp (β * ((c * y : ℝ) : ℂ)) • Matrix.expSeries N ell ((c * y : ℝ) : ℂ) := by
  have hsmul : (c * y) • exponentBlock β N =
      ((c * y : ℝ) : ℂ) • exponentBlock β N := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [modeExp_def, hsmul, exponentBlock]
  let z : ℂ := ((c * y : ℝ) : ℂ)
  have hscalar : z • Matrix.scalar ι β = Matrix.scalar ι (z * β) := by
    simp only [Matrix.scalar_apply, ← Matrix.diagonal_smul, Pi.smul_def, smul_eq_mul]
  rw [smul_add, Matrix.exp_add_of_commute _ _
      (((Matrix.scalar_commute β (fun r ↦ Commute.all _ r) N).smul_left z).smul_right z),
    hscalar, Matrix.exp_scalar, ← Complex.exp_eq_exp_ℂ,
    ← Matrix.expSeries_eq_exp N ell z hN, smul_mul_assoc, Matrix.one_mul, mul_comm]

/-- At positive height, each kernel entry is a finite sum of powers times the same exponential. -/
theorem reductionKernel_exponentBlock_apply_eq_sum (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) {t : ℝ}
    (ht : 0 < t) (hN : N ^ ell = 0) (i j : ι) :
    reductionKernel k (exponentBlock β N) t i j = ∑ m ∈ Finset.range ell,
      ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j) *
        ((t : ℂ) ^ (((m : ℝ) - k : ℝ) : ℂ) *
          Complex.exp ((((4 * Real.pi : ℝ) : ℂ) * β) * t)) := by
  rw [reductionKernel_def, modeExp_exponentBlock_eq β N ell (4 * Real.pi) t hN]
  simp only [Matrix.expSeries_eq_sum_div, Matrix.smul_apply,
    Matrix.sum_apply, Finset.smul_sum, smul_eq_mul, Complex.real_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Complex.ofReal_cpow ht.le, Real.rpow_sub ht, Real.rpow_natCast, Real.rpow_neg ht.le]
  push_cast
  field_simp
  ring_nf

/-- For a negative frequency, every matrix entry of the kernel is integrable on every positive
half-line. -/
theorem integrableOn_reductionKernel_exponentBlock_apply {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) (i j : ι) :
    IntegrableOn (fun t ↦ reductionKernel k (exponentBlock β N) t i j) (Ioi y) := by
  have hz : 0 < (-(((4 * Real.pi : ℝ) : ℂ) * β)).re := by
    simpa using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ m ∈ Finset.range ell,
      ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j) *
        ((t : ℂ) ^ (((m : ℝ) - k : ℝ) : ℂ) *
          Complex.exp (-(-(((4 * Real.pi : ℝ) : ℂ) * β) * t)))) (Ioi y) :=
    integrable_finsetSum _ fun m _ ↦
      (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi_of_pos _ hz hy).const_mul _
  refine hsum.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [neg_mul, neg_neg] using
    (reductionKernel_exponentBlock_apply_eq_sum k β N ell (hy.trans ht) hN i j).symm

/-- The primitive normalized at infinity for negative real part, and at height one otherwise. -/
def normalizedPrimitive (k : ℝ) (β : ℂ) (N : Block ι) (y : ℝ) : Block ι :=
  if β.re < 0 then primitiveAtTop k (exponentBlock β N) y
  else primitiveAtOne k (exponentBlock β N) y

/-- The normalized second mode for the chosen exponent block. -/
def normalizedSecondMode (k : ℝ) (β : ℂ) (N : Block ι) (y : ℝ) : Block ι :=
  secondMode (exponentBlock β N) (normalizedPrimitive k β N) y

@[simp] theorem normalizedPrimitive_of_re_neg {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (y : ℝ) :
    normalizedPrimitive k β N y = primitiveAtTop k (exponentBlock β N) y := by
  simp only [normalizedPrimitive, ite_eq_left hβ]

@[simp] theorem normalizedPrimitive_of_re_nonneg {k : ℝ} {β : ℂ} (hβ : 0 ≤ β.re)
    (N : Block ι) (y : ℝ) :
    normalizedPrimitive k β N y = primitiveAtOne k (exponentBlock β N) y := by
  simp only [normalizedPrimitive, ite_eq_right (not_lt.mpr hβ)]

theorem tendsto_normalizedPrimitive_atTop {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) : Tendsto (normalizedPrimitive k β N) atTop (𝓝 0) := by
  have hfun : normalizedPrimitive k β N = primitiveAtTop k (exponentBlock β N) :=
    funext (normalizedPrimitive_of_re_neg hβ N)
  rw [hfun]
  exact tendsto_primitiveAtTop_atTop k (exponentBlock β N)

theorem hasDerivAt_normalizedPrimitive_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ normalizedPrimitive k β N t i j)
      (reductionKernel k (exponentBlock β N) y i j) y := by
  by_cases hβ : β.re < 0
  · simpa only [normalizedPrimitive_of_re_neg hβ] using!
      hasDerivAt_primitiveAtTop_apply k (exponentBlock β N)
        (fun _ ht ↦ integrableOn_reductionKernel_exponentBlock_apply hβ N ell hN ht) hy i j
  · simpa only [normalizedPrimitive_of_re_nonneg (not_lt.mp hβ)] using
      hasDerivAt_primitiveAtOne_apply k (exponentBlock β N) hy i j

theorem commute_normalizedPrimitive (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) :
    Commute (exponentBlock β N) (normalizedPrimitive k β N y) := by
  by_cases hβ : β.re < 0
  · rw [normalizedPrimitive_of_re_neg hβ]
    exact commute_primitiveAtTop k (exponentBlock β N)
      (integrableOn_reductionKernel_exponentBlock_apply hβ N ell hN hy)
  · rw [normalizedPrimitive_of_re_nonneg (not_lt.mp hβ)]
    exact commute_primitiveAtOne k (exponentBlock β N) hy

@[simp] theorem normalizedSecondMode_one_of_re_nonneg (k : ℝ) {β : ℂ}
    (hβ : 0 ≤ β.re) (N : Block ι) : normalizedSecondMode k β N 1 = 0 := by
  simp [normalizedSecondMode, secondMode_def, normalizedPrimitive_of_re_nonneg hβ]

theorem hasDerivAt_normalizedSecondMode_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ normalizedSecondMode k β N t i j)
      (secondModeDeriv k (exponentBlock β N) (normalizedPrimitive k β N y) y i j) y := by
  simpa only [normalizedSecondMode, secondMode_def] using!
    hasDerivAt_firstMode_mul_apply k (exponentBlock β N)
      (hasDerivAt_normalizedPrimitive_apply k β N ell hN hy) i j

end ParabolicFundamentalModes
end TauCeti
