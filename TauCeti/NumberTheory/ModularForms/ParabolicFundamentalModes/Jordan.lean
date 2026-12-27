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

/-- The matrix `β I + N`. In applications `N` is nilpotent; results that need this assume
`N ^ ell = 0`. -/
def exponentBlock (β : ℂ) (N : Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.scalar ι β + N

theorem exponentBlock_def (β : ℂ) (N : Matrix ι ι ℂ) :
    exponentBlock β N = Matrix.scalar ι β + N := (rfl)

@[simp] theorem exponentBlock_zero_nilpotent_part (β : ℂ) :
    exponentBlock β (0 : Matrix ι ι ℂ) = Matrix.scalar ι β := by simp [exponentBlock]

@[simp] theorem exponentBlock_zero_scalar_part (N : Matrix ι ι ℂ) :
    exponentBlock 0 N = N := by simp [exponentBlock]

/-- Under a nilpotence bound, the real-rate exponential has a finite block expansion. -/
theorem modeExp_exponentBlock_eq (β : ℂ) (N : Matrix ι ι ℂ) (ell : ℕ) (c y : ℝ)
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
theorem reductionKernel_exponentBlock_apply_eq_sum (k : ℝ) (β : ℂ) (N : Matrix ι ι ℂ)
    (ell : ℕ) {t : ℝ}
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
    (N : Matrix ι ι ℂ) (ell : ℕ) (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) (i j : ι) :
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
def normalizedPrimitive (k : ℝ) (β : ℂ) (N : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  if β.re < 0 then primitiveAtTop k (exponentBlock β N) y
  else primitiveAtOne k (exponentBlock β N) y

/-- The normalized second mode for the chosen exponent block. -/
def normalizedSecondMode (k : ℝ) (β : ℂ) (N : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  secondMode (exponentBlock β N) (normalizedPrimitive k β N) y

theorem normalizedSecondMode_def (k : ℝ) (β : ℂ) (N : Matrix ι ι ℂ) (y : ℝ) :
    normalizedSecondMode k β N y =
      firstMode (exponentBlock β N) y * normalizedPrimitive k β N y := by
  rw [normalizedSecondMode, secondMode_def]

@[simp] theorem normalizedPrimitive_of_re_neg {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Matrix ι ι ℂ) (y : ℝ) :
    normalizedPrimitive k β N y = primitiveAtTop k (exponentBlock β N) y := by
  simp only [normalizedPrimitive, ite_eq_left hβ]

@[simp] theorem normalizedPrimitive_of_re_nonneg {k : ℝ} {β : ℂ} (hβ : 0 ≤ β.re)
    (N : Matrix ι ι ℂ) (y : ℝ) :
    normalizedPrimitive k β N y = primitiveAtOne k (exponentBlock β N) y := by
  simp only [normalizedPrimitive, ite_eq_right (not_lt.mpr hβ)]

/-- For negative real part, the normalized second mode is the general second mode built from the
tail primitive. -/
@[simp] theorem normalizedSecondMode_of_re_neg {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Matrix ι ι ℂ) (y : ℝ) :
    normalizedSecondMode k β N y =
      secondMode (exponentBlock β N) (primitiveAtTop k (exponentBlock β N)) y := by
  rw [normalizedSecondMode_def, secondMode_def, normalizedPrimitive_of_re_neg hβ]

/-- For nonnegative real part, the normalized second mode is the general second mode built from
the height-one primitive. -/
@[simp] theorem normalizedSecondMode_of_re_nonneg {k : ℝ} {β : ℂ} (hβ : 0 ≤ β.re)
    (N : Matrix ι ι ℂ) (y : ℝ) :
    normalizedSecondMode k β N y =
      secondMode (exponentBlock β N) (primitiveAtOne k (exponentBlock β N)) y := by
  rw [normalizedSecondMode_def, secondMode_def, normalizedPrimitive_of_re_nonneg hβ]

/-- For negative real part, the normalized primitive tends to zero at infinity. -/
theorem tendsto_normalizedPrimitive_atTop {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Matrix ι ι ℂ) : Tendsto (normalizedPrimitive k β N) atTop (𝓝 0) := by
  have hfun : normalizedPrimitive k β N = primitiveAtTop k (exponentBlock β N) :=
    funext (normalizedPrimitive_of_re_neg hβ N)
  rw [hfun]
  exact tendsto_primitiveAtTop_atTop k (exponentBlock β N)

/-- Under the nilpotence bound, every entry of the normalized primitive differentiates to the
corresponding reduction-kernel entry at positive heights. -/
theorem hasDerivAt_normalizedPrimitive_apply (k : ℝ) (β : ℂ) (N : Matrix ι ι ℂ) (ell : ℕ)
    (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ normalizedPrimitive k β N t i j)
      (reductionKernel k (exponentBlock β N) y i j) y := by
  by_cases hβ : β.re < 0
  · simpa only [normalizedPrimitive_of_re_neg hβ] using!
      hasDerivAt_primitiveAtTop_apply k (exponentBlock β N)
        (fun _ ht ↦ integrableOn_reductionKernel_exponentBlock_apply hβ N ell hN ht) hy i j
  · simpa only [normalizedPrimitive_of_re_nonneg (not_lt.mp hβ)] using
      hasDerivAt_primitiveAtOne_apply k (exponentBlock β N) hy i j

/-- Under the nilpotence bound, the exponent matrix commutes with the normalized primitive at
positive heights. -/
theorem commute_normalizedPrimitive (k : ℝ) (β : ℂ) (N : Matrix ι ι ℂ) (ell : ℕ)
    (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) :
    Commute (exponentBlock β N) (normalizedPrimitive k β N y) := by
  by_cases hβ : β.re < 0
  · rw [normalizedPrimitive_of_re_neg hβ]
    exact commute_primitiveAtTop k (exponentBlock β N)
      (integrableOn_reductionKernel_exponentBlock_apply hβ N ell hN hy)
  · rw [normalizedPrimitive_of_re_nonneg (not_lt.mp hβ)]
    exact commute_primitiveAtOne k (exponentBlock β N) hy

@[simp] theorem normalizedSecondMode_height_one_of_re_nonneg (k : ℝ) {β : ℂ}
    (hβ : 0 ≤ β.re) (N : Matrix ι ι ℂ) : normalizedSecondMode k β N 1 = 0 := by
  simp [normalizedSecondMode, secondMode_def, normalizedPrimitive_of_re_nonneg hβ]

/-- Under the nilpotence bound, every entry of the normalized second mode has the derivative
specified by `secondModeDeriv` at positive heights. -/
theorem hasDerivAt_normalizedSecondMode_apply (k : ℝ) (β : ℂ) (N : Matrix ι ι ℂ) (ell : ℕ)
    (hN : N ^ ell = 0) {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ normalizedSecondMode k β N t i j)
      (secondModeDeriv k (exponentBlock β N) (normalizedPrimitive k β N y) y i j) y := by
  simpa only [normalizedSecondMode, secondMode_def] using!
    hasDerivAt_firstMode_mul_apply k (exponentBlock β N)
      (hasDerivAt_normalizedPrimitive_apply k β N ell hN hy) i j

end ParabolicFundamentalModes
end TauCeti
