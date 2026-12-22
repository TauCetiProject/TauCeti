/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.LogarithmicCuspBoundary.Basic

/-!
# Concrete logarithmic cusp-boundary examples

This file exercises the exact boundedness and limit criteria on the two-dimensional Jordan
nilpotent block.
-/

public section

open Filter Function Set Topology
open scoped UpperHalfPlane

namespace TauCeti.UpperHalfPlane.LogarithmicCuspBoundaryExamples

/-- The canonical Laurent germ of a constant vector. -/
@[expose] noncomputable def constantGerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (a : V) : VectorLaurentGerm V where
  poleOrder := 0
  numerator := fun _ ↦ a
  series := constFormalMultilinearSeries ℂ ℂ a
  hasFPowerSeries := hasFPowerSeriesAt_const
  leadingCoeff_ne_zero := by simp

theorem constantGerm_hasNoNegativeCoefficients {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (a : V) :
    (constantGerm a).HasNoNegativeCoefficients := rfl

@[simp] theorem constantGerm_constantCoeff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (a : V) :
    (constantGerm a).constantCoeff = a := by
  change (constantGerm a).series.coeff 0 = a
  simpa [constantGerm] using (constantGerm a).series_coeff_zero

/-- The size-two nilpotent Jordan operator `(x, y) ↦ (y, 0)`. -/
@[expose] noncomputable def jordanN : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0

@[simp] theorem jordanN_apply (x : ℂ × ℂ) : jordanN x = (x.snd, 0) := rfl

theorem jordanN_sq : jordanN ^ 2 = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  simp [pow_two, jordanN]

/-- The genuine size-two unipotent block with initial vector `(0, 1)` is unbounded. -/
theorem unipotent_block_not_isBounded {w : ℝ} (hw : 0 < w) :
    ¬ IsBoundedOnFundamentalStrip w
      (logarithmicCuspBlock w 0 jordanN (constantGerm (0, 1))) := by
  rw [logarithmicCuspBlock_isBounded_iff hw (by norm_num) (by norm_num) jordanN_sq]
  simp

/-- After normalizing the Jordan generator, the actual cusp block is exactly `(z / w, 1)`. -/
theorem coordinate_unipotent_block_apply (w : ℝ) (z : ℍ) :
    logarithmicCuspBlock w 0
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ • jordanN) (constantGerm (0, 1)) z =
      (z.coe / w, (1 : ℂ)) := by
  have hN : (((2 * Real.pi * Complex.I : ℂ)⁻¹ • jordanN) ^ 2) = 0 := by
    letI : IsScalarTower ℂ (ℂ × ℂ →L[ℂ] ℂ × ℂ) (ℂ × ℂ →L[ℂ] ℂ × ℂ) :=
      IsScalarTower.right
    letI : SMulCommClass ℂ (ℂ × ℂ →L[ℂ] ℂ × ℂ) (ℂ × ℂ →L[ℂ] ℂ × ℂ) :=
      Algebra.to_smulCommClass
    rw [smul_pow, jordanN_sq, smul_zero]
  rw [logarithmicCuspBlock_factorization]
  simp only [mul_zero, zero_mul, zero_div, Complex.exp_zero, one_smul]
  rw [nilpotentExponential_apply_eq_sum hN]
  simp [Finset.sum_range_succ, pow_succ, constantGerm, VectorLaurentGerm.toFun_def, jordanN,
    div_eq_mul_inv]
  field_simp [Real.pi_ne_zero]
  rw [Complex.I_sq]
  ring

/-- The actual coordinate function `(z / w, 1)` on the fundamental strip is unbounded. -/
theorem linear_pair_not_isBounded {w : ℝ} (hw : 0 < w) :
    ¬ IsBoundedOnFundamentalStrip w (fun z : ℍ ↦ (z.coe / w, (1 : ℂ))) := by
  have hN : (((2 * Real.pi * Complex.I : ℂ)⁻¹ • jordanN) ^ 2) = 0 := by
    letI : IsScalarTower ℂ (ℂ × ℂ →L[ℂ] ℂ × ℂ) (ℂ × ℂ →L[ℂ] ℂ × ℂ) :=
      IsScalarTower.right
    letI : SMulCommClass ℂ (ℂ × ℂ →L[ℂ] ℂ × ℂ) (ℂ × ℂ →L[ℂ] ℂ × ℂ) :=
      Algebra.to_smulCommClass
    rw [smul_pow, jordanN_sq, smul_zero]
  rw [show (fun z : ℍ ↦ (z.coe / w, (1 : ℂ))) = logarithmicCuspBlock w 0
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • jordanN) (constantGerm (0, 1)) by
    funext z
    exact (coordinate_unipotent_block_apply w z).symm]
  rw [logarithmicCuspBlock_isBounded_iff hw (by norm_num) (by norm_num) hN]
  simp [jordanN]

/-- A constant vector in the nilpotent kernel gives a bounded block. -/
theorem kernel_constant_block_isBounded {w : ℝ} (hw : 0 < w) :
    IsBoundedOnFundamentalStrip w
      (logarithmicCuspBlock w 0 jordanN (constantGerm (1, 0))) := by
  apply logarithmicCuspBlock_isBounded_of_re_eq_zero hw (by simp) jordanN_sq
  · exact constantGerm_hasNoNegativeCoefficients _
  · simp

/-- A positive real scalar shift makes even the nontrivial Jordan polynomial tend to zero. -/
theorem positive_shift_unipotent_block_tendsto_zero {w : ℝ} (hw : 0 < w) :
    TendstoOnFundamentalStrip w
      (logarithmicCuspBlock w (1 / 2 : ℂ) jordanN (constantGerm (0, 1))) 0 := by
  apply logarithmicCuspBlock_tendsto_zero_of_re_pos hw (by norm_num) jordanN_sq
  exact constantGerm_hasNoNegativeCoefficients _

/-- A nonzero purely imaginary scalar shift on a nonzero kernel vector is bounded but has no
height limit. -/
theorem imaginary_shift_kernel_block_bounded_but_no_limit {w : ℝ} (hw : 0 < w) :
    IsBoundedOnFundamentalStrip w
        (logarithmicCuspBlock w Complex.I jordanN (constantGerm (1, 0))) ∧
      ¬ ∃ L, TendstoOnFundamentalStrip w
        (logarithmicCuspBlock w Complex.I jordanN (constantGerm (1, 0))) L := by
  constructor
  · apply logarithmicCuspBlock_isBounded_of_re_eq_zero hw (by simp) jordanN_sq
    · exact constantGerm_hasNoNegativeCoefficients _
    · simp
  · rw [logarithmicCuspBlock_exists_tendsto_iff_of_re_eq_zero hw (by simp) jordanN_sq]
    simp [constantGerm_hasNoNegativeCoefficients]

end TauCeti.UpperHalfPlane.LogarithmicCuspBoundaryExamples
