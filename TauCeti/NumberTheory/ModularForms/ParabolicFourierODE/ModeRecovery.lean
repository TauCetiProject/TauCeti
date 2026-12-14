/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFourierODE.FourierRecovery
import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Matrix.Exponential.ContDiff
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Differentiated parabolic Fourier recovery

This file transports the first two horizontal Fourier derivatives through the inverse gauge and
proves the coefficient differentiation formulas used by the matrix mode equation.  The vertical
coefficient identity is `IsRealAnalytic.integral_coordinate_eq` in the analytic module, and the
entry module combines it with these formulas in `IsRealAnalytic.modeCoeff_isModeSolution`.
-/

public section

noncomputable section

open Complex Filter Laplacian MeasureTheory Set
open scoped ContDiff Interval Matrix Matrix.Norms.Elementwise UpperHalfPlane

namespace TauCeti.ParabolicFourierODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One differentiated positive matrix mode is the inverse common gauge applied to the sum of
the scalar Fourier derivative and the common matrix derivative. -/
theorem modeVelocity_modeMatrix_mulVec (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ)
    (x : ℝ) (u : ι → ℂ) :
    modeVelocity (modeMatrix w A n) x *ᵥ u =
      modeKernel (modeMatrix w A 0) x *ᵥ
        (AddCircle.fourier n (x : AddCircle (w - 0)) •
            ((2 * Real.pi * I * n / w : ℂ) • u) +
          AddCircle.fourier n (x : AddCircle (w - 0)) •
            ((2 * Real.pi * I : ℂ) • (modeMatrix w A 0 *ᵥ u))) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  have hB : c • modeMatrix w A n =
      (2 * (Real.pi : ℂ) * I * (n : ℂ) / (w : ℂ)) • 1 +
        c • modeMatrix w A 0 := by
    simp only [modeMatrix_def, Int.cast_zero, zero_smul, zero_add]
    dsimp only [c]
    module
  simp only [modeVelocity_def]
  rw [modeKernel_modeMatrix_eq w A n x]
  rw [← Matrix.mul_smul, show (2 * (Real.pi : ℂ) * I) = c by rfl, hB]
  rw [AddCircle.fourier_coe_apply]
  push_cast
  simp only [sub_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  module

/-- Two differentiations of a positive matrix mode split into the scalar Fourier acceleration,
the two cross terms, and the common matrix acceleration. -/
theorem modeAcceleration_modeMatrix_mulVec (w : ℝ) (A : Matrix ι ι ℂ) (n : ℤ)
    (x : ℝ) (u : ι → ℂ) :
    modeAcceleration (modeMatrix w A n) x *ᵥ u =
      modeKernel (modeMatrix w A 0) x *ᵥ
        (AddCircle.fourier n (x : AddCircle (w - 0)) •
              ((2 * Real.pi * I * n / w : ℂ) ^ 2 • u) +
          (AddCircle.fourier n (x : AddCircle (w - 0)) •
              (2 * Real.pi * I * n / w : ℂ) • (2 * Real.pi * I : ℂ) •
                (modeMatrix w A 0 *ᵥ u) +
            (AddCircle.fourier n (x : AddCircle (w - 0)) •
                (2 * Real.pi * I * n / w : ℂ) • (2 * Real.pi * I : ℂ) •
                  (modeMatrix w A 0 *ᵥ u) +
              AddCircle.fourier n (x : AddCircle (w - 0)) •
                (2 * Real.pi * I : ℂ) ^ 2 • ((modeMatrix w A 0) ^ 2 *ᵥ u)))) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let d : ℂ := 2 * (Real.pi : ℂ) * I * (n : ℂ) / (w : ℂ)
  let B0 := modeMatrix w A 0
  have hB : c • modeMatrix w A n = d • 1 + c • B0 := by
    simp only [B0, modeMatrix_def, Int.cast_zero, zero_smul, zero_add]
    dsimp only [c, d]
    module
  have hBsq : c ^ 2 • (modeMatrix w A n) ^ 2 =
      (d • 1 + c • B0) * (d • 1 + c • B0) := by
    rw [pow_two, pow_two, ← smul_mul_smul_comm, hB]
  simp only [modeAcceleration_def]
  rw [modeKernel_modeMatrix_eq w A n x]
  rw [show (2 * (Real.pi : ℂ) * I) = c by rfl, ← Matrix.mul_smul, hBsq]
  rw [AddCircle.fourier_coe_apply]
  push_cast
  simp only [sub_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, pow_two]
  dsimp [c, d, B0]
  module

/-- The termwise second derivatives of the positive matrix modes recover the actual horizontal
second derivative on one closed width interval. -/
theorem IsRealAnalytic.hasSum_modeAcceleration_mulVec_modeCoeff_of_mem_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) w) :
    HasSum (fun n : ℤ ↦ modeAcceleration (modeMatrix w A n) x *ᵥ
        modeCoeff w (modeMatrix w A n) F y)
      (horizontalSecondDerivative F y x) := by
  let B0 := modeMatrix w A 0
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let M : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c • B0).mulVecCLM
  let M2 : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c ^ 2 • B0 ^ 2).mulVecCLM
  have hzero := hF.hasSum_fourier_smul_modeCoeff_of_mem_Icc hw hcov hy hx
  have hone := hF.hasSum_fourier_smul_frequency_modeCoeff_of_mem_Icc hw hcov hy hx
  have htwo := hF.hasSum_fourier_smul_frequency_sq_modeCoeff_of_mem_Icc hw hcov hy hx
  have hadd := htwo.add ((hone.mapL M).add ((hone.mapL M).add (hzero.mapL M2)))
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) := (modeKernel B0 x).mulVecCLM
  have hmap := hadd.mapL L
  have hlimit : L (gaugeHorizontalSecondDerivative B0 F y x +
      (M (gaugeHorizontalDerivative B0 F y x) +
        (M (gaugeHorizontalDerivative B0 F y x) + M2 (gaugeIntegrand B0 F y x)))) =
      horizontalSecondDerivative F y x := by
    calc
      _ = modeKernel B0 x *ᵥ
          (gaugeHorizontalSecondDerivative B0 F y x +
            (c • (B0 *ᵥ gaugeHorizontalDerivative B0 F y x) +
              (c • (B0 *ᵥ gaugeHorizontalDerivative B0 F y x) +
                c ^ 2 • (B0 ^ 2 *ᵥ gaugeIntegrand B0 F y x)))) := by
            simp only [L, M, M2, Matrix.mulVecCLM_apply, Matrix.smul_mulVec]
      _ = modeKernel B0 x *ᵥ
          (gaugeKernel B0 x *ᵥ horizontalSecondDerivative F y x) := by
            simp only [gaugeHorizontalSecondDerivative_def, gaugeHorizontalDerivative_def,
              gaugeIntegrand_def]
            simp_rw [gaugeVelocity_mulVec, gaugeAcceleration_mulVec]
            have hcneg : (-2 * (Real.pi : ℂ) * I) = -c := by
              dsimp [c]
              ring
            rw [hcneg]
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              pow_two, Matrix.mul_assoc]
            module
      _ = horizontalSecondDerivative F y x := by
            rw [Matrix.mulVec_mulVec, modeKernel_mul_gaugeKernel, Matrix.one_mulVec]
  rw [hlimit] at hmap
  refine hmap.congr_fun fun n ↦ ?_
  simp only [L, M, M2, B0, c, Matrix.mulVecCLM_apply, Matrix.mulVec_smul,
    Matrix.smul_mulVec]
  exact modeAcceleration_modeMatrix_mulVec w A n x _

/-- The termwise first derivatives of the positive matrix modes recover the actual horizontal
derivative on one closed width interval. -/
theorem IsRealAnalytic.hasSum_modeVelocity_mulVec_modeCoeff_of_mem_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {y : ℝ} (hy : 0 < y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) w) :
    HasSum (fun n : ℤ ↦ modeVelocity (modeMatrix w A n) x *ᵥ
        modeCoeff w (modeMatrix w A n) F y)
      (horizontalDerivative F y x) := by
  let B0 := modeMatrix w A 0
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  have hzero := hF.hasSum_fourier_smul_modeCoeff_of_mem_Icc hw hcov hy hx
  have hone := hF.hasSum_fourier_smul_frequency_modeCoeff_of_mem_Icc hw hcov hy hx
  let M : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c • B0).mulVecCLM
  have hadd := hone.add (hzero.mapL M)
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) := (modeKernel B0 x).mulVecCLM
  have hmap := hadd.mapL L
  have hlimit : L (gaugeHorizontalDerivative B0 F y x +
      M (gaugeIntegrand B0 F y x)) = horizontalDerivative F y x := by
    calc
      L (gaugeHorizontalDerivative B0 F y x + M (gaugeIntegrand B0 F y x)) =
          modeKernel B0 x *ᵥ (gaugeHorizontalDerivative B0 F y x +
            c • (B0 *ᵥ gaugeIntegrand B0 F y x)) := by
              simp only [L, M, Matrix.mulVecCLM_apply, Matrix.smul_mulVec]
      _ = modeKernel B0 x *ᵥ
          (gaugeKernel B0 x *ᵥ horizontalDerivative F y x) := by
            rw [gaugeHorizontalDerivative_def, gaugeVelocity_mulVec, gaugeIntegrand_def]
            have hcneg : (-2 * (Real.pi : ℂ) * I) = -c := by
              dsimp [c]
              ring
            rw [hcneg, neg_smul]
            abel_nf
      _ = horizontalDerivative F y x := by
            rw [Matrix.mulVec_mulVec, modeKernel_mul_gaugeKernel, Matrix.one_mulVec]
  rw [hlimit] at hmap
  refine hmap.congr_fun fun n ↦ ?_
  simp only [L, M, B0, c, Matrix.mulVecCLM_apply,
    Matrix.mulVec_smul, Matrix.smul_mulVec]
  exact modeVelocity_modeMatrix_mulVec w A n x _

/-- The zero-mode kernel has a uniform operator-norm bound on one closed period. -/
private theorem exists_modeKernel_mulVecCLM_norm_bound (B : Matrix ι ι ℂ)
    {w : ℝ} (hw : 0 < w) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) w, ‖(modeKernel B x).mulVecCLM‖ ≤ K := by
  have hL : Continuous (fun x : ℝ ↦ (modeKernel B x).mulVecCLM) :=
    Matrix.continuous_mulVecCLM.comp (modeKernel_contDiff B).continuous
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hL.continuousOn
  exact ⟨K, (norm_nonneg ((modeKernel B 0).mulVecCLM)).trans
    (hK 0 ⟨le_rfl, hw.le⟩), hK⟩

/-- The actual termwise first horizontal derivatives converge uniformly on every closed
positive-height strip over one width interval. -/
theorem IsRealAnalytic.hasSumUniformlyOn_modeVelocity_mulVec_modeCoeff_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦ modeVelocity (modeMatrix w A n) p.1 *ᵥ
        modeCoeff w (modeMatrix w A n) F p.2)
      (fun p ↦ horizontalDerivative F p.2 p.1)
      (Icc (0 : ℝ) w ×ˢ Icc a b) := by
  obtain ⟨C, hC0, hC⟩ :=
    hF.exists_abs_pow_four_mul_norm_modeCoeff_apply_le hw hcov ha
  let B0 := modeMatrix w A 0
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let R : ℝ := 2 * Real.pi / w
  have hR0 : 0 ≤ R := by positivity
  let M : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c • B0).mulVecCLM
  let D : ℝ := ‖M‖
  have hD0 : 0 ≤ D := norm_nonneg M
  obtain ⟨K, hK0, hK⟩ := exists_modeKernel_mulVecCLM_norm_bound B0 hw
  let q : ℤ → ℝ := fun n ↦ K * (R + D) * C / (n : ℝ) ^ 2
  have hq : Summable q := by
    simpa [q, div_eq_mul_inv] using
      (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (K * (R + D) * C)
  refine (HasSumUniformlyOn.of_norm_le_summable_eventually hq ?_).congr_right
    fun p hp ↦ ?_
  -- Away from the zero frequency, fourth-order coefficient decay absorbs the linear mode.
  · filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    intro p hp
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    have hn4 : 0 < |(n : ℝ)| ^ 4 := by positivity
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hcoeff : ‖modeCoeff w (modeMatrix w A n) F p.2‖ ≤ C / |(n : ℝ)| ^ 4 :=
      TauCeti.pi_norm_le_div_of_forall_mul_norm_le hC0 hn4 (hC p.2 hp.2 n)
    let u := modeCoeff w (modeMatrix w A n) F p.2
    let e := AddCircle.fourier n (p.1 : AddCircle (w - 0))
    have he : ‖e‖ = 1 := by
      simp only [e, AddCircle.fourier_apply, Circle.norm_coe]
    have hfreq : ‖(2 * Real.pi * I * n / w : ℂ)‖ = R * |(n : ℝ)| := by
      simpa only [R] using TauCeti.norm_two_pi_I_mul_intCast_div hw n
    have hM : ‖M (e • u)‖ ≤ D * ‖u‖ := by
      calc
        _ ≤ ‖M‖ * ‖e • u‖ := M.le_opNorm (e • u)
        _ = D * ‖u‖ := by rw [norm_smul, he, one_mul]
    -- Bound the frequency term and the fixed zero-mode operator before applying the kernel.
    have hinside : ‖e • ((2 * Real.pi * I * n / w : ℂ) • u) + M (e • u)‖ ≤
        (R * |(n : ℝ)| + D) * ‖u‖ := by
      calc
        _ ≤ ‖e • ((2 * Real.pi * I * n / w : ℂ) • u)‖ + ‖M (e • u)‖ :=
          norm_add_le _ _
        _ ≤ R * |(n : ℝ)| * ‖u‖ + D * ‖u‖ := by
          gcongr
          rw [norm_smul, norm_smul, hfreq, he, one_mul]
        _ = (R * |(n : ℝ)| + D) * ‖u‖ := by ring
    -- Replace the linear frequency growth by a quadratic majorant summable after decay.
    have hu_sq : |(n : ℝ)| ≤ |(n : ℝ)| ^ 2 := by
      simpa [pow_two] using le_mul_of_one_le_right (abs_nonneg (n : ℝ)) hn1
    have hone_sq : (1 : ℝ) ≤ |(n : ℝ)| ^ 2 := hn1.trans hu_sq
    have hfactor : R * |(n : ℝ)| + D ≤ (R + D) * |(n : ℝ)| ^ 2 := by
      calc
        _ ≤ R * |(n : ℝ)| ^ 2 + D * |(n : ℝ)| ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hu_sq hR0)
            (le_mul_of_one_le_right hD0 hone_sq)
        _ = _ := by ring
    rw [modeVelocity_modeMatrix_mulVec w A n p.1 u]
    let Lp : (ι → ℂ) →L[ℂ] (ι → ℂ) := (modeKernel B0 p.1).mulVecCLM
    have hop := Lp.le_opNorm
      (e • ((2 * Real.pi * I * n / w : ℂ) • u) + M (e • u))
    calc
      ‖modeKernel (modeMatrix w A 0) p.1 *ᵥ
          (e • ((2 * Real.pi * I * n / w : ℂ) • u) +
            e • ((2 * Real.pi * I : ℂ) • (modeMatrix w A 0 *ᵥ u)))‖ ≤
          ‖Lp‖ * ‖e • ((2 * Real.pi * I * n / w : ℂ) • u) + M (e • u)‖ := by
            simpa [Lp, M, B0, c, Matrix.mulVec_smul, Matrix.smul_mulVec] using hop
      _ ≤ K * ((R * |(n : ℝ)| + D) * ‖u‖) := by gcongr; exact hK p.1 hp.1
      _ ≤ K * (((R + D) * |(n : ℝ)| ^ 2) * (C / |(n : ℝ)| ^ 4)) := by
        gcongr
      _ = q n := by
        simp only [q, pow_abs]
        rw [abs_of_pos hn2]
        field_simp
        rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
        ring
  -- Pointwise Fourier recovery identifies the sum selected by the M-test.
  · exact (hF.hasSum_modeVelocity_mulVec_modeCoeff_of_mem_Icc hw hcov
      (ha.trans_le hp.2.1) hp.1).tsum_eq

/-- The actual termwise second horizontal derivatives converge uniformly on every closed
positive-height strip over one width interval. -/
theorem IsRealAnalytic.hasSumUniformlyOn_modeAcceleration_mulVec_modeCoeff_of_Icc
    {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F) {w : ℝ} (hw : 0 < w)
    {A : Matrix ι ι ℂ} (hcov : IsParabolicCovariant w A F) {a b : ℝ} (ha : 0 < a) :
    HasSumUniformlyOn
      (fun (n : ℤ) (p : ℝ × ℝ) ↦ modeAcceleration (modeMatrix w A n) p.1 *ᵥ
        modeCoeff w (modeMatrix w A n) F p.2)
      (fun p ↦ horizontalSecondDerivative F p.2 p.1)
      (Icc (0 : ℝ) w ×ˢ Icc a b) := by
  obtain ⟨C, hC0, hC⟩ := hF.exists_abs_pow_four_mul_norm_modeCoeff_apply_le hw hcov ha
  let B0 := modeMatrix w A 0
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let R : ℝ := 2 * Real.pi / w
  let M : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c • B0).mulVecCLM
  let M2 : (ι → ℂ) →L[ℂ] (ι → ℂ) := (c ^ 2 • B0 ^ 2).mulVecCLM
  let D : ℝ := ‖M‖
  let E : ℝ := ‖M2‖
  have hE0 : 0 ≤ E := norm_nonneg M2
  obtain ⟨K, hK0, hK⟩ := exists_modeKernel_mulVecCLM_norm_bound B0 hw
  let Q : ℝ := R ^ 2 + 2 * D * R + E
  let q : ℤ → ℝ := fun n ↦ K * Q * C / (n : ℝ) ^ 2
  have hq : Summable q := by
    simpa [q, div_eq_mul_inv] using
      (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (K * Q * C)
  refine (HasSumUniformlyOn.of_norm_le_summable_eventually hq ?_).congr_right
    fun p hp ↦ ?_
  -- Away from zero, fourth-order coefficient decay absorbs the quadratic acceleration.
  · filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    intro p hp
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    have hn4 : 0 < |(n : ℝ)| ^ 4 := by positivity
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hcoeff : ‖modeCoeff w (modeMatrix w A n) F p.2‖ ≤ C / |(n : ℝ)| ^ 4 :=
      TauCeti.pi_norm_le_div_of_forall_mul_norm_le hC0 hn4 (hC p.2 hp.2 n)
    let u := modeCoeff w (modeMatrix w A n) F p.2
    let e := AddCircle.fourier n (p.1 : AddCircle (w - 0))
    let d : ℂ := 2 * Real.pi * I * n / w
    have he : ‖e‖ = 1 := by simp only [e, AddCircle.fourier_apply, Circle.norm_coe]
    have hd : ‖d‖ = R * |(n : ℝ)| := by
      simpa only [d, R] using TauCeti.norm_two_pi_I_mul_intCast_div hw n
    have hM (v : ι → ℂ) : ‖M v‖ ≤ D * ‖v‖ := M.le_opNorm v
    have hM2 (v : ι → ℂ) : ‖M2 v‖ ≤ E * ‖v‖ := M2.le_opNorm v
    -- Estimate the scalar square, two mixed operator terms, and fixed square operator.
    have hinside : ‖e • (d ^ 2 • u) +
        (M (e • (d • u)) + (M (e • (d • u)) + M2 (e • u)))‖ ≤
        (R ^ 2 * |(n : ℝ)| ^ 2 + 2 * D * R * |(n : ℝ)| + E) * ‖u‖ := by
      calc
        _ ≤ ‖e • (d ^ 2 • u)‖ +
            (‖M (e • (d • u))‖ + (‖M (e • (d • u))‖ + ‖M2 (e • u)‖)) := by
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              exact norm_add_le _ _
        _ ≤ (R ^ 2 * |(n : ℝ)| ^ 2 +
            (D * (R * |(n : ℝ)|) + (D * (R * |(n : ℝ)|) + E))) * ‖u‖ := by
              have h0 : ‖e • (d ^ 2 • u)‖ = R ^ 2 * |(n : ℝ)| ^ 2 * ‖u‖ := by
                rw [norm_smul, norm_smul, norm_pow, he, one_mul, hd]
                ring
              have h1 : ‖M (e • (d • u))‖ ≤ D * (R * |(n : ℝ)|) * ‖u‖ := by
                calc
                  _ ≤ D * ‖e • (d • u)‖ := hM _
                  _ = _ := by rw [norm_smul, norm_smul, he, one_mul, hd]; ring
              have h2 : ‖M2 (e • u)‖ ≤ E * ‖u‖ := by
                simpa [norm_smul, he] using hM2 (e • u)
              rw [h0]
              calc
                _ ≤ R ^ 2 * |(n : ℝ)| ^ 2 * ‖u‖ +
                    (D * (R * |(n : ℝ)|) * ‖u‖ +
                      (D * (R * |(n : ℝ)|) * ‖u‖ + E * ‖u‖)) :=
                  add_le_add le_rfl (add_le_add h1 (add_le_add h1 h2))
                _ = _ := by ring
        _ = _ := by ring
    -- Dominate every lower-order term by the common quadratic frequency factor.
    have ht_sq : |(n : ℝ)| ≤ |(n : ℝ)| ^ 2 := by
      simpa [pow_two] using le_mul_of_one_le_right (abs_nonneg (n : ℝ)) hn1
    have hone_sq : (1 : ℝ) ≤ |(n : ℝ)| ^ 2 := hn1.trans ht_sq
    have hfactor : R ^ 2 * |(n : ℝ)| ^ 2 + 2 * D * R * |(n : ℝ)| + E ≤
        Q * |(n : ℝ)| ^ 2 := by
      dsimp [Q]
      calc
        _ ≤ R ^ 2 * |(n : ℝ)| ^ 2 + 2 * D * R * |(n : ℝ)| ^ 2 +
            E * |(n : ℝ)| ^ 2 := by
              gcongr
              exact le_mul_of_one_le_right hE0 hone_sq
        _ = _ := by ring
    rw [modeAcceleration_modeMatrix_mulVec w A n p.1 u]
    let Lp : (ι → ℂ) →L[ℂ] (ι → ℂ) := (modeKernel B0 p.1).mulVecCLM
    have hop := Lp.le_opNorm
      (e • (d ^ 2 • u) + (M (e • (d • u)) + (M (e • (d • u)) + M2 (e • u))))
    calc
      _ ≤ ‖Lp‖ * ‖e • (d ^ 2 • u) +
          (M (e • (d • u)) + (M (e • (d • u)) + M2 (e • u)))‖ := by
            simpa [Lp, M, M2, B0, c, d, e, Matrix.mulVec_smul,
              Matrix.smul_mulVec] using hop
      _ ≤ K * ((R ^ 2 * |(n : ℝ)| ^ 2 + 2 * D * R * |(n : ℝ)| + E) * ‖u‖) := by
            gcongr; exact hK p.1 hp.1
      _ ≤ K * ((Q * |(n : ℝ)| ^ 2) * (C / |(n : ℝ)| ^ 4)) := by gcongr
      _ = q n := by
        simp only [q, pow_abs]
        rw [abs_of_pos hn2]
        field_simp
        rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
        ring
  -- Pointwise second-derivative recovery identifies the uniform limit.
  · exact (hF.hasSum_modeAcceleration_mulVec_modeCoeff_of_mem_Icc hw hcov
      (ha.trans_le hp.2.1) hp.1).tsum_eq

/-- The integral formula for the first vertical derivative of a mode coefficient. -/
public def modeCoeffVertical (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) : ι → ℂ :=
  ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeVerticalDerivative B F y x

/-- Equation for the first vertical derivative of a mode coefficient. -/
theorem modeCoeffVertical_def
    (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) :
    modeCoeffVertical w B F y =
      ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeVerticalDerivative B F y x :=
  modeCoeffVertical.eq_def w B F y

/-- The integral formula for the second vertical derivative of a mode coefficient. -/
public def modeCoeffVerticalSecond
    (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) : ι → ℂ :=
  ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeVerticalSecondDerivative B F y x

/-- Equation for the second vertical derivative of a mode coefficient. -/
theorem modeCoeffVerticalSecond_def
    (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (y : ℝ) :
    modeCoeffVerticalSecond w B F y =
      ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeVerticalSecondDerivative B F y x :=
  modeCoeffVerticalSecond.eq_def w B F y

/-- Joint smoothness of the gauged integrand gives smoothness of every coefficient function on
the positive-height half-line.  This is the precise compact-interval parametric-integration step
used when `F` is real analytic. -/
theorem modeCoeff_contDiffOn (w : ℝ) (B : Matrix ι ι ℂ) (F : ℍ → ι → ℂ)
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ gaugeIntegrand B F p.1 p.2)
      (Ioi 0 ×ˢ [[0, w]])) :
    ContDiffOn ℝ ∞ (modeCoeff w B F) (Ioi 0) := by
  have hIntegral : ContDiffOn ℝ ∞
      (fun y ↦ ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x) (Ioi 0) :=
    h.parametric_intervalIntegral isOpen_Ioi
  have hCoeff : modeCoeff w B F =
      fun y ↦ ((w : ℂ)⁻¹) • ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x := by
    funext y
    rw [modeCoeff_def]
  rw [hCoeff]
  exact hIntegral.const_smul ((w : ℂ)⁻¹)

/-- For an actual real-analytic upper-half-plane function, every parabolic Fourier coefficient
is smooth on the positive-height half-line. -/
theorem IsRealAnalytic.modeCoeff_contDiffOn {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) : ContDiffOn ℝ ∞ (modeCoeff w B F) (Ioi 0) :=
  TauCeti.ParabolicFourierODE.modeCoeff_contDiffOn w B F
    (hF.gaugeIntegrand_contDiffOn B w)

/-- Differentiation of an actual coefficient under its defining period integral. -/
theorem IsRealAnalytic.hasDerivAt_modeCoeff {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (modeCoeff w B F) (modeCoeffVertical w B F y) y := by
  have hG : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ gaugeIntegrand B F p.1 p.2) (y, x) := by
    intro x _hx
    have hp : (y, x) ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
      ⟨hy, Set.mem_univ x⟩
    exact ((hF.gaugeIntegrand_contDiffOn_global B).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).of_le (by norm_num)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt (fun t : ℝ ↦ gaugeIntegrand B F t x)
        (gaugeKernel B x *ᵥ verticalDerivative F x y) y :=
    fun x _hx ↦ hF.hasDerivAt_gaugeIntegrand_vertical B x hy
  have hIntegral := hasDerivAt_intervalIntegral_of_contDiffAt hG hd
  convert hIntegral.const_smul ((w : ℂ)⁻¹) using 4
  · ext t i
    simp only [modeCoeff_def, Pi.smul_apply]
  · ext i
    rw [modeCoeffVertical_def]
    simp only [gaugeVerticalDerivative_def]

/-- Differentiation under the period integral a second time. -/
theorem IsRealAnalytic.hasDerivAt_modeCoeffVertical {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (modeCoeffVertical w B F) (modeCoeffVerticalSecond w B F y) y := by
  have hG : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ gaugeVerticalDerivative B F p.1 p.2) (y, x) := by
    intro x _hx
    exact hF.gaugeVerticalDerivative_contDiffAt B hy
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt (fun t : ℝ ↦ gaugeVerticalDerivative B F t x)
        (gaugeVerticalSecondDerivative B F y x) y :=
    fun x _hx ↦ hF.hasDerivAt_gaugeVerticalDerivative B x hy
  have hIntegral := hasDerivAt_intervalIntegral_of_contDiffAt hG hd
  convert hIntegral.const_smul ((w : ℂ)⁻¹) using 4
  · ext t i
    simp only [modeCoeffVertical_def, Pi.smul_apply]
  · ext i
    rw [modeCoeffVerticalSecond_def]

/-- The ordinary first derivative of a mode coefficient is its differentiated integral. -/
theorem IsRealAnalytic.deriv_modeCoeff {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    deriv (modeCoeff w B F) y = modeCoeffVertical w B F y :=
  (hF.hasDerivAt_modeCoeff w B hy).deriv

/-- The ordinary second derivative of a mode coefficient is its twice-differentiated
integral. -/
theorem IsRealAnalytic.second_deriv_modeCoeff {F : ℍ → ι → ℂ} (hF : IsRealAnalytic F)
    (w : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (modeCoeff w B F)) y = modeCoeffVerticalSecond w B F y := by
  have hev : deriv (modeCoeff w B F) =ᶠ[nhds y] modeCoeffVertical w B F := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact hF.deriv_modeCoeff w B ht
  rw [hev.deriv_eq]
  exact (hF.hasDerivAt_modeCoeffVertical w B hy).deriv

end TauCeti.ParabolicFourierODE
