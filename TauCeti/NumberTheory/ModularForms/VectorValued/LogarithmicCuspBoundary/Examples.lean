/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.LogarithmicCuspBoundary.Basic
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import TauCeti.Analysis.Meromorphic.TrailingCoefficient

/-!
# Boundary behaviour of a two-dimensional Jordan block

The examples exhibit unboundedness, decay under a positive shift and bounded oscillation.
-/

open scoped Topology
open Complex Filter Function ContinuousLinearMap
open TauCeti.Complex.HadamardThreeLines

namespace TauCeti.UpperHalfPlane.LogarithmicCuspBoundaryExamples

noncomputable section

/-- The size-two nilpotent Jordan operator sending `(x, y)` to `(y, 0)`. -/
public def jordanN : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0

@[simp]
public theorem jordanN_apply (x : ℂ × ℂ) : jordanN x = (x.2, 0) :=
  (rfl)

/-- The square of the size-two nilpotent Jordan operator is zero. -/
public theorem jordanN_sq : jordanN ^ 2 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [pow_two, mul_apply_eq_comp]

private theorem smul_jordanN_sq (s : ℂ) : (s • jordanN) ^ 2 = 0 := by
  rw [pow_two, ContinuousLinearMap.mul_def, smul_comp, comp_smul,
    ← ContinuousLinearMap.mul_def, ← pow_two, jordanN_sq]
  ext <;> simp [smul_apply]

private theorem order_const {v : ℂ × ℂ} (hv : v ≠ 0) :
    meromorphicOrderAt (fun _ : ℂ ↦ v) 0 = (0 : ℤ) := by
  classical
  simp [meromorphicOrderAt_const, hv]

/-- The unshifted Jordan block with initial vector `(0, 1)` is unbounded. -/
public theorem not_boundedAtFilter_logarithmicCuspBlock_jordanN_const_zero_one
    {w : ℝ} (hw : 0 < w) :
    ¬ BoundedAtFilter (atImInftyInStrip 0 w)
      (logarithmicCuspBlock w 0 jordanN (fun _ ↦ (0, 1))) := by
  rw [boundedAtFilter_logarithmicCuspBlock_iff analyticAt_const.meromorphicAt
    (order_const (by simp)) hw 0 ⟨2, jordanN_sq⟩ hw.le]
  simp

/-- Normalizing the Jordan generator by `(2πi)⁻¹` gives the coordinate pair `(z / w, 1)`. -/
public theorem logarithmicCuspBlock_inv_two_pi_I_smul_jordanN_apply (w : ℝ) (z : ℂ) :
    logarithmicCuspBlock w 0 ((2 * Real.pi * I : ℂ)⁻¹ • jordanN) (fun _ ↦ (0, 1)) z =
      (z / w, (1 : ℂ)) := by
  rw [logarithmicCuspBlock_apply]
  have hq : Periodic.qParam w (0 * z) = 1 := by simp [Periodic.qParam]
  rw [hq, one_smul]
  have hs : ((2 * Real.pi * I / w) * z) * (2 * Real.pi * I : ℂ)⁻¹ = z / w := by
    simp only [div_eq_mul_inv]
    calc
      _ = ((2 * Real.pi * I : ℂ) * (2 * Real.pi * I : ℂ)⁻¹) * (z * (w : ℂ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  rw [smul_smul, hs, NormedSpace.exp_eq_sum_of_pow_eq_zero ℂ
    (smul_jordanN_sq (z / w))]
  simp [Finset.sum_range_succ, smul_apply, Prod.smul_mk]

/-- The coordinate pair `(z / w, 1)` is unbounded inside the fundamental strip. -/
public theorem not_boundedAtFilter_prodMk_div_one {w : ℝ} (hw : 0 < w) :
    ¬ BoundedAtFilter (atImInftyInStrip 0 w) (fun z : ℂ ↦ (z / w, (1 : ℂ))) := by
  simp_rw [← logarithmicCuspBlock_inv_two_pi_I_smul_jordanN_apply]
  have hN : IsNilpotent ((2 * Real.pi * I : ℂ)⁻¹ • jordanN) :=
    ⟨2, smul_jordanN_sq _⟩
  rw [boundedAtFilter_logarithmicCuspBlock_iff analyticAt_const.meromorphicAt
    (order_const (by simp)) hw 0 hN hw.le]
  simp [Real.pi_ne_zero, Prod.smul_mk]

/-- A constant vector in the kernel yields a bounded unshifted block. -/
public theorem boundedAtFilter_logarithmicCuspBlock_jordanN_const_one_zero (w : ℝ) :
    BoundedAtFilter (atImInftyInStrip 0 w)
      (logarithmicCuspBlock w 0 jordanN (fun _ ↦ (1, 0))) := by
  have h (z : ℂ) : logarithmicCuspBlock w 0 jordanN (fun _ ↦ (1, 0)) z = (1, 0) := by
    simp only [logarithmicCuspBlock_apply]
    set c : ℂ := (2 * Real.pi * I / w) * z
    have hN : IsNilpotent (c • jordanN) := ⟨2, smul_jordanN_sq c⟩
    have hfix : NormedSpace.exp (c • jordanN) ((1, 0) : ℂ × ℂ) = (1, 0) :=
      hN.normedSpace_exp_apply_of_apply_eq_zero (by simp [smul_apply])
    rw [hfix]
    simp [Periodic.qParam]
  rw [funext h]
  exact Asymptotics.isBigO_const_const _ (one_ne_zero : (1 : ℝ) ≠ 0) _

/-- A shift of one half causes the nonconstant Jordan block to tend to zero. -/
public theorem tendsto_logarithmicCuspBlock_one_half_jordanN_zero {w : ℝ} (hw : 0 < w) :
    Tendsto (logarithmicCuspBlock w (1 / 2) jordanN (fun _ ↦ (0, 1)))
      (atImInftyInStrip 0 w) (𝓝 0) := by
  rw [tendsto_logarithmicCuspBlock_zero_iff analyticAt_const.meromorphicAt
    (order_const (by simp)) hw _ ⟨2, jordanN_sq⟩ hw.le]
  norm_num

/-- The shift `i` on a nonzero kernel vector gives a bounded block with no limit. -/
public theorem boundedAtFilter_and_not_exists_tendsto_logarithmicCuspBlock_I_jordanN
    {w : ℝ} (hw : 0 < w) :
    BoundedAtFilter (atImInftyInStrip 0 w)
        (logarithmicCuspBlock w I jordanN (fun _ ↦ (1, 0))) ∧
      ¬ ∃ L, Tendsto (logarithmicCuspBlock w I jordanN (fun _ ↦ (1, 0)))
        (atImInftyInStrip 0 w) (𝓝 L) := by
  have ho := order_const (v := (1, 0)) (by simp)
  have hm : MeromorphicAt (fun _ : ℂ ↦ ((1, 0) : ℂ × ℂ)) 0 :=
    analyticAt_const.meromorphicAt
  rw [boundedAtFilter_logarithmicCuspBlock_iff hm ho hw I ⟨2, jordanN_sq⟩ hw.le]
  simp only [tendsto_logarithmicCuspBlock_iff hm ho hw I ⟨2, jordanN_sq⟩ hw.le]
  simp

end

end TauCeti.UpperHalfPlane.LogarithmicCuspBoundaryExamples
