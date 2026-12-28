/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SecondOrder
public import TauCeti.Probability.Concentration.Poincare.Constant
import TauCeti.Analysis.InnerProductSpace.Projection.DualNorm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Thin-shell variance and radial fluctuations

For an isotropic probability measure in dimension `n`, the squared radius has mean `n`.
Its variance controls both the mean square deviation of the radius from `√n` and the
largest mixed third moment of a unit coordinate with the squared radius. The latter
quantity enters the comparison of the isotropic constant with the thin-shell width.

We use the normalizations of Eldan and Klartag, *Approximately Gaussian marginals and the
hyperplane conjecture*, §1. The comparisons use only moment assumptions. In particular
the Poincaré bound applies without a log-concavity assumption.
-/

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal RealInnerProductSpace

public section

noncomputable section

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Mean square deviation of the squared radius from the real dimension.
In isotropic position this is the variance of the squared radius. As with Lean's real
variance, the value is zero if the defining integrand is not integrable. -/
def thinShellVar (μ : Measure E) : ℝ :=
  ∫ x, (‖x‖ ^ 2 - (finrank ℝ E : ℝ)) ^ 2 ∂μ

theorem thinShellVar_def (μ : Measure E) :
    μ.thinShellVar = ∫ x, (‖x‖ ^ 2 - (finrank ℝ E : ℝ)) ^ 2 ∂μ := (rfl)

theorem thinShellVar_nonneg (μ : Measure E) : 0 ≤ μ.thinShellVar :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Root mean square deviation of the radius from the square root of the dimension. -/
def thinShellWidth (μ : Measure E) : ℝ :=
  Real.sqrt (∫ x, (‖x‖ - Real.sqrt (finrank ℝ E)) ^ 2 ∂μ)

theorem thinShellWidth_def (μ : Measure E) :
    μ.thinShellWidth = Real.sqrt (∫ x, (‖x‖ - Real.sqrt (finrank ℝ E)) ^ 2 ∂μ) := (rfl)

theorem thinShellWidth_nonneg (μ : Measure E) : 0 ≤ μ.thinShellWidth :=
  Real.sqrt_nonneg _

@[simp] theorem thinShellWidth_sq (μ : Measure E) :
    μ.thinShellWidth ^ 2 = ∫ x, (‖x‖ - Real.sqrt (finrank ℝ E)) ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The standard deviation of the radius is at most the thin-shell width. -/
theorem variance_norm_le_thinShellWidth_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : AEStronglyMeasurable (fun x : E ↦ ‖x‖) μ) :
    variance (fun x ↦ ‖x‖) μ ≤ μ.thinShellWidth ^ 2 := by
  rw [thinShellWidth_sq, ← variance_sub_const hm (Real.sqrt (finrank ℝ E))]
  exact variance_le_expectation_sq (hm.sub aestronglyMeasurable_const)

/-- The normalized thin-shell variance controls radial fluctuations even without isotropy. -/
theorem thinShellWidth_sq_le (μ : Measure E) [IsFiniteMeasure μ]
    (hn : 0 < finrank ℝ E) (h4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ) :
    μ.thinShellWidth ^ 2 ≤ μ.thinShellVar / finrank ℝ E := by
  let n : ℝ := finrank ℝ E
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  rw [thinShellWidth_sq, le_div_iff₀ hn', ← integral_mul_const, thinShellVar_def]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (sq_nonneg _) hn'.le)
    (h4.sub (memLp_const n)).integrable_sq (.of_forall fun x ↦ ?_)
  calc
    _ ≤ (‖x‖ - Real.sqrt n) ^ 2 * (‖x‖ + Real.sqrt n) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [Real.sq_sqrt hn'.le, norm_nonneg x, Real.sqrt_nonneg n]) (sq_nonneg _)
    _ = (‖x‖ ^ 2 - n) ^ 2 := by rw [← mul_pow, mul_comm, ← sq_sub_sq, Real.sq_sqrt hn'.le]

end MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Eldan and Klartag's directional thin-shell parameter, the supremum of mixed third
moments over unit directions divided by the square root of the dimension. -/
def MeasureTheory.Measure.directionalThinShellWidth (μ : Measure E) : ℝ :=
  (⨆ u : Metric.sphere (0 : E) 1, ∫ x, ⟪x, (u : E)⟫ * ‖x‖ ^ 2 ∂μ) / Real.sqrt (finrank ℝ E)

theorem MeasureTheory.Measure.directionalThinShellWidth_def (μ : Measure E) :
    μ.directionalThinShellWidth =
      (⨆ u : Metric.sphere (0 : E) 1, ∫ x, ⟪x, (u : E)⟫ * ‖x‖ ^ 2 ∂μ) /
        Real.sqrt (finrank ℝ E) := (rfl)

/-- The directional parameter is the normalized norm of the third moment vector.
This lets one estimate a single mixed moment by the dual norm inequality. -/
theorem MeasureTheory.Measure.directionalThinShellWidth_eq_norm_integral_div
    [CompleteSpace E] {μ : Measure E} (h3 : Integrable (fun x ↦ ‖x‖ ^ 2 • x) μ) :
    μ.directionalThinShellWidth =
      ‖∫ x, ‖x‖ ^ 2 • x ∂μ‖ / Real.sqrt (finrank ℝ E) := by
  rw [Measure.directionalThinShellWidth_def, ← TauCeti.iSup_sphere_inner_eq_norm]
  congr 1
  refine iSup_congr fun u ↦ ?_
  rw [real_inner_comm, ← integral_inner h3]
  simp only [real_inner_smul_right, real_inner_comm (u : E), mul_comm]

namespace TauCeti.IsCenteredWithCovariance

variable {μ : Measure E}

/-- A mixed third moment in any direction is controlled by the thin-shell variance. -/
theorem sq_integral_inner_mul_norm_sq_le [IsFiniteMeasure μ] {S : E →ₗ[ℝ] E}
    (h : IsCenteredWithCovariance id S μ)
    (h4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ) (u : E) :
    (∫ x, ⟪x, u⟫ * ‖x‖ ^ 2 ∂μ) ^ 2 ≤ ⟪u, S u⟫ * μ.thinShellVar := by
  let n : ℝ := finrank ℝ E
  have hu := h.memLp_inner u
  have hcenter : (∫ x, ⟪u, id x⟫ * (‖x‖ ^ 2 - n) ∂μ) = ∫ x, ⟪x, u⟫ * ‖x‖ ^ 2 ∂μ := by
    simp_rw [mul_sub]
    have hi : Integrable (fun x ↦ ⟪u, id x⟫ * ‖x‖ ^ 2) μ := hu.integrable_mul h4
    rw [integral_sub hi ((hu.integrable one_le_two).mul_const n),
      integral_mul_const, h.integral_inner]
    simp only [zero_mul, sub_zero, id_eq, real_inner_comm u]
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hu (h4.sub (memLp_const n))
  rw [Measure.thinShellVar_def]
  simpa only [Pi.sub_apply, hcenter, ← h.inner_apply_self] using hcs

/-- The directional parameter is at most the square root of normalized thin-shell variance. -/
theorem directionalThinShellWidth_le [IsFiniteMeasure μ]
    (h : IsCenteredWithCovariance id LinearMap.id μ)
    (h4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ) :
    μ.directionalThinShellWidth ≤ Real.sqrt (μ.thinShellVar / finrank ℝ E) := by
  rw [Measure.directionalThinShellWidth_def, Real.sqrt_div μ.thinShellVar_nonneg]
  by_cases hn : finrank ℝ E = 0
  · simp [hn]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  have : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  refine div_le_div_of_nonneg_right (ciSup_le fun u ↦ Real.le_sqrt_of_sq_le ?_)
    (Real.sqrt_nonneg _)
  simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
    one_pow, one_mul] using
    h.sq_integral_inner_mul_norm_sq_le h4 (u : E)

variable [FiniteDimensional ℝ E] [IsProbabilityMeasure μ]

/-- In isotropic position the thin-shell variance is the variance of the squared radius. -/
theorem thinShellVar_eq_variance (h : IsCenteredWithCovariance id LinearMap.id μ) :
    μ.thinShellVar = variance (fun x ↦ ‖x‖ ^ 2) μ := by
  have hmean : ∫ x, ‖x‖ ^ 2 ∂μ = (finrank ℝ E : ℝ) := by
    simpa only [id_eq, LinearMap.trace_id] using h.integral_norm_sq
  have hm : AEMeasurable (fun x : E ↦ ‖x‖ ^ 2) μ := h.memLp.norm.aemeasurable.pow_const 2
  rw [Measure.thinShellVar_def, variance_eq_integral hm, hmean]

/-- The optimal Poincaré constant bounds the isotropic thin-shell variance by `4 n C_P`. -/
theorem thinShellVar_le_mul_poincareConstant (h : IsCenteredWithCovariance id LinearMap.id μ) :
    ENNReal.ofReal μ.thinShellVar ≤ 4 * (finrank ℝ E : ℝ≥0∞) * μ.poincareConstant := by
  rw [h.thinShellVar_eq_variance]
  by_cases h4 : MemLp (fun x : E ↦ ‖x‖ ^ 2) 2 μ
  · have hd (x : E) : ‖fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x‖ = 2 * ‖x‖ := by
      simp [norm_smul, innerSL_apply_norm, ← Nat.cast_smul_eq_nsmul ℝ]
    have hmean : ∫ x, ‖x‖ ^ 2 ∂μ = (finrank ℝ E : ℝ) := by
      simpa only [id_eq, LinearMap.trace_id] using h.integral_norm_sq
    by_cases htop : μ.poincareConstant = ⊤
    · by_cases hn : finrank ℝ E = 0
      · have := Module.finrank_zero_iff.mp hn
        simp [Subsingleton.elim _ (0 : E), variance_eq_integral]
      simp [htop, hn]
    have hp := Measure.poincareConstant_le_iff.mp (le_of_eq (ENNReal.coe_toNNReal htop).symm)
    have hbound := hp.apply _ (contDiff_norm_sq ℝ) h4 (by
      simp_rw [hd]
      exact h.memLp.norm.const_mul 2)
    simp_rw [hd] at hbound
    simp only [mul_pow, integral_const_mul, hmean] at hbound
    refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal htop]
    norm_num [ENNReal.ofReal_mul, mul_comm]
  · have hm : AEMeasurable (fun x : E ↦ ‖x‖ ^ 2) μ := h.memLp.norm.aemeasurable.pow_const 2
    rw [variance_of_not_memLp hm.aestronglyMeasurable h4]
    simp

end TauCeti.IsCenteredWithCovariance
