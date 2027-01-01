/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SecondOrder
public import TauCeti.Probability.Concentration.Poincare.Constant
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Projection.DualNorm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero
import TauCeti.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Thin-shell variance and radial fluctuations

For an isotropic probability measure in dimension `n`, the squared radius has mean `n`.
With finite fourth moment and positive dimension, its variance controls both the mean
square deviation of the radius from `√n` and the largest mixed third moment of a unit
coordinate with the squared radius. The latter quantity enters the comparison of the
isotropic constant with the thin-shell width. These quantities are invariant under surjective
linear isometries, so they can be computed in any orthonormal basis.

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

@[simp] theorem thinShellVar_nonneg (μ : Measure E) : 0 ≤ μ.thinShellVar :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Root mean square deviation of the radius from the square root of the dimension. -/
def thinShellWidth (μ : Measure E) : ℝ :=
  Real.sqrt (∫ x, (‖x‖ - Real.sqrt (finrank ℝ E)) ^ 2 ∂μ)

theorem thinShellWidth_def (μ : Measure E) :
    μ.thinShellWidth = Real.sqrt (∫ x, (‖x‖ - Real.sqrt (finrank ℝ E)) ^ 2 ∂μ) := (rfl)

@[simp] theorem thinShellWidth_nonneg (μ : Measure E) : 0 ≤ μ.thinShellWidth :=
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

/-- With finite fourth moment and positive dimension, the normalized thin-shell variance
controls radial fluctuations even without isotropy. -/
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

/-- For a probability measure with mean squared radius equal to the dimension `n`, the thin-shell
width is at most `√(2 n)`. -/
theorem thinShellWidth_le_sqrt (μ : Measure E) [IsProbabilityMeasure μ]
    (hmean : ∫ x, ‖x‖ ^ 2 ∂μ = (finrank ℝ E : ℝ)) :
    μ.thinShellWidth ≤ √(2 * finrank ℝ E) := by
  rw [thinShellWidth_def]
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · simp [hn, hmean]
  have h2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    .of_integral_ne_zero (hmean.trans_ne (Nat.cast_ne_zero.2 hn))
  refine Real.sqrt_le_sqrt ?_
  calc ∫ x, (‖x‖ - √(finrank ℝ E)) ^ 2 ∂μ ≤ ∫ x, (‖x‖ ^ 2 + finrank ℝ E) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
          (h2.add (integrable_const _)) (.of_forall fun x ↦ ?_)
        have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))
        nlinarith [mul_nonneg (norm_nonneg x) (Real.sqrt_nonneg (finrank ℝ E))]
    _ = 2 * finrank ℝ E := by
        rw [integral_add h2 (integrable_const _), hmean]
        simp [two_mul]

/-- When the mean squared radius equals the dimension, thin-shell variance is the
variance of the squared radius. -/
theorem thinShellVar_eq_variance (μ : Measure E)
    (hm : AEMeasurable (fun x ↦ ‖x‖ ^ 2) μ)
    (hmean : ∫ x, ‖x‖ ^ 2 ∂μ = (finrank ℝ E : ℝ)) :
    μ.thinShellVar = variance (fun x ↦ ‖x‖ ^ 2) μ := by
  rw [thinShellVar_def, variance_eq_integral hm, hmean]

section Isometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace E]
  [BorelSpace F]

/-- A surjective linear isometry preserves the thin-shell variance. -/
@[simp] theorem thinShellVar_map_linearIsometryEquiv (μ : Measure E) (U : E ≃ₗᵢ[ℝ] F) :
    (μ.map U).thinShellVar = μ.thinShellVar := by
  have hU : MeasurableEmbedding U := U.toHomeomorph.measurableEmbedding
  simp only [thinShellVar_def, hU.integral_map, U.norm_map, U.toLinearEquiv.finrank_eq]

/-- A surjective linear isometry preserves the thin-shell width. -/
@[simp] theorem thinShellWidth_map_linearIsometryEquiv (μ : Measure E) (U : E ≃ₗᵢ[ℝ] F) :
    (μ.map U).thinShellWidth = μ.thinShellWidth := by
  have hU : MeasurableEmbedding U := U.toHomeomorph.measurableEmbedding
  simp only [thinShellWidth_def, hU.integral_map, U.norm_map, U.toLinearEquiv.finrank_eq]

end Isometry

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

/-- A uniform upper bound on mixed third moments in unit directions bounds the
directional width after normalization by the square root of the dimension. -/
theorem MeasureTheory.Measure.directionalThinShellWidth_le_div (μ : Measure E) {C : ℝ}
    (h : ∀ u : E, ‖u‖ = 1 → (∫ x, ⟪x, u⟫ * ‖x‖ ^ 2 ∂μ) ≤ C) :
    μ.directionalThinShellWidth ≤ C / Real.sqrt (finrank ℝ E) := by
  rw [Measure.directionalThinShellWidth_def]
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn | hn
  · simp [hn]
  have := Module.nontrivial_of_finrank_pos hn
  have : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  exact div_le_div_of_nonneg_right
    (ciSup_le fun u ↦ h u (norm_eq_of_mem_sphere u)) (Real.sqrt_nonneg _)

/-- Opposite unit directions give opposite mixed moments, so the width is nonnegative. -/
@[simp] theorem MeasureTheory.Measure.directionalThinShellWidth_nonneg (μ : Measure E) :
    0 ≤ μ.directionalThinShellWidth := by
  rw [Measure.directionalThinShellWidth_def]
  refine div_nonneg ?_ (Real.sqrt_nonneg _)
  cases isEmpty_or_nonempty (Metric.sphere (0 : E) 1) with
  | inl h => exact Real.iSup_nonneg fun u ↦ isEmptyElim u
  | inr h =>
    obtain ⟨u⟩ := h
    apply Real.iSup_nonneg'
    rcases le_total 0 (∫ x, ⟪x, (u : E)⟫ * ‖x‖ ^ 2 ∂μ) with hu | hu
    · exact ⟨u, hu⟩
    · exact ⟨-u, by simpa [inner_neg_right, neg_mul, integral_neg] using hu⟩

/-- A surjective linear isometry preserves the directional thin-shell width. -/
@[simp] theorem MeasureTheory.Measure.directionalThinShellWidth_map_linearIsometryEquiv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace E]
    [BorelSpace F] (μ : Measure E) (U : E ≃ₗᵢ[ℝ] F) :
    (μ.map U).directionalThinShellWidth = μ.directionalThinShellWidth := by
  have hU : MeasurableEmbedding U := U.toHomeomorph.measurableEmbedding
  simp only [Measure.directionalThinShellWidth_def, hU.integral_map, U.norm_map,
    U.toLinearEquiv.finrank_eq]
  congr 1
  let e : Metric.sphere (0 : E) 1 ≃ Metric.sphere (0 : F) 1 :=
    U.toEquiv.subtypeEquiv fun x ↦ by simp
  refine (e.iSup_congr fun u ↦ ?_).symm
  simp [e]

/-- The directional parameter is the normalized norm of the third moment vector.
This lets one estimate a single mixed moment by the dual norm inequality. -/
theorem MeasureTheory.Measure.directionalThinShellWidth_eq_norm_integral_div
    (μ : Measure E) (h3 : Integrable (fun x ↦ ‖x‖ ^ 2 • x) μ) :
    μ.directionalThinShellWidth =
      ‖∫ x, ‖x‖ ^ 2 • x ∂μ‖ / Real.sqrt (finrank ℝ E) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn | hn
  · simp [Measure.directionalThinShellWidth_def, hn]
  have := Module.finite_of_finrank_pos hn
  rw [Measure.directionalThinShellWidth_def, ← TauCeti.iSup_sphere_inner_eq_norm]
  congr 1
  refine iSup_congr fun u ↦ ?_
  rw [real_inner_comm, ← integral_inner h3]
  simp only [real_inner_smul_right, real_inner_comm (u : E), mul_comm]

namespace MeasureTheory.Measure

/-- The mixed third moment in any direction is bounded by the product of its norm,
the square root of the dimension and the directional width. -/
theorem integral_inner_mul_norm_sq_le_norm_mul_sqrt_mul_directionalThinShellWidth
    (μ : Measure E) (hn : 0 < finrank ℝ E) (h3 : Integrable (fun x ↦ ‖x‖ ^ 2 • x) μ)
    (u : E) :
    (∫ x, ⟪x, u⟫ * ‖x‖ ^ 2 ∂μ) ≤
      ‖u‖ * (Real.sqrt (finrank ℝ E) * μ.directionalThinShellWidth) := by
  have := Module.finite_of_finrank_pos hn
  have hn' : 0 < Real.sqrt (finrank ℝ E) := by positivity
  rw [μ.directionalThinShellWidth_eq_norm_integral_div h3, mul_div_cancel₀ _ hn'.ne']
  calc
    _ = ⟪u, ∫ x, ‖x‖ ^ 2 • x ∂μ⟫ := by
      rw [← integral_inner h3]
      simp only [real_inner_smul_right, real_inner_comm u, mul_comm]
    _ ≤ _ := real_inner_le_norm u _

end MeasureTheory.Measure

namespace TauCeti.IsCenteredWithCovariance

variable {μ : Measure E}

/-- With finite fourth moment, the thin-shell variance controls the mixed third moment
in any direction. -/
theorem sq_integral_inner_mul_norm_sq_le [IsFiniteMeasure μ] {S : E →ₗ[ℝ] E}
    (h : IsCenteredWithCovariance id S μ)
    (h4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ) (u : E) :
    (∫ x, ⟪x, u⟫ * ‖x‖ ^ 2 ∂μ) ^ 2 ≤ ⟪u, S u⟫ * μ.thinShellVar := by
  let n : ℝ := finrank ℝ E
  have hu := h.memLp_inner u
  have hcenter : (∫ x, ⟪u, id x⟫ * (‖x‖ ^ 2 - n) ∂μ) = ∫ x, ⟪x, u⟫ * ‖x‖ ^ 2 ∂μ := by
    simpa only [id_eq, real_inner_comm u] using
      integral_mul_sub_const_of_integral_eq_zero (hu.integrable one_le_two)
        (h.integral_inner u) (fun x ↦ ‖x‖ ^ 2) n
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hu (h4.sub (memLp_const n))
  rw [Measure.thinShellVar_def]
  simpa only [Pi.sub_apply, hcenter, ← h.inner_apply_self] using hcs

/-- With finite fourth moment, the directional parameter is at most the square root
of normalized thin-shell variance for a centered measure with identity covariance. -/
theorem directionalThinShellWidth_le [IsFiniteMeasure μ]
    (h : IsCenteredWithCovariance id LinearMap.id μ)
    (h4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ) :
    μ.directionalThinShellWidth ≤ Real.sqrt (μ.thinShellVar / finrank ℝ E) := by
  rw [Real.sqrt_div μ.thinShellVar_nonneg]
  refine μ.directionalThinShellWidth_le_div fun u hu ↦ Real.le_sqrt_of_sq_le ?_
  simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_mul] using
    h.sq_integral_inner_mul_norm_sq_le h4 u

end TauCeti.IsCenteredWithCovariance

/-- For a finite measure with mean squared radius equal to the dimension, the optimal
Poincaré constant bounds the thin-shell variance by `4 n C_P`. -/
theorem MeasureTheory.Measure.thinShellVar_le_mul_poincareConstant (μ : Measure E)
    [IsFiniteMeasure μ]
    (hmean : ∫ x, ‖x‖ ^ 2 ∂μ = (finrank ℝ E : ℝ)) :
    ENNReal.ofReal μ.thinShellVar ≤ 4 * (finrank ℝ E : ℝ≥0∞) * μ.poincareConstant := by
  by_cases hv : μ.thinShellVar = 0
  · simp [hv]
  have hm : AEMeasurable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    by_cases hn : finrank ℝ E = 0
    · simp only [Measure.thinShellVar_def, hn, Nat.cast_zero, sub_zero] at hv
      simpa only [Real.sqrt_sq (sq_nonneg _)] using
        (Integrable.of_integral_ne_zero hv).aemeasurable.sqrt
    exact (Integrable.of_integral_ne_zero (hmean.trans_ne (Nat.cast_ne_zero.mpr hn))).aemeasurable
  rw [μ.thinShellVar_eq_variance hm hmean] at hv ⊢
  by_cases htop : μ.poincareConstant = ⊤
  · have hpos := hm.aestronglyMeasurable.integral_pos_of_nonneg_ae_of_variance_ne_zero
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hv
    rw [hmean] at hpos
    have hn : finrank ℝ E ≠ 0 := by exact_mod_cast hpos.ne'
    simp [htop, hn]
  have h4 := memLp_two_of_variance_ne_zero hm.aestronglyMeasurable hv
  have hnorm : AEMeasurable (fun x : E ↦ ‖x‖) μ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hm.sqrt
  have h2 := (memLp_two_iff_integrable_sq hnorm.aestronglyMeasurable).2 (h4.integrable one_le_two)
  have hp := Measure.poincareConstant_le_iff.mp (le_of_eq (ENNReal.coe_toNNReal htop).symm)
  have hbound := hp.apply _ (contDiff_norm_sq ℝ) h4 (by
    simp_rw [TauCeti.norm_fderiv_norm_sq]
    exact h2.const_mul 2)
  simp_rw [TauCeti.norm_fderiv_norm_sq] at hbound
  simp only [mul_pow, integral_const_mul, hmean] at hbound
  refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal htop]
  norm_num [ENNReal.ofReal_mul, mul_comm]

namespace TauCeti.IsCenteredWithCovariance

variable {μ : Measure E} [FiniteDimensional ℝ E] [IsProbabilityMeasure μ]

/-- In isotropic position in dimension `n` the thin-shell width is at most `√(2 n)`. -/
theorem thinShellWidth_le_sqrt (h : IsCenteredWithCovariance id LinearMap.id μ) :
    μ.thinShellWidth ≤ √(2 * finrank ℝ E) :=
  μ.thinShellWidth_le_sqrt (by simpa using h.integral_norm_sq)

/-- In isotropic position the thin-shell variance is the variance of the squared radius. -/
theorem thinShellVar_eq_variance (h : IsCenteredWithCovariance id LinearMap.id μ) :
    μ.thinShellVar = variance (fun x ↦ ‖x‖ ^ 2) μ := by
  apply μ.thinShellVar_eq_variance (h.memLp.norm.aemeasurable.pow_const 2)
  simpa only [id_eq, LinearMap.trace_id] using h.integral_norm_sq

/-- The optimal Poincaré constant bounds the isotropic thin-shell variance by `4 n C_P`. -/
theorem thinShellVar_le_mul_poincareConstant (h : IsCenteredWithCovariance id LinearMap.id μ) :
    ENNReal.ofReal μ.thinShellVar ≤ 4 * (finrank ℝ E : ℝ≥0∞) * μ.poincareConstant := by
  apply μ.thinShellVar_le_mul_poincareConstant
  simpa only [id_eq, LinearMap.trace_id] using h.integral_norm_sq

end TauCeti.IsCenteredWithCovariance
