/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.InitialData.Basic
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cotangent
import TauCeti.LinearAlgebra.BilinearForm.Trace.Scaling

/-!
# Scaling and time reversal of initial data sets

For a constant `c ≠ 0`, the data `(c² g, c k)` are the rescaling of an initial data set `(g, k)`.
For `c > 0` these are the data induced on the same hypersurface when the spacetime metric is
multiplied by `c²`; for `c = -1` they are `(g, -k)`, the data for the opposite time orientation.
Under this change

`tr k ↦ c⁻¹ tr k`, `|k|² ↦ c⁻² |k|²`, `μ ↦ c⁻² μ`, `J ↦ c⁻¹ J` and `|J|_g ↦ c⁻² |J|_g`,

so that the dominant energy condition, and being time-symmetric, maximal or CMC, do not change, and
a cosmological constant `Λ` becomes `c⁻² Λ`.

## Main definitions and results

* `TauCeti.InitialDataSet.rescale`: the data `(c² g, c k)`.
* `InitialDataSet.energyDensity_rescale`, `InitialDataSet.momentumDensity_rescale`,
  `InitialDataSet.momentumDensityNorm_rescale`: the behaviour of the densities.
* `InitialDataSet.isVacuum_rescale_iff`, `InitialDataSet.dominantEnergyCondition_rescale_iff`.
-/

public section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.InitialDataSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (D : InitialDataSet I M) {c : ℝ} (hc : c ≠ 0)

/-- The initial data set `(c² g, c k)` for a constant `c ≠ 0`. For `c = -1` this is `(g, -k)`. -/
def rescale (c : ℝ) (hc : c ≠ 0) : InitialDataSet I M where
  metric := D.metric.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ sq_pos_of_ne_zero hc
  secondFundamentalFormSection := c • D.secondFundamentalFormSection

@[simp]
theorem metric_rescale : (D.rescale c hc).metric =
    D.metric.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ sq_pos_of_ne_zero hc := (rfl)

@[simp]
theorem secondFundamentalForm_rescale (x : M) :
    (D.rescale c hc).secondFundamentalForm x = c • D.secondFundamentalForm x := by
  simp [secondFundamentalForm_def, rescale]

/-- Time reversal is an involution, and more generally rescalings by `c` and `d` compose to the
rescaling by `d c`. -/
@[simp]
theorem rescale_rescale {d : ℝ} (hd : d ≠ 0) :
    (D.rescale c hc).rescale d hd = D.rescale (d * c) (mul_ne_zero hd hc) := by
  ext x v w
  · simp [mul_pow, mul_assoc]
  · simp [mul_assoc]

/-- Rescaling by `1` does not change an initial data set. -/
@[simp]
theorem rescale_one : D.rescale 1 one_ne_zero = D := by
  ext x v w <;> simp

/-- The data `(c² g, c k)` are time-symmetric exactly when `(g, k)` are. -/
@[simp]
theorem isTimeSymmetric_rescale_iff : (D.rescale c hc).IsTimeSymmetric ↔ D.IsTimeSymmetric := by
  rw [isTimeSymmetric_def, isTimeSymmetric_def]
  refine forall_congr' fun x ↦ ?_
  rw [secondFundamentalForm_rescale]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext v w
  · simpa [hc] using congr($h v w)
  · simp [h]

variable [FiniteDimensional ℝ E]

/-- The mean curvature of `(c² g, c k)` is `c⁻¹` times that of `(g, k)`. -/
@[simp]
theorem meanCurvature_rescale (x : M) :
    (D.rescale c hc).meanCurvature x = c⁻¹ * D.meanCurvature x := by
  have hg : ((D.rescale c hc).metric.toNondegenerateMetric x).toBilinForm =
      c ^ 2 • (D.metric.toNondegenerateMetric x).toBilinForm := by
    rw [metric_rescale, ContMDiffRiemannianMetric.toNondegenerateMetric_rescale,
      ContMDiffNondegenerateMetric.toBilinForm_rescale]
  have hk : ((D.rescale c hc).secondFundamentalForm x).toBilinForm =
      c • (D.secondFundamentalForm x).toBilinForm := by
    ext v w
    simp
  simp only [meanCurvature_def, hg, hk]
  rw [LinearMap.BilinForm.traceOf_smul_left (D.metric.toNondegenerateMetric.nondegenerate x),
    map_smul, smul_eq_mul, smul_eq_mul]
  field_simp

/-- The squared norm of the 2-tensor of `(c² g, c k)` is `c⁻²` times that of `(g, k)`. -/
@[simp]
theorem normSqSecondFundamentalForm_rescale (x : M) :
    (D.rescale c hc).normSqSecondFundamentalForm x =
      (c ^ 2)⁻¹ * D.normSqSecondFundamentalForm x := by
  have hinv : (D.rescale c hc |>.metric.toNondegenerateMetric x).inverse ∘L
      (D.rescale c hc).secondFundamentalForm x =
      c⁻¹ • ((D.metric.toNondegenerateMetric x).inverse ∘L D.secondFundamentalForm x) := by
    have h : (D.rescale c hc).metric.toNondegenerateMetric x =
        c ^ 2 • D.metric.toNondegenerateMetric x := by
      rw [metric_rescale, ContMDiffRiemannianMetric.toNondegenerateMetric_rescale,
        ContMDiffNondegenerateMetric.rescale_apply_eq_smul]
    rw [h, ContinuousLinearMap.inverse_smul, secondFundamentalForm_rescale]
    ext v
    simp [smul_smul, sq, hc]
  rw [normSqSecondFundamentalForm_eq_trace, normSqSecondFundamentalForm_eq_trace, hinv]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul]
  ring

/-- The data `(c² g, c k)` are maximal exactly when `(g, k)` are. -/
@[simp]
theorem isMaximal_rescale_iff : (D.rescale c hc).IsMaximal ↔ D.IsMaximal := by
  simp [isMaximal_def, hc]

/-- The data `(c² g, c k)` have constant mean curvature exactly when `(g, k)` do. -/
@[simp]
theorem isCMC_rescale_iff : (D.rescale c hc).IsCMC ↔ D.IsCMC := by
  rw [isCMC_def, isCMC_def]
  refine ⟨fun ⟨τ, h⟩ ↦ ⟨c * τ, fun x ↦ ?_⟩, fun ⟨τ, h⟩ ↦ ⟨c⁻¹ * τ, fun x ↦ ?_⟩⟩
  · rw [← h x, meanCurvature_rescale, mul_inv_cancel_left₀ hc]
  · rw [meanCurvature_rescale, h x]

variable [T2Space M]

/-- The energy density of `(c² g, c k)` is `c⁻²` times that of `(g, k)`. -/
@[simp]
theorem energyDensity_rescale (x : M) :
    (D.rescale c hc).energyDensity x = (c ^ 2)⁻¹ * D.energyDensity x := by
  rw [energyDensity_eq, energyDensity_eq, meanCurvature_rescale,
    normSqSecondFundamentalForm_rescale, metric_rescale,
    D.metric.scalarCurvature_rescale_const (sq_pos_of_ne_zero hc)]
  ring

/-- The momentum density of `(c² g, c k)` is `c⁻¹` times that of `(g, k)`. -/
@[simp]
theorem momentumDensity_rescale (x : M) :
    (D.rescale c hc).momentumDensity x = c⁻¹ • D.momentumDensity x := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hmean : (D.rescale c hc).meanCurvature = fun x ↦ c⁻¹ * D.meanCurvature x :=
    funext (D.meanCurvature_rescale hc)
  have hk : (D.rescale c hc).secondFundamentalForm = c • D.secondFundamentalForm :=
    funext (D.secondFundamentalForm_rescale hc)
  have hcov ⦃Y : Π y : M, TangentSpace I y⦄ (hY : MDiffAt (T% Y) x) :
      ((D.rescale c hc).metric.leviCivitaConnection) Y x = (D.metric.leviCivitaConnection) Y x := by
    rw [metric_rescale, ContMDiffRiemannianMetric.leviCivitaConnection_def,
      ContMDiffRiemannianMetric.leviCivitaConnection_def]
    exact D.metric.leviCivitaConnection_rescale_const_apply (by simp) hc2 hY
  -- The divergence and the differential of the trace both scale by `c⁻¹`.
  have hdiv : (D.rescale c hc).metric.toNondegenerateMetric.divergenceBilinearTensor
      (D.rescale c hc).metric.leviCivitaConnection (D.rescale c hc).secondFundamentalForm x =
      c⁻¹ • D.metric.toNondegenerateMetric.divergenceBilinearTensor
        D.metric.leviCivitaConnection D.secondFundamentalForm x := by
    have hcoef : c * (c ^ 2)⁻¹ = c⁻¹ := by field_simp
    rw [ContMDiffNondegenerateMetric.divergenceBilinearTensor_congr _ _ _ hcov, hk]
    simp only [metric_rescale, ContMDiffRiemannianMetric.toNondegenerateMetric_rescale,
      ContMDiffNondegenerateMetric.divergenceBilinearTensor_rescale,
      ContMDiffNondegenerateMetric.divergenceBilinearTensor_const_smul, smul_smul, hcoef]
  have hd : mvfderiv I (D.rescale c hc).meanCurvature x = c⁻¹ • mvfderiv I D.meanCurvature x := by
    rw [hmean, mvfderiv_fun_mul mdifferentiableAt_const
      (D.contMDiff_meanCurvature.mdifferentiableAt (by simp)), mvfderiv_const]
    simp
  rw [momentumDensity_eq, momentumDensity_eq, hdiv, hd, smul_sub]

/-- The norm of the momentum density of `(c² g, c k)`, with respect to `c² g`, is `c⁻²` times that
of `(g, k)`. -/
@[simp]
theorem momentumDensityNorm_rescale (x : M) :
    (D.rescale c hc).momentumDensityNorm x = (c ^ 2)⁻¹ * D.momentumDensityNorm x := by
  have hnorm := D.metric.norm_covector_rescale (f := fun _ ↦ c ^ 2) contMDiff_const
    (fun _ ↦ sq_pos_of_ne_zero hc) x (c⁻¹ • D.momentumDensity x)
  rw [momentumDensityNorm_def, momentumDensityNorm_def, metric_rescale, momentumDensity_rescale,
    hnorm]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  rw [CotangentBundle.norm_smul_snd c⁻¹ ⟨x, D.momentumDensity x⟩]
  have hcoef : (√(c ^ 2))⁻¹ * ‖c⁻¹‖ = (c ^ 2)⁻¹ := by
    rw [Real.sqrt_sq_eq_abs, norm_inv, Real.norm_eq_abs, ← mul_inv, abs_mul_abs_self, sq]
  linear_combination ‖D.momentumDensity x‖ * hcoef

/-- The data `(c² g, c k)` solve the vacuum constraint equations with cosmological constant `Λ`
exactly when `(g, k)` solve those with cosmological constant `c² Λ`. -/
@[simp]
theorem isVacuum_rescale_iff (Λ : ℝ) : (D.rescale c hc).IsVacuum Λ ↔ D.IsVacuum (c ^ 2 * Λ) := by
  simp [isVacuum_iff, hc, inv_mul_eq_iff_eq_mul₀]

/-- The dominant energy condition is invariant under rescaling, and under time reversal. -/
@[simp]
theorem dominantEnergyCondition_rescale_iff :
    (D.rescale c hc).DominantEnergyCondition ↔ D.DominantEnergyCondition := by
  simp only [dominantEnergyCondition_def, momentumDensityNorm_rescale, energyDensity_rescale]
  exact forall_congr' fun x ↦ mul_le_mul_iff_right₀ (inv_pos.2 (sq_pos_of_ne_zero hc))

end TauCeti.InitialDataSet
