/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Basic.Real.Sign
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
public import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Duality.Attainment
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Attainment and nonattainment for one coefficient

The dual norm of a single coefficient is the infimum of the norms of its representing
densities. At the two endpoints this leads to different behavior.

* For a standard real Gaussian at exponent one, the normalized sign times the functional
  is a representative of smallest essential supremum.
* For the coordinate `t` on the unit interval at exponent infinity, every integrable
  representative of a nonzero functional costs strictly more than its dual norm. Densities
  constant on a shrinking interval next to one and zero elsewhere approach the infimum.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology

namespace TauCeti.Examples.Biorthogonal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Gaussian

local notation "γ" => gaussianReal 0 1

/-- A standard real Gaussian scales the coefficient norm at exponent one by `√(2 / π)`. -/
theorem jointSumNorm_gaussianReal_one (x : X) :
    jointSumNorm (fun _ : Unit ↦ id) 1 γ (fun _ ↦ x) =
      ENNReal.ofReal (√(2 / π)) * ‖x‖ₑ := by
  rw [jointSumNorm_unique, (IsGaussian.integrable_id (μ := γ)).eLpNorm_one_eq_ofReal_integral_norm]
  simp [Real.norm_eq_abs, Probability.integral_abs_gaussianReal]

/-- At exponent one the Gaussian coefficient functional has the reciprocal scaling. -/
theorem jointDualNorm_gaussianReal_one (f : StrongDual ℝ X) :
    jointDualNorm (fun _ : Unit ↦ id) 1 γ (fun _ ↦ f) = ‖f‖ₑ / ENNReal.ofReal (√(2 / π)) := by
  rw [jointDualNorm_unique, (IsGaussian.integrable_id (μ := γ)).eLpNorm_one_eq_ofReal_integral_norm]
  simp [Real.norm_eq_abs, Probability.integral_abs_gaussianReal]

/-- The normalized Gaussian sign represents the functional with exactly its dual norm. -/
theorem gaussianReal_sign_representative (f : StrongDual ℝ X) :
    let F := fun t : ℝ ↦ (Real.sign t / √(2 / π)) • f
    (∫ t, t • F t ∂γ) = f ∧
      eLpNorm F ∞ γ = jointDualNorm (fun _ : Unit ↦ id) 1 γ (fun _ ↦ f) := by
  have hm : (∫ t, ‖id t‖ ∂γ) = √(2 / π) := by
    simp [Real.norm_eq_abs, Probability.integral_abs_gaussianReal]
  have hp : 0 < ∫ t, ‖id t‖ ∂γ := by rw [hm]; positivity
  have he (t : ℝ) : (Measure.map id γ).endpointRepresentative t = Real.sign t / √(2 / π) := by
    rw [Measure.map_id, Measure.endpointRepresentative_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs,
      Probability.integral_abs_gaussianReal, NNReal.coe_one, mul_one]
    by_cases ht : t = 0
    · simp [ht]
    have hs : t / |t| = Real.sign t := by
      rw [div_eq_iff (abs_ne_zero.mpr ht), mul_comm, Real.abs_mul_sign]
    rw [div_mul_eq_div_div, hs]
  dsimp only
  constructor
  · have h := (IsGaussian.integrable_id (μ := γ)).integral_mul_conj_endpointRepresentative hp
    simp only [id_eq, conj_trivial, he] at h
    simp_rw [smul_smul]
    rw [integral_smul_const, h, one_smul]
  · have h := (IsGaussian.integrable_id (μ := γ)).eLpNorm_endpointRepresentative hp
    simp only [id_eq, he] at h
    rw [(IsGaussian.integrable_id (μ := γ)).eLpNorm_one_eq_ofReal_integral_norm, hm] at h
    rw [eLpNorm_smul_const (fun t ↦ Real.sign t / √(2 / π)) f, h,
      jointDualNorm_gaussianReal_one, ENNReal.div_eq_inv_mul]

end Gaussian

section UnitInterval

local notation "P" => volume.restrict (Ioo (0 : ℝ) 1)

/-- The coordinate on the open unit interval has essential supremum one. -/
theorem eLpNorm_id_top_unitInterval : eLpNorm id ∞ P = 1 := by
  simp

/-- The single coefficient `t` gives the ordinary dual norm at exponent infinity. -/
theorem jointDualNorm_top_unitInterval (f : StrongDual ℝ X) :
    jointDualNorm (fun _ : Unit ↦ id) ∞ P (fun _ ↦ f) = ‖f‖ₑ := by
  rw [jointDualNorm_unique, eLpNorm_id_top_unitInterval, div_one]

/-- Every density with nonzero moment has strictly larger norm than the dual norm. -/
theorem jointDualNorm_lt_eLpNorm_one_unitInterval {f : StrongDual ℝ X} (hf : f ≠ 0)
    {F : ℝ → StrongDual ℝ X} (h : ∫ t, t • F t ∂P = f) :
    jointDualNorm (fun _ : Unit ↦ id) ∞ P (fun _ ↦ f) < eLpNorm F 1 P := by
  have ha : MemLp id ∞ P := (memLp_iff_eLpNorm_of_pos (by simp)).mpr
    (eLpNorm_id_top_unitInterval.trans_lt ENNReal.one_lt_top)
  rw [jointDualNorm_top_unitInterval]
  have hle : ‖f‖ₑ ≤ eLpNorm F 1 P := by
    simpa only [id_eq, h, eLpNorm_id_top_unitInterval, one_mul] using
      (enorm_integral_smul_le (a := id) (f := F) (μ := P) (p := ∞) (q := 1))
  refine hle.lt_of_ne fun he ↦ ?_
  have hF : Integrable F P := by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_pos zero_lt_one, ← he]
    exact eNorm_lt_top
  have hpos := (ha.exists_integral_smul_eq_eLpNorm_one_eq_iff (by simp) hf).mp
    ⟨F, hF, h, by rw [eLpNorm_id_top_unitInterval, div_one, he]⟩
  refine hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [id_eq, eLpNorm_id_top_unitInterval, Real.eNorm_of_nonneg ht.1.le]
  exact (ENNReal.ofReal_lt_one.mpr ht.2).ne

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The density with values in a real normed space that is constant on the last `h` units of
the interval and has moment `y` when `0 < h ≤ 1` and the space is complete. -/
def intervalDensity (h : ℝ) (y : E) : ℝ → E :=
  (Ioo (1 - h) 1).indicator fun _ ↦ (h * (1 - h / 2))⁻¹ • y

/-- The density is constant on `(1 - h, 1)` and vanishes elsewhere. -/
theorem intervalDensity_def (h : ℝ) (y : E) :
    intervalDensity h y = (Ioo (1 - h) 1).indicator fun _ ↦ (h * (1 - h / 2))⁻¹ • y := (rfl)

/-- On the last `h` units of the interval the density is its constant value. -/
@[simp] theorem intervalDensity_of_mem {h t : ℝ} (ht : t ∈ Ioo (1 - h) 1) (y : E) :
    intervalDensity h y t = (h * (1 - h / 2))⁻¹ • y := by
  rw [intervalDensity_def, indicator_of_mem ht]

/-- Off the last `h` units of the interval the density vanishes. -/
@[simp] theorem intervalDensity_of_notMem {h t : ℝ} (ht : t ∉ Ioo (1 - h) 1) (y : E) :
    intervalDensity h y t = 0 := by
  rw [intervalDensity_def, indicator_of_notMem ht]

/-- These densities are integrable even when the height is large. -/
theorem integrable_intervalDensity (h : ℝ) (y : E) : Integrable (intervalDensity h y) P := by
  rw [intervalDensity_def]
  exact (integrable_const _).indicator measurableSet_Ioo

/-- The total integral is the moment scaled by the reciprocal midpoint. -/
theorem integral_intervalDensity [CompleteSpace E] {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1) (y : E) :
    ∫ t, intervalDensity h y t ∂P = (1 - h / 2)⁻¹ • y := by
  have hsub : Ioo (1 - h) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (sub_nonneg.mpr h₁) le_rfl
  have hP : Measure.real P (Ioo (1 - h) 1) = h := by
    simp [measureReal_restrict_apply, inter_eq_left.mpr hsub, h₀.le]
  rw [intervalDensity_def, integral_indicator_const _ measurableSet_Ioo, hP]
  rw [mul_inv, mul_smul, smul_inv_smul₀ h₀.ne']

/-- The density has moment `y` for `0 < h ≤ 1`. -/
theorem integral_smul_intervalDensity [CompleteSpace E] {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1)
    (y : E) : ∫ t, t • intervalDensity h y t ∂P = y := by
  have hsub : Ioo (1 - h) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (sub_nonneg.mpr h₁) le_rfl
  have hm : (∫ t in Ioo (1 - h) 1, t) = h * (1 - h / 2) := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_id]
    ring
  simp_rw [intervalDensity_def, ← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
    integral_smul_const, hm, smul_inv_smul₀ (mul_pos h₀ (by linarith : 0 < 1 - h / 2)).ne']

/-- The density has cost `‖y‖ / (1 - h / 2)`. -/
theorem eLpNorm_intervalDensity {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1) (y : E) :
    eLpNorm (intervalDensity h y) 1 P = ‖y‖ₑ / ENNReal.ofReal (1 - h / 2) := by
  have hsub : Ioo (1 - h) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (sub_nonneg.mpr h₁) le_rfl
  have hP : P (Ioo (1 - h) 1) = ENNReal.ofReal h := by
    simp [Measure.restrict_apply, inter_eq_left.mpr hsub]
  have hd : 0 < 1 - h / 2 := by linarith
  have hc : ‖(h * (1 - h / 2))⁻¹‖ₑ * ENNReal.ofReal h = (ENNReal.ofReal (1 - h / 2))⁻¹ := by
    rw [Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_inv_of_pos hd]
    congr 1
    field_simp
  rw [intervalDensity_def, eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet
    one_ne_zero ENNReal.one_ne_top, hP, eNorm_smul, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
    mul_right_comm, hc, ENNReal.div_eq_inv_mul]

end Density

/-- The norms of the representatives converge to the dual norm as their supports shrink. -/
theorem tendsto_eLpNorm_intervalDensity (f : StrongDual ℝ X) :
    Tendsto (fun h ↦ eLpNorm (intervalDensity h f) 1 P) (𝓝[>] 0)
      (𝓝 (jointDualNorm (fun _ : Unit ↦ id) ∞ P (fun _ ↦ f))) := by
  have ht : Tendsto (fun h : ℝ ↦ ENNReal.ofReal (1 - h / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun h : ℝ ↦ ENNReal.ofReal (1 - h / 2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun h : ℝ ↦ 1 - h / 2)
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlim := ENNReal.Tendsto.const_div (a := ‖f‖ₑ) ht (Or.inr eNorm_ne_top)
  rw [div_one] at hlim
  rw [jointDualNorm_top_unitInterval]
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  rw [eLpNorm_intervalDensity hh.1 hh.2 f]

end UnitInterval

end TauCeti.Examples.Biorthogonal
