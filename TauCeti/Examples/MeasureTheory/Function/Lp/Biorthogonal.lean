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
  have he : (fun t ↦ (Measure.map id γ).endpointRepresentative (id t)) =
      fun t ↦ Real.sign t / √(2 / π) := by
    funext t
    rw [Measure.map_id, Measure.endpointRepresentative_apply]
    simp only [id_eq, RCLike.ofReal_real_eq_id, Real.norm_eq_abs,
      Probability.integral_abs_gaussianReal, NNReal.coe_one, mul_one]
    by_cases ht : t = 0
    · simp [ht]
    have hs : t / |t| = Real.sign t := by
      rw [div_eq_iff (abs_ne_zero.mpr ht), mul_comm, Real.abs_mul_sign]
    rw [div_mul_eq_div_div, hs]
  dsimp only
  constructor
  · simp_rw [smul_smul, ← mul_div_assoc, Real.self_mul_sign]
    rw [integral_smul_const, integral_div, Probability.integral_abs_gaussianReal]
    rw [NNReal.coe_one, mul_one, div_self (by positivity : √(2 / π) ≠ 0), one_smul]
  · have h := (IsGaussian.integrable_id (μ := γ)).eLpNorm_endpointRepresentative hp
    rw [he, (IsGaussian.integrable_id (μ := γ)).eLpNorm_one_eq_ofReal_integral_norm, hm] at h
    rw [eLpNorm_smul_const (fun t ↦ Real.sign t / √(2 / π)) f, h,
      jointDualNorm_gaussianReal_one, ENNReal.div_eq_inv_mul]

end Gaussian

section UnitInterval

local notation "P" => volume.restrict (Ioo (0 : ℝ) 1)

/-- The coordinate on the open unit interval has essential supremum one. -/
theorem eLpNorm_id_top_unitInterval : eLpNorm id ∞ P = 1 := by
  apply le_antisymm
  · rw [eLpNorm_exponent_top aestronglyMeasurable_id, ← ENNReal.ofReal_one]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [Real.norm_eq_abs, abs_of_pos ht.1] using ht.2.le
  · have h : (1 : ℝ) ∈ closure (interior (Ioo (0 : ℝ) 1)) := by
      rw [isOpen_Ioo.interior_eq, closure_Ioo zero_ne_one]
      simp
    simpa using continuousWithinAt_id.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior
      (μ := volume) h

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
  have hpos := (ha.exists_integral_smul_eq_eLpNorm_one_eq_iff
    (by simp [eLpNorm_id_top_unitInterval]) hf).mp
    ⟨F, hF, h, by rw [eLpNorm_id_top_unitInterval, div_one, he]⟩
  refine hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [id_eq, eLpNorm_id_top_unitInterval, ← ofReal_norm,
    Real.norm_eq_abs, abs_of_pos ht.1]
  exact (ENNReal.ofReal_lt_one.mpr ht.2).ne

/-- A density on the last `h` units of the interval, with moment `f` when `0 < h ≤ 1`. -/
def intervalDensity (h : ℝ) (f : StrongDual ℝ X) : ℝ → StrongDual ℝ X :=
  (Ioo (1 - h) 1).indicator fun _ ↦ (h * (1 - h / 2))⁻¹ • f

/-- The density is constant on `(1 - h, 1)` and vanishes elsewhere. -/
theorem intervalDensity_def (h : ℝ) (f : StrongDual ℝ X) :
    intervalDensity h f = (Ioo (1 - h) 1).indicator fun _ ↦ (h * (1 - h / 2))⁻¹ • f := (rfl)

/-- These densities are integrable even when the height is large. -/
theorem integrable_intervalDensity (h : ℝ) (f : StrongDual ℝ X) :
    Integrable (intervalDensity h f) P := by
  rw [intervalDensity_def]
  exact (integrable_const _).indicator measurableSet_Ioo

/-- The total integral is the functional scaled by the reciprocal midpoint. -/
theorem integral_intervalDensity {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1) (f : StrongDual ℝ X) :
    ∫ t, intervalDensity h f t ∂P = (1 - h / 2)⁻¹ • f := by
  have hsub : Ioo (1 - h) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (sub_nonneg.mpr h₁) le_rfl
  rw [intervalDensity_def, integral_indicator_const _ measurableSet_Ioo,
    measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_real_Ioo,
    sub_sub_cancel, max_eq_left h₀.le, mul_inv, ← smul_smul, smul_inv_smul₀ h₀.ne']

/-- Each density represents the same functional for `0 < h ≤ 1`. -/
theorem integral_smul_intervalDensity {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1) (f : StrongDual ℝ X) :
    ∫ t, t • intervalDensity h f t ∂P = f := by
  have hsub : Ioo (1 - h) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (sub_nonneg.mpr h₁) le_rfl
  have hm : (∫ t in Ioo (1 - h) 1, t) = h * (1 - h / 2) := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_id]
    ring
  simp_rw [intervalDensity_def, ← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
    integral_smul_const, hm, smul_inv_smul₀ (mul_pos h₀ (by linarith : 0 < 1 - h / 2)).ne']

/-- The density has cost `‖f‖ / (1 - h / 2)`. -/
theorem eLpNorm_intervalDensity {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1) (f : StrongDual ℝ X) :
    eLpNorm (intervalDensity h f) 1 P = ‖f‖ₑ / ENNReal.ofReal (1 - h / 2) := by
  calc
    _ = ‖∫ t, intervalDensity h f t ∂P‖ₑ := by
      rw [intervalDensity_def, eLpNorm_indicator_const (c := (h * (1 - h / 2))⁻¹ • f)
        measurableSet_Ioo.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
        integral_indicator_const _ measurableSet_Ioo]
      conv_rhs =>
        rw [eNorm_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
          ofReal_measureReal]
      simp [mul_comm]
    _ = _ := by
      have hd : 0 < 1 - h / 2 := by linarith
      rw [integral_intervalDensity h₀ h₁, eNorm_smul, eNorm_inv hd.ne', ← ofReal_norm,
        Real.norm_eq_abs, abs_of_pos hd, ENNReal.div_eq_inv_mul]

/-- The norms of the representatives converge to the dual norm as their supports shrink. -/
theorem tendsto_eLpNorm_intervalDensity (f : StrongDual ℝ X) :
    Tendsto (fun h ↦ eLpNorm (intervalDensity h f) 1 P) (𝓝[>] 0)
      (𝓝 (jointDualNorm (fun _ : Unit ↦ id) ∞ P (fun _ ↦ f))) := by
  have ht : Tendsto (fun h : ℝ ↦ ENNReal.ofReal (1 - h / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun h : ℝ ↦ ENNReal.ofReal (1 - h / 2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun h : ℝ ↦ 1 - h / 2)
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [jointDualNorm_top_unitInterval]
  have hlim := ENNReal.Tendsto.const_mul (a := ‖f‖ₑ) ht.inv (Or.inr eNorm_ne_top)
  rw [inv_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h h₀ h₁
  rw [eLpNorm_intervalDensity h₀ h₁.le f, div_eq_mul_inv (‖f‖ₑ)]

end UnitInterval

end TauCeti.Examples.Biorthogonal
