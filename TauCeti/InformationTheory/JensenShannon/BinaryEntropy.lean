/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.InformationTheory.JensenShannon.Basic
import TauCeti.InformationTheory.JensenShannon.Integral
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Smul

/-!
# The Jensen–Shannon divergence and the binary entropy

The Jensen–Shannon divergence of weight `α` of two probability measures is at most the binary
entropy `h(α)`, and for `0 < α < 1` equality holds exactly when the measures are mutually singular.

The bound is pointwise in the integral formula `TauCeti.jensenShannon_eq_lintegral`. For
`0 < α < 1`, let `u` and `v` be the densities of `μ` and `ν` with respect to `α μ + (1 - α) ν`. As
`u ≤ 1 / α` and `v ≤ 1 / (1 - α)`, the integrand `α u log u + (1 - α) v log v` is at most
`α u log (1 / α) + (1 - α) v log (1 / (1 - α))`, whose integral is `h(α)` for probability measures.

## Main results

* `TauCeti.jensenShannon_le_binEntropy`: `JS_α(μ, ν) ≤ h(α)` for probability measures.
* `TauCeti.jensenShannon_eq_binEntropy_iff`: for `0 < α < 1`, equality holds exactly when the
  probability measures are mutually singular.
* `TauCeti.jensenShannon_dirac_of_ne`: the value `h(α)` for Dirac masses at distinct points.

## References

* J. Lin, *Divergence measures based on the Shannon entropy*, IEEE Transactions on Information
  Theory 37 (1991), 145–151.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {α : ℝ≥0} {μ ν : Measure X}

/-- For `0 < α < 1` and nonnegative `u`, `v` with `α u + (1 - α) v = 1`, the entropy bound
`α u log u + (1 - α) v log v ≤ α u log α⁻¹ + (1 - α) v log (1 - α)⁻¹`. Equality holds exactly if
`u = 0` or `v = 0`. -/
private lemma mul_mul_log_add_le {a u v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : a * u + (1 - a) * v = 1) :
    a * (u * log u) + (1 - a) * (v * log v) ≤ a * u * log a⁻¹ + (1 - a) * v * log (1 - a)⁻¹ ∧
      (a * (u * log u) + (1 - a) * (v * log v) = a * u * log a⁻¹ + (1 - a) * v * log (1 - a)⁻¹ ↔
        u = 0 ∨ v = 0) := by
  have h1 : 0 < 1 - a := sub_pos.2 ha1
  have hau := mul_nonneg ha0.le hu
  have hav := mul_nonneg h1.le hv
  -- The difference of the two sides is the binary entropy of `a u`.
  have key : a * u * log a⁻¹ + (1 - a) * v * log (1 - a)⁻¹ -
      (a * (u * log u) + (1 - a) * (v * log v)) = binEntropy (a * u) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← eq_sub_of_add_eq' h, negMulLog_mul,
      negMulLog_mul]
    simp only [negMulLog, log_inv]
    ring
  refine ⟨sub_nonneg.1 (key ▸ binEntropy_nonneg hau (by linarith)), ?_⟩
  have hv0 : a * u = 1 ↔ v = 0 := by
    rw [← h, left_eq_add, mul_eq_zero, or_iff_right h1.ne']
  rw [eq_comm, ← sub_eq_zero, key, binEntropy_eq_zero, hv0, mul_eq_zero, or_iff_right ha0.ne']

/-- The integral over the mixture `α μ + (1 - α) ν` of `α u log α⁻¹ + (1 - α) v log (1 - α)⁻¹`, with
`u` and `v` the densities of `μ` and `ν`, is the binary entropy of `α` for probability measures. -/
private lemma lintegral_mul_log_inv_eq_binEntropy (hα0 : 0 < α) (hα1 : α < 1) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫⁻ x, ENNReal.ofReal
      (α * (μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal * log (α : ℝ)⁻¹ +
        (1 - α) * (ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal * log (1 - α : ℝ)⁻¹)
          ∂(α • μ + (1 - α) • ν) = ENNReal.ofReal (binEntropy α) := by
  have h0 : 0 < (α : ℝ) := by exact_mod_cast hα0
  have h1 : 0 < (1 - α : ℝ) := sub_pos.2 (by exact_mod_cast hα1)
  have hμ := Measure.absolutelyContinuous_smul_add_smul_left hα0.ne' (1 - α) μ ν
  have hν := Measure.absolutelyContinuous_smul_add_smul_right α (tsub_pos_of_lt hα1).ne' μ ν
  set ξ := α • μ + (1 - α) • ν
  have hlog : 0 ≤ log (α : ℝ)⁻¹ := log_nonneg ((one_le_inv₀ h0).2 (by linarith))
  have hlog' : 0 ≤ log (1 - α : ℝ)⁻¹ := log_nonneg ((one_le_inv₀ h1).2 (by linarith))
  have hint (ρ : Measure X) [IsFiniteMeasure ρ] (c d : ℝ) :
      Integrable (fun x ↦ c * (ρ.rnDeriv ξ x).toReal * d) ξ :=
    (Measure.integrable_toReal_rnDeriv.const_mul c).mul_const d
  refine (ofReal_integral_eq_lintegral_ofReal ((hint μ _ _).add (hint ν _ _))
    (.of_forall fun x ↦ by dsimp only [Pi.zero_apply, Pi.add_apply]; positivity)).symm.trans ?_
  rw [integral_add' (hint μ _ _) (hint ν _ _), binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [integral_mul_const, integral_const_mul, Measure.integral_toReal_rnDeriv hμ,
    Measure.integral_toReal_rnDeriv hν, probReal_univ, mul_one, negMulLog_eq_neg]
  simp only [log_inv, mul_neg]

/-- The Jensen–Shannon divergence of weight `α` of two probability measures is at most the binary
entropy of `α`, hence at most `log 2`. -/
theorem jensenShannon_le_binEntropy (hα : α ≤ 1) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : jensenShannon α μ ν ≤ ENNReal.ofReal (binEntropy α) := by
  rcases eq_zero_or_pos α with rfl | hα0
  · simp
  rcases hα.eq_or_lt with rfl | hα1
  · simp
  rw [jensenShannon_eq_lintegral hα, ← lintegral_mul_log_inv_eq_binEntropy hα0 hα1 μ ν]
  have hsum := Measure.mul_toReal_rnDeriv_add_mul_toReal_rnDeriv_eq_one μ ν α (1 - α)
  rw [NNReal.coe_sub hα, NNReal.coe_one] at hsum
  refine lintegral_mono_ae ?_
  filter_upwards [hsum] with x hx
  exact ENNReal.ofReal_le_ofReal (mul_mul_log_add_le (by exact_mod_cast hα0)
    (by exact_mod_cast hα1) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx).1

/-- For `0 < α < 1`, the Jensen–Shannon divergence of two probability measures is equal to its
upper bound, the binary entropy of `α`, exactly when the measures are mutually singular. -/
theorem jensenShannon_eq_binEntropy_iff (hα0 : 0 < α) (hα1 : α < 1) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    jensenShannon α μ ν = ENNReal.ofReal (binEntropy α) ↔ μ ⟂ₘ ν := by
  have h0 : 0 < (α : ℝ) := by exact_mod_cast hα0
  have h1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hfin := jensenShannon_ne_top α μ ν
  rw [jensenShannon_eq_lintegral hα1.le] at hfin
  have hμ := Measure.absolutelyContinuous_smul_add_smul_left hα0.ne' (1 - α) μ ν
  have hν := Measure.absolutelyContinuous_smul_add_smul_right α (tsub_pos_of_lt hα1).ne' μ ν
  rw [Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or hμ hν, jensenShannon_eq_lintegral hα1.le,
    ← lintegral_mul_log_inv_eq_binEntropy hα0 hα1 μ ν]
  have hsum := Measure.mul_toReal_rnDeriv_add_mul_toReal_rnDeriv_eq_one μ ν α (1 - α)
  rw [NNReal.coe_sub hα1.le, NNReal.coe_one] at hsum
  have hnonneg := ae_nonneg_jensenShannon_integrand hα1.le μ ν
  set ξ := α • μ + (1 - α) • ν
  refine (lintegral_eq_iff_ae_eq_of_ae_le hfin (by fun_prop)
    (hsum.mono fun x hx ↦ ENNReal.ofReal_le_ofReal
      (mul_mul_log_add_le h0 h1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx).1)).trans
    (Filter.eventually_congr ?_)
  filter_upwards [hsum, hnonneg, μ.rnDeriv_lt_top ξ, ν.rnDeriv_lt_top ξ] with x hx h0x hμx hνx
  have hle := mul_mul_log_add_le h0 h1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx
  rw [ENNReal.ofReal_eq_ofReal_iff h0x (h0x.trans hle.1), hle.2,
    ENNReal.toReal_eq_zero_iff, ENNReal.toReal_eq_zero_iff, or_iff_left hμx.ne, or_iff_left hνx.ne]

/-- The Dirac masses at two distinct points have Jensen–Shannon divergence the binary entropy of the
weight, on any measurable space that separates points. -/
theorem jensenShannon_dirac_of_ne [MeasurableSpace.SeparatesPoints X] (hα : α ≤ 1) {x y : X}
    (hxy : x ≠ y) :
    jensenShannon α (.dirac x) (.dirac y) = ENNReal.ofReal (binEntropy α) := by
  rcases eq_zero_or_pos α with rfl | hα0
  · simp
  rcases hα.eq_or_lt with rfl | hα1
  · simp
  rw [jensenShannon_eq_binEntropy_iff hα0 hα1]
  obtain ⟨s, hs, hxs, hys⟩ := MeasurableSpace.exists_measurableSet_of_ne hxy
  exact ⟨sᶜ, hs.compl, by simp [hs.compl, hxs], by simp [hs, hys]⟩

end TauCeti
