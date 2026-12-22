/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Forcing
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.SequenceValued
import TauCeti.MeasureTheory.Function.Lp.SequenceValued.Integral

/-!
# The half-generator trace of forced diagonal heat in ℓ²

For time-`L²` forcing, the scalar terminal energy gives a summable majorant for the
squares of the response coefficients weighted by the square root of the multiplier.
The resulting trace is continuous in the ℓ² norm and vanishes at the initial time.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open MeasureTheory Set Filter TauCeti.ScalarLinear lp
open scoped Topology ENNReal NNReal Interval lp

namespace TauCeti.Semigroups

variable {iota : Type*}

namespace DiagonalHeat

/-- The explicit heat response coefficient weighted by the square root of its spectral parameter. -/
private def traceCoeff (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ)) (t : ℝ) (i : iota) : ℝ :=
  Real.sqrt (lambda i) * responseCoeff lambda F t i

/-- Each squared trace coefficient is bounded by its total forcing energy. -/
private theorem traceCoeff_sq_le {T t : ℝ} {F : ℝ → ℓ²(iota, ℝ)}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) (i : iota) :
    traceCoeff lambda F t i ^ 2 ≤ ∫ s in Ioc 0 T, F s i ^ 2 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hFi := hF.eval_lp i
  have hprefix : (lambda i : ℝ) * responseCoeff lambda F t i ^ 2 ≤
      ∫ s in (0 : ℝ)..t, F s i ^ 2 := by
    simpa only [responseCoeff_def, zero_pow two_ne_zero, mul_zero, add_zero] using
      spectralMode_trace_energy_le_of_memLp (lambda := (lambda i : ℝ)) (a := 0) (c := 0) ht.1
        (hFi.restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2))
  have hmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall (fun s ↦ sq_nonneg (F s i)))
    (hFi.intervalIntegrable_sq_of_Ioc hT)
  rw [traceCoeff, mul_pow, Real.sq_sqrt (lambda i).coe_nonneg]
  exact hprefix.trans (by
    simpa only [intervalIntegral.integral_of_le hT] using hmono)

/-- The half-generator trace coefficients are square summable at every closed-interval time. -/
private theorem memℓp_traceCoeff {T t : ℝ} {F : ℝ → ℓ²(iota, ℝ)}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) : Memℓp (traceCoeff lambda F t) 2 := by
  apply memℓp_two_iff_summable_sq.mpr
  exact hF.hasSum_integral_sq_eval.summable.of_nonneg_of_le
    (fun i ↦ sq_nonneg (traceCoeff lambda F t i)) (traceCoeff_sq_le hF lambda ht)

/-- Decode the half-generator trace coefficients, with zero off the square-summable domain. -/
private def traceState (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ)) (t : ℝ) : ℓ²(iota, ℝ) :=
  lp.ofCoeffs 2 (traceCoeff lambda F t)

/-- For square-integrable forcing, the trace agrees with its coordinate formula at every time. -/
private theorem traceState_apply {T t : ℝ} {F : ℝ → ℓ²(iota, ℝ)}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) (i : iota) :
    traceState lambda F t i = traceCoeff lambda F t i :=
  lp.ofCoeffs_apply (memℓp_traceCoeff hF lambda ht) i

/-- The pointwise squared trace norm is bounded by total forcing energy at every interval time. -/
private theorem norm_traceState_sq_le {T t : ℝ} {F : ℝ → ℓ²(iota, ℝ)}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖traceState lambda F t‖ ^ 2 ≤ ∫ s, ‖F s‖ ^ 2 ∂(volume.restrict (Ioc 0 T)) := by
  have hsum := hF.hasSum_integral_sq_eval
  rw [lp.norm_sq_eq_tsum_sq, ← hsum.tsum_eq]
  apply Summable.tsum_le_tsum
  · intro i
    rw [traceState_apply hF lambda ht]
    exact traceCoeff_sq_le hF lambda ht i
  · exact memℓp_two_iff_summable_sq.mp (lp.memℓp _)
  · exact hsum.summable

/-- Every half-generator trace coefficient is continuous for merely time-L² forcing. -/
private theorem continuousOn_traceCoeff {T : ℝ} {F : ℝ → ℓ²(iota, ℝ)}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) (lambda : iota → NNReal) (i : iota) :
    ContinuousOn (fun t ↦ traceCoeff lambda F t i) (Icc (0 : ℝ) T) :=
  continuousOn_const.mul (continuousOn_responseCoeff_of_integrableOn
    (hF.integrable (by norm_num)) lambda i)

/-- The half-generator trace is continuous even for merely time-L2 forcing. -/
private theorem continuousOn_traceState {T : ℝ}
    {F : ℝ → ℓ²(iota, ℝ)} (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (lambda : iota → NNReal) :
    ContinuousOn (traceState lambda F) (Icc (0 : ℝ) T) := by
  have hc (i : iota) : ContinuousOn (fun t ↦ traceState lambda F t i) (Icc (0 : ℝ) T) :=
    (continuousOn_traceCoeff hF lambda i).congr
      (fun t ht => traceState_apply hF lambda ht i)
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsum := hF.hasSum_integral_sq_eval.summable.mul_left 4
  have hconv : Tendsto
      (fun s ↦ ∑' i, (traceState lambda F s i - traceState lambda F t i) ^ 2)
      (𝓝[Icc (0 : ℝ) T] t) (𝓝 (∑' _i : iota, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro i
      have hct : Tendsto (fun s ↦ traceState lambda F s i)
          (𝓝[Icc (0 : ℝ) T] t) (𝓝 (traceState lambda F t i)) := hc i t ht
      simpa using (hct.sub (tendsto_const_nhds (x := traceState lambda F t i))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro i
      have hsbound := traceCoeff_sq_le hF lambda hs i
      have htbound := traceCoeff_sq_le hF lambda ht i
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        traceState_apply hF lambda hs, traceState_apply hF lambda ht]
      nlinarith [sq_nonneg (traceCoeff lambda F s i + traceCoeff lambda F t i)]
  have hn : ∀ s : ℝ,
      ‖traceState lambda F s - traceState lambda F t‖ ^ 2 =
        ∑' i, (traceState lambda F s i - traceState lambda F t i) ^ 2 := by
    intro s
    simpa only [FunLike.coe_sub, Pi.sub_apply] using
      lp.norm_sq_eq_tsum_sq (traceState lambda F s - traceState lambda F t)
  simp only [tsum_zero] at hconv
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  simpa only [Function.comp_def, ← hn, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using hsqrt

/-- The constructed half-generator trace has zero initial value. -/
@[simp] private theorem traceState_zero (lambda : iota → NNReal) (F : ℝ → ℓ²(iota, ℝ)) :
    traceState lambda F 0 = 0 := by
  have hz : traceCoeff lambda F 0 = 0 := by
    funext i
    simp [traceCoeff, responseCoeff_def]
  simp only [traceState, hz, lp.ofCoeffs_zero]
end DiagonalHeat

open DiagonalHeat

/-- The Duhamel response weighted by the square root of the diagonal multiplier is a continuous
path in `ℓ²` with zero initial value. Its squared norm at each time is bounded by the forcing
energy integrated up to that time. -/
theorem ContractionSemigroup.ofLpMultiplication_duhamel_exists_continuousOn_halfGeneratorTrace
    (m : iota → ℝ≥0) {T : ℝ} {F : ℝ → ℓ²(iota, ℝ)}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T))) :
    ∃ w : ℝ → ℓ²(iota, ℝ), ContinuousOn w (Icc 0 T) ∧ w 0 = 0 ∧
      ∀ t ∈ Icc 0 T, (∀ i, w t i = Real.sqrt (m i) *
        ((ofLpMultiplication (p := 2) (ENNReal.ofNat_ne_top (n := 2)) m)
          |>.toStronglyContinuousSemigroup.duhamel F t) i) ∧
        ‖w t‖ ^ 2 ≤ ∫ s in Ioc 0 t, ‖F s‖ ^ 2 := by
  by_cases hT : 0 ≤ T
  swap
  · have he : Icc (0 : ℝ) T = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hT)
    exact ⟨0, by simp [he], rfl, by simp [he]⟩
  refine ⟨traceState m F, continuousOn_traceState hF m, by simp, ?_⟩
  intro t ht
  have hFt : MemLp F 2 (volume.restrict (Ioc 0 t)) :=
    hF.restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2)
  refine ⟨?_, norm_traceState_sq_le hFt m ⟨ht.1, le_rfl⟩⟩
  intro i
  rw [traceState_apply hF m ht, traceCoeff,
    responseCoeff_eq_duhamel_apply (ENNReal.ofNat_ne_top (n := 2)) m ht.1
      (hFt.integrable (by norm_num)) i]

end TauCeti.Semigroups
