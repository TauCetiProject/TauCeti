/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Characteristic exponents under the Lindeberg condition

Let `θ i : S i → ℝ` be square integrable for a measure `ν i`, which need not be finite, and let
`i` run along a filter `l`. The characteristic exponent `∫ (e^{iθ} - 1 - iθ) dν` is the logarithm
of the characteristic function of a centred Poisson integral, and more generally of a centred
infinitely divisible law without Gaussian part. The **Lindeberg condition** is
`∫_{ε < |θ i|} |θ i|² dν i → 0` for every `ε > 0`. Under this condition and with bounded second
moments, the difference between the exponent and `-½ ∫ (θ i)² dν i` tends to zero. The proof uses
`|e^{iθ} - 1 - iθ + θ²/2| ≤ min(|θ|³/6, θ²)` below and above the level `ε`.

## Main results

* `MeasureTheory.MemLp.integrable_cexp_sub_taylor`: the second-order Taylor remainder of `e^{iθ}`
  is integrable for square integrable `θ`.
* `MeasureTheory.MemLp.norm_integral_cexp_sub_taylor_le`: its integral is at most `ε ∫ θ² / 6`
  plus the Lindeberg integral at level `ε`.
* `TauCeti.tendsto_lintegral_inner_of_lindeberg`: the Lindeberg condition for vector-valued
  functions `f i` passes to the real functions `⟪t, f i⟫`.
* `TauCeti.tendsto_integral_cexp_sub_taylor_of_lindeberg`: the integrated second-order Taylor
  remainders of `e^{iθ}` tend to zero, when the second moments stay bounded.
* `TauCeti.tendsto_integral_cexp_sub_one_sub_of_lindeberg`: if the second moments tend to `V`, the
  characteristic exponents tend to `-V / 2`.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998, Theorem 1.2 and the Lindeberg condition (1.21), p. 26.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.MemLp

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {θ : S → ℝ}

/-- The second-order Taylor remainder of `e^{iθ}` is integrable for square integrable `θ`; the
measure need not be finite. -/
theorem integrable_cexp_sub_taylor (hθ : MemLp θ 2 ν) :
    Integrable (fun u ↦ Complex.exp (θ u * Complex.I) -
      (1 + θ u * Complex.I - (θ u : ℂ) ^ 2 / 2)) ν := by
  have := hθ.aestronglyMeasurable.aemeasurable
  exact hθ.integrable_sq.mono' (AEMeasurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun u ↦ TauCeti.norm_exp_ofReal_mul_I_sub_le_sq _)

/-- For square integrable `θ` and `ε ≥ 0`, the second-order Taylor remainder of `e^{iθ}` integrates
to at most `ε ∫ θ² / 6` plus the Lindeberg integral `∫_{ε < |θ|} θ²` at level `ε`. -/
theorem norm_integral_cexp_sub_taylor_le (hθ : MemLp θ 2 ν) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ‖∫ u, (Complex.exp (θ u * Complex.I) - (1 + θ u * Complex.I - (θ u : ℂ) ^ 2 / 2)) ∂ν‖ ≤
      ε * (∫ u, θ u ^ 2 ∂ν) / 6 + ∫ u in {u | ε < |θ u|}, θ u ^ 2 ∂ν := by
  have hθm := hθ.aestronglyMeasurable.aemeasurable
  have hset : NullMeasurableSet {u | ε < |θ u|} ν :=
    nullMeasurableSet_lt aemeasurable_const (by fun_prop)
  rw [← integral_indicator₀ hset, ← integral_const_mul, ← integral_div,
    ← integral_add ((hθ.integrable_sq.const_mul _).div_const _)
      (hθ.integrable_sq.indicator₀ hset)]
  refine norm_integral_le_of_norm_le (((hθ.integrable_sq.const_mul _).div_const _).add
    (hθ.integrable_sq.indicator₀ hset)) (ae_of_all _ fun u ↦ ?_)
  by_cases h : ε < |θ u|
  · rw [Set.indicator_of_mem (by exact h)]
    exact (TauCeti.norm_exp_ofReal_mul_I_sub_le_sq (θ u)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [Set.indicator_of_notMem (by simpa using h), add_zero]
    calc _ ≤ |θ u| * θ u ^ 2 / 6 := by
          rw [← sq_abs (θ u), ← pow_succ']
          exact TauCeti.norm_exp_ofReal_mul_I_sub_le_cube (θ u)
      _ ≤ ε * θ u ^ 2 / 6 := by gcongr; exact not_lt.1 h

end MeasureTheory.MemLp

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
  {ν : ∀ i, Measure (S i)} {θ : ∀ i, S i → ℝ}

/-- The Lindeberg condition for vector-valued functions `f i` passes to the real functions
`⟪t, f i⟫`, for every vector `t`. -/
theorem tendsto_lintegral_inner_of_lindeberg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ∀ i, S i → E}
    (hL : ∀ ε > 0, Tendsto (fun i ↦ ∫⁻ u in {u | ε < ‖f i u‖}, ‖f i u‖ₑ ^ 2 ∂ν i) l (𝓝 0))
    (t : E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ ∫⁻ u in {u | ε < |⟪t, f i u⟫_ℝ|}, ‖⟪t, f i u⟫_ℝ‖ₑ ^ 2 ∂ν i) l (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul (a := ‖t‖ₑ ^ 2) (hL (ε / (‖t‖ + 1)) (by positivity))
    (.inr (by finiteness))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  have hsub : {u | ε < |⟪t, f i u⟫_ℝ|} ⊆ {u | ε / (‖t‖ + 1) < ‖f i u‖} := fun u hu ↦ by
    rw [Set.mem_ofPred_eq] at hu ⊢
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [abs_real_inner_le_norm t (f i u), norm_nonneg (f i u)]
  calc _ ≤ ∫⁻ u in {u | ε / (‖t‖ + 1) < ‖f i u‖}, ‖⟪t, f i u⟫_ℝ‖ₑ ^ 2 ∂ν i :=
        lintegral_mono_set hsub
    _ ≤ ∫⁻ u in {u | ε / (‖t‖ + 1) < ‖f i u‖}, ‖t‖ₑ ^ 2 * ‖f i u‖ₑ ^ 2 ∂ν i := by
        gcongr with u
        rw [← mul_pow]
        gcongr
        exact eNorm_inner_le_eNorm t (f i u)
    _ = _ := lintegral_const_mul' _ _ (by finiteness)

/-- **The Lindeberg estimate for characteristic exponents.** If the second moments
`∫ (θ i)² dν i` stay bounded along `l` and the Lindeberg condition holds, the integrated
second-order Taylor remainders of `e^{iθ}` tend to zero. The measures need not be finite. -/
theorem tendsto_integral_cexp_sub_taylor_of_lindeberg (hθ : ∀ᶠ i in l, MemLp (θ i) 2 (ν i))
    {C : ℝ} (hC : ∀ᶠ i in l, ∫ u, θ i u ^ 2 ∂ν i ≤ C)
    (hL : ∀ ε > 0, Tendsto (fun i ↦ ∫⁻ u in {u | ε < |θ i u|}, ‖θ i u‖ₑ ^ 2 ∂ν i) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ u, (Complex.exp (θ i u * Complex.I) -
      (1 + θ i u * Complex.I - (θ i u : ℂ) ^ 2 / 2)) ∂ν i) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun i ↦ ha.trans_le (norm_nonneg _),
    fun a ha ↦ ?_⟩
  -- Choose the level `ε` so that the part below the level is less than `a`.
  set ε := a / (|C| + 1)
  have hε : 0 < ε := by positivity
  have hεC : ε * |C| ≤ a := calc
    ε * |C| ≤ ε * (|C| + 1) := by linarith
    _ = a := div_mul_cancel₀ a (by positivity)
  have hLε := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hL ε hε)
  filter_upwards [hθ, hC, hLε.eventually (gt_mem_nhds (half_pos ha))] with i hi hCi hLi
  have h := hi.norm_integral_cexp_sub_taylor_le hε.le
  have hV : ε * ∫ u, θ i u ^ 2 ∂ν i ≤ ε * |C| := by gcongr; exact hCi.trans (le_abs_self C)
  have hsq : ∫ u in {u | ε < |θ i u|}, θ i u ^ 2 ∂ν i =
      (∫⁻ u in {u | ε < |θ i u|}, ‖θ i u‖ₑ ^ 2 ∂ν i).toReal := by
    simpa using integral_norm_sq_eq_toReal_lintegral_enorm hi.aestronglyMeasurable.restrict
  rw [hsq] at h
  rw [Function.comp_apply] at hLi
  linarith

/-- **Gaussian limit of characteristic exponents.** If the second moments `∫ (θ i)² dν i` tend to
`V` along `l` and the Lindeberg condition holds, the characteristic exponents
`∫ (e^{iθ} - 1 - iθ) dν` tend to `-V / 2`. The measures need not be finite. -/
theorem tendsto_integral_cexp_sub_one_sub_of_lindeberg (hθ : ∀ᶠ i in l, MemLp (θ i) 2 (ν i))
    {V : ℝ} (hV : Tendsto (fun i ↦ ∫ u, θ i u ^ 2 ∂ν i) l (𝓝 V))
    (hL : ∀ ε > 0, Tendsto (fun i ↦ ∫⁻ u in {u | ε < |θ i u|}, ‖θ i u‖ₑ ^ 2 ∂ν i) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ u, (Complex.exp (θ i u * Complex.I) - 1 - θ i u * Complex.I) ∂ν i) l
      (𝓝 (-V / 2)) := by
  have hC : ∀ᶠ i in l, ∫ u, θ i u ^ 2 ∂ν i ≤ V + 1 :=
    (hV.eventually (gt_mem_nhds (lt_add_one V))).mono fun _ ↦ le_of_lt
  have hlim := (tendsto_integral_cexp_sub_taylor_of_lindeberg hθ hC hL).sub
    (((Complex.continuous_ofReal.tendsto V).comp hV).div_const 2)
  rw [zero_sub, ← neg_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [hθ] with i hi
  have hsq : Integrable (fun u ↦ ((θ i u ^ 2 : ℝ) : ℂ) / 2) (ν i) :=
    hi.integrable_sq.ofReal.div_const 2
  rw [Function.comp_apply, ← integral_complex_ofReal, ← integral_div,
    ← integral_sub hi.integrable_cexp_sub_taylor hsq]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by push_cast; ring)

end TauCeti
