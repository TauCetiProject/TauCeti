/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StationaryProcess.Periodogram
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener

/-!
# Spectral atoms and time averages of a stationary family

Let `X : ℝ → E` be a stationary family, continuous at `0`, with spectral measure `μ`. An atom of
`μ` at the frequency `ν` is a spectral line: a pure tone `exp (2πiνt) • Z` contained in `X`. This
file recovers the atoms from averages over the observation window `[0, T]` as `T → ∞`.

* `TauCeti.IsInnerStationary.tendsto_average_exp_smul`: for `E` complete, the modulated averages
  `T⁻¹ ∫₀ᵀ exp (-2πiνt) X t dt` converge in norm. Their limit is the image, under the spectral
  isometry, of the indicator of `{ν}` in `L²(μ)`, and its squared norm is `μ({ν})`
  (`TauCeti.IsInnerStationary.norm_spectralIsometry_indicatorConstLp_singleton_sq`).
* `TauCeti.IsInnerStationary.tendsto_average_exp_mul_autocov`: the averages of
  `exp (-2πiνt) C(t)`, with `C` the autocovariance, converge to `μ({ν})`.
* `TauCeti.IsInnerStationary.tendsto_periodogram_div`: the periodogram at `ν`, divided by `T`,
  converges to `μ({ν})`, so it grows linearly in `T` exactly at the atoms.

In particular either average tends to `0` exactly when `ν` is not an atom. At `ν = 0` this is the
mean-square law of large numbers: `T⁻¹ ∫₀ᵀ X t dt` tends to `0` exactly when the Cesàro means of
the autocovariance do (`TauCeti.IsInnerStationary.tendsto_average_zero_iff`).

In the spectral representation the average at `ν` is the function
`η ↦ T⁻¹ ∫₀ᵀ exp (2πi(η - ν)t) dt`, which is bounded by `1` and tends to the indicator of `{ν}`;
dominated convergence gives convergence in `L²(μ)`.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorem 4:7, (4.19) and (4.21), p. 94 (for a spectral distribution that is a step
  function, in angular frequency), and Theorem 2:18(a), p. 54 (the case `ν = 0`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Topology
open scoped InnerProductSpace

namespace TauCeti

namespace IsInnerStationary

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- **Atoms from averages of the autocovariance.** The averages `T⁻¹ ∫₀ᵀ exp (-2πiνt) C(t) dt` of
the autocovariance `C` converge to the spectral mass of `{ν}` as `T → ∞`. -/
theorem tendsto_average_exp_mul_autocov (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (ν : ℝ) :
    Tendsto (fun T : ℝ ↦
        (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) * autocov X t)
      atTop (𝓝 ((spectralMeasure X).real {ν} : ℂ)) := by
  -- Substitute `t ↦ 2πt` in the averages of the characteristic function over `[0, 2πT]`.
  refine ((tendsto_average_cexp_mul_charFun (spectralMeasure X) ν).comp
    (tendsto_id.const_mul_atTop two_pi_pos)).congr fun T ↦ ?_
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := T)
    (fun t : ℝ ↦ cexp (-(ν * t) * I) * charFun (spectralMeasure X) t) (2 * π)
  rw [mul_zero] at h
  simp only [Function.comp_apply, id_eq, ← h, ← hX.autocov_eq_charFun_spectralMeasure hc,
    real_smul, ofReal_mul, mul_inv]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  field_simp
  congr! 5
  push_cast
  ring

/-- The averages of the modulated autocovariance tend to `0` exactly when `ν` is not an atom of
the spectral measure. -/
theorem tendsto_average_exp_mul_autocov_zero_iff (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (ν : ℝ) :
    Tendsto (fun T : ℝ ↦
        (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) * autocov X t) atTop (𝓝 0) ↔
      spectralMeasure X {ν} = 0 := by
  rw [← measureReal_eq_zero_iff, ← ofReal_eq_zero]
  have h := hX.tendsto_average_exp_mul_autocov hc ν
  exact ⟨tendsto_nhds_unique h, fun h0 ↦ h0 ▸ h⟩

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X : ℝ → E}

/-- The image under the spectral isometry of the indicator of `{ν}` has squared norm the spectral
mass of `{ν}`. By `TauCeti.IsInnerStationary.tendsto_average_exp_smul` it is the limit of the
averages of the family modulated by `exp (-2πiνt)`. -/
theorem norm_spectralIsometry_indicatorConstLp_singleton_sq (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (ν : ℝ) :
    ‖hX.spectralIsometry hc (indicatorConstLp 2 (measurableSet_singleton ν)
      (measure_ne_top _ _) 1)‖ ^ 2 = (spectralMeasure X).real {ν} := by
  rw [LinearIsometry.norm_map, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
    norm_one, one_mul, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, sq_sqrt measureReal_nonneg]

/-- **Mean-square convergence of modulated averages.** The averages
`T⁻¹ ∫₀ᵀ exp (-2πiνt) X t dt` converge in norm, as `T → ∞`, to the image of the indicator of `{ν}`
under the spectral isometry. The squared norm of the limit is the spectral mass of `{ν}`
(`TauCeti.IsInnerStationary.norm_spectralIsometry_indicatorConstLp_singleton_sq`). -/
theorem tendsto_average_exp_smul (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (ν : ℝ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) • X t) atTop
      (𝓝 (hX.spectralIsometry hc (indicatorConstLp 2 (measurableSet_singleton ν)
        (measure_ne_top _ _) 1))) := by
  -- In the spectral representation the average has the phase `2π(η - ν)t`, zero only at `η = ν`.
  have h := (tendsto_integral_norm_sq_average_cexp_sub_indicator (spectralMeasure X)
    (g := fun η ↦ 2 * π * (η - ν)) (by fun_prop)).sqrt
  rw [Real.sqrt_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h.congr fun T ↦ ?_)
  obtain ⟨f, hf, hrep⟩ := hX.exists_spectralIsometry_eq_intervalIntegral_exp_smul hc T ν
  rw [← hf, ← Complex.coe_smul, ← map_smul, ← map_sub, LinearIsometry.norm_map,
    ← Real.sqrt_sq (norm_nonneg (_ - _))]
  refine congrArg _ (Lp.norm_sq_eq_integral_of_ae_eq ?_).symm
  refine (Lp.coeFn_sub _ _).trans ((Lp.coeFn_smul _ f).sub indicatorConstLp_coeFn |>.trans ?_)
  filter_upwards [hrep] with η hη
  have hphase (t : ℝ) : 2 * (π : ℂ) * (η - ν) * t = ↑(t * (2 * π * (η - ν))) := by
    push_cast
    ring
  simp only [Pi.sub_apply, Pi.smul_apply, hη, smul_eq_mul, ofReal_inv, hphase]
  simp [Set.indicator_apply, sub_eq_zero, pi_ne_zero]

/-- The limit `Z` of the averages at `ν` carries the tone of `X` at that frequency: its inner
product with `X t` is `exp (2πiνt) μ({ν})`. Hence, when `ν` is an atom, the orthogonal projection
of `X t` onto the line of `Z` is `exp (2πiνt) • Z`. -/
theorem inner_spectralIsometry_indicatorConstLp_singleton (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (ν t : ℝ) :
    ⟪hX.spectralIsometry hc (indicatorConstLp 2 (measurableSet_singleton ν)
      (measure_ne_top _ _) 1), X t⟫_ℂ =
        cexp (2 * π * ν * t * I) * (spectralMeasure X).real {ν} := by
  rw [← hX.spectralIsometry_expLp hc t, LinearIsometry.inner_map_map,
    L2.inner_indicatorConstLp_one,
    setIntegral_congr_ae (g := fun ξ : ℝ ↦ cexp (2 * π * ξ * t * I)) (measurableSet_singleton ν),
    integral_singleton, real_smul, mul_comm]
  filter_upwards [(spectralMeasure X).coeFn_expLp (2 * π * t)] with ξ hξ _
  rw [hξ, Real.inner_apply]
  congr 1
  push_cast
  ring

/-- The averages of `X` modulated by `exp (-2πiνt)` tend to `0` exactly when `ν` is not an atom
of the spectral measure. -/
theorem tendsto_average_exp_smul_zero_iff (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (ν : ℝ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) • X t) atTop
      (𝓝 0) ↔ spectralMeasure X {ν} = 0 := by
  rw [← measureReal_eq_zero_iff, ← hX.norm_spectralIsometry_indicatorConstLp_singleton_sq hc,
    sq_eq_zero_iff, norm_eq_zero]
  have h := hX.tendsto_average_exp_smul hc ν
  exact ⟨tendsto_nhds_unique h, fun h0 ↦ h0 ▸ h⟩

/-- **Mean-square law of large numbers.** The time averages of a stationary family tend to `0` in
norm exactly when the Cesàro means of its autocovariance tend to `0`. -/
theorem tendsto_average_zero_iff (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, X t) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, autocov X t) atTop (𝓝 0) := by
  simpa using (hX.tendsto_average_exp_smul_zero_iff hc 0).trans
    (hX.tendsto_average_exp_mul_autocov_zero_iff hc 0).symm

/-- **Linear growth of the periodogram at an atom.** The periodogram at the frequency `ν` divided
by the observation time `T` converges to the spectral mass of `{ν}` as `T → ∞`. -/
theorem tendsto_periodogram_div (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (ν : ℝ) :
    Tendsto (fun T : ℝ ↦ periodogram X T ν / T) atTop (𝓝 ((spectralMeasure X).real {ν})) := by
  rw [← hX.norm_spectralIsometry_indicatorConstLp_singleton_sq hc]
  refine ((hX.tendsto_average_exp_smul hc ν).norm.pow 2).congr fun T ↦ ?_
  rw [periodogram_def, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
  ring

end IsInnerStationary

end TauCeti
