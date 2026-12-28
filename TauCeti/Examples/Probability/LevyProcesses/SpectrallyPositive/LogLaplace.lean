/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.LevyTriplet
public import TauCeti.Probability.InfinitelyDivisible.Affine
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.LogLaplace
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet

/-!
# Examples: Laplace exponents of spectrally positive Lévy processes

The Laplace exponent `ψ(s) = log E e^{-s X_1}` for `s ≥ 0`, and its right inverse `Φ(q)` for
`q ≥ 0`, for the standard spectrally positive processes. Here `B` is a Brownian motion with
measurable coordinates.

* For `B t + μ t`, the exponent at time `t` is `t (s² / 2 - μ s)`.
* For `√2 B`, `ψ(s) = s²` and `Φ(q) = √q`.
* For the drift `-c t` with `c > 0`, `ψ(s) = c s` and `Φ(q) = q / c`.
* For `N t - c t`, where `N` is a Poisson process of rate `r` with almost surely càdlàg paths and
  `c > 0`, `ψ(s) = c s + r (e^{-s} - 1)`, and `Φ(0) > 0` if and only if `c < r`. In that case `0`
  is a root of `ψ` but not the largest one.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.SpectrallyPositive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Brownian motion with drift.** At time `t`, the Laplace exponent of `B t + μ t` is
`t (s² / 2 - μ s)`. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (μ : ℝ)
    (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    logLaplace (P.map fun ω ↦ B t ω + μ * t) s = t * (s ^ 2 / 2 - μ * s) := by
  have hL : IsLevyProcess (fun t ω ↦ B t ω + μ * t) P := by
    simpa [add_comm] using (IsLevyProcess.of_isBrownianReal hB hm).affine μ 1
  have hT : HasLevyTriplet (P.map fun ω ↦ B 1 ω + μ * (1 : ℝ≥0)) (.gaussian μ 1) := by
    simpa [add_comm] using hB.hasLevyTriplet_map_const_add_const_mul μ 1
  have hX := (isSpectrallyPositive_iff hL hT).2 (by simp)
  have hψ : tripletLogLaplace (.gaussian μ 1) s = s ^ 2 / 2 - μ * s := by
    simp [tripletLogLaplace_def, neg_add_eq_sub]
  rw [(hX.logLaplace_map_eq hT t hs).2, hψ]

/-- **Brownian motion with variance `2 t`.** For `√2 B`, `ψ(s) = s²` for `s ≥ 0` and `Φ(q) = √q`
for `q ≥ 0`. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    (∀ s, 0 ≤ s → logLaplace (P.map fun ω ↦ √2 * B 1 ω) s = s ^ 2) ∧
      ∀ q, 0 ≤ q → logLaplaceRightInv (P.map fun ω ↦ √2 * B 1 ω) q = √q := by
  have hL : IsLevyProcess (fun t ω ↦ √2 * B t ω) P := by
    simpa using (IsLevyProcess.of_isBrownianReal hB hm).affine 0 √2
  have hT : HasLevyTriplet (P.map fun ω ↦ √2 * B 1 ω)
      (.gaussian 0 (.mk (√2 ^ 2) (sq_nonneg _))) := by
    simpa using hB.hasLevyTriplet_map_const_add_const_mul 0 √2
  have hX := (isSpectrallyPositive_iff hL hT).2 (by simp [← NNReal.coe_eq_zero])
  have hψ (s : ℝ) (hs : 0 ≤ s) : logLaplace (P.map fun ω ↦ √2 * B 1 ω) s = s ^ 2 := by
    rw [(hX.logLaplace_map_eq hT 1 hs).2, tripletLogLaplace_def]
    simp
  refine ⟨hψ, fun q hq ↦ ?_⟩
  obtain ⟨hΦ, -⟩ := hX.logLaplaceRightInv_spec
  have h := hΦ q hq
  rw [hψ _ (logLaplaceRightInv_nonneg _ q)] at h
  exact ((Real.sqrt_eq_iff_eq_sq hq (logLaplaceRightInv_nonneg _ q)).2 h.symm).symm

/-- **A negative drift.** For `X t = -c t` with `c > 0`, `ψ(s) = c s` for `s ≥ 0` and `Φ(q) = q / c`
for `q ≥ 0`. -/
example [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) :
    (∀ s, 0 ≤ s → logLaplace (P.map fun _ ↦ -c * (1 : ℝ≥0)) s = c * s) ∧
      ∀ q, 0 ≤ q → logLaplaceRightInv (P.map fun _ ↦ -c * (1 : ℝ≥0)) q = q / c := by
  have hT : HasLevyTriplet (P.map fun _ ↦ -c * (1 : ℝ≥0)) (.gaussian (-c) 0) := by
    simp
  have hX := (isSpectrallyPositive_iff (.drift (-c)) hT).2 (by simp [hc])
  have hψ (s : ℝ) (hs : 0 ≤ s) :
      logLaplace (P.map fun _ ↦ -c * (1 : ℝ≥0)) s = c * s := by
    rw [(hX.logLaplace_map_eq hT 1 hs).2, tripletLogLaplace_def]
    simp
  refine ⟨hψ, fun q hq ↦ ?_⟩
  obtain ⟨hΦ, -⟩ := hX.logLaplaceRightInv_spec
  have h := hΦ q hq
  rw [hψ _ (logLaplaceRightInv_nonneg _ q)] at h
  exact eq_div_of_mul_eq hc.ne' (by rw [mul_comm, h])

/-- **A Poisson process with negative drift.** Let `N` be a Poisson process of rate `r` with almost
surely càdlàg paths, and let `c > 0`. For `N t - c t`, `ψ(s) = c s + r (e^{-s} - 1)` for `s ≥ 0`,
and the largest root `Φ(0)` of `ψ` is positive if and only if `c < r`, although `ψ(0) = 0` in all
cases. -/
example {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} {N : ℝ≥0 → Ω → ℝ} {c : ℝ}
    (hN : IsFilteredPoissonProcess ℱ r N P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (N · ω)) (hc : 0 < c) :
    (∀ s, 0 ≤ s → logLaplace (P.map fun ω ↦ N 1 ω - c * (1 : ℝ≥0)) s =
        c * s + r * (Real.exp (-s) - 1)) ∧
      logLaplace (P.map fun ω ↦ N 1 ω - c * (1 : ℝ≥0)) 0 = 0 ∧
      (0 < logLaplaceRightInv (P.map fun ω ↦ N 1 ω - c * (1 : ℝ≥0)) 0 ↔ c < r) := by
  have hL : IsLevyProcess (fun t ω ↦ N t ω - c * t) P := by
    simpa [neg_add_eq_sub] using
      (⟨hN.isLevyProcessInLaw, hcad⟩ : IsLevyProcess N P).affine (-c) 1
  let T := (LevyTriplet.poisson r).mapAffine one_ne_zero (-c)
  have hT : HasLevyTriplet (P.map fun ω ↦ N 1 ω - c * (1 : ℝ≥0)) T := by
    have h := (hN.hasLevyTriplet_map_eval 1).map_mul_add one_ne_zero (-c)
    rw [Measure.map_map (by fun_prop) (hN.measurable 1)] at h
    simpa [T, Function.comp_def, ← sub_eq_add_neg] using h
  have hX := (isSpectrallyPositive_iff hL hT).2 ⟨by simp [T], fun h ↦ by
    have hdrift : c ≤ 0 := by simpa [T, setIntegral_dirac, NNReal.smul_def] using h.2.2
    exact hdrift.not_gt hc⟩
  have hψT (s : ℝ) : tripletLogLaplace T s = c * s + r * (Real.exp (-s) - 1) := by
    simp [T, tripletLogLaplace_def, levyLaplaceIntegrand_def, NNReal.smul_def]
    ring
  have hψ (s : ℝ) (hs : 0 ≤ s) : logLaplace (P.map fun ω ↦ N 1 ω - c * (1 : ℝ≥0)) s =
      c * s + r * (Real.exp (-s) - 1) := by
    rw [(hX.logLaplace_map_eq hT 1 hs).2, hψT, NNReal.coe_one, one_mul]
  obtain ⟨-, -, -, -, hpos⟩ := hX.logLaplaceRightInv_spec
  refine ⟨hψ, by simpa using hψ 0 le_rfl, hpos.trans ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨s, hs, hneg⟩
    rw [hψ s hs.le] at hneg
    have := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg s) r.coe_nonneg
    exact lt_of_mul_lt_mul_right (by linarith) hs.le
  · have hr : 0 < (r : ℝ) := hc.trans h
    have hs : 0 < Real.log (r / c) := Real.log_pos ((one_lt_div hc).2 h)
    refine ⟨Real.log (r / c), hs, ?_⟩
    have hlog : c * Real.log (r / c) < c * (r / c - 1) := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hr hc) ((one_lt_div hc).2 h).ne') hc
    have h₁ : c * (r / c - 1) = r - c := by field_simp
    have h₂ : r * ((r / c)⁻¹ - 1) = c - r := by field_simp
    rw [hψ _ hs.le, Real.exp_neg, Real.exp_log (div_pos hr hc), h₂]
    linarith

end TauCeti.Examples.SpectrallyPositive
