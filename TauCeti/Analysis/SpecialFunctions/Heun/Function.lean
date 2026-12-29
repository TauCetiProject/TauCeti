/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Heun functions relative to `0` and `1`

A Heun function relative to the singular points `0` and `1` is a solution of Heun's equation that
is analytic at both (DLMF 31.4). For `1 < ‖a‖` the local solution `Hl(a, q; α, β, γ, δ; ·)` at `0`
is such a function exactly when it continues analytically from the unit disc to the disc
`‖z‖ < ‖a‖`; the accessory parameters `q` for which this happens are the eigenvalues.

## Main definitions

* `TauCeti.IsHeunEigenvalue01 a α β γ δ q`: the local solution at `0` with accessory parameter `q`
  continues analytically to the disc `‖z‖ < ‖a‖`.

## Main results

* `TauCeti.isHeunEigenvalue01_of_norm_le_one`: for `‖a‖ ≤ 1` the condition always holds.
* `TauCeti.isHeunEigenvalue01_iff_le_radius`: `q` is an eigenvalue exactly when the Maclaurin
  series of the local solution has radius of convergence at least `‖a‖`.
* `TauCeti.IsHeunEigenvalue01.exists_isHeunSolutionOn`: the continuation of the local solution
  solves Heun's equation.

## References

* *NIST Digital Library of Mathematical Functions*, §31.4.

The definition `IsHeunEigenvalue01` is adapted from `DLMF/Heun/HeunFunctions.lean` of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Complex FormalMultilinearSeries Metric Set
open scoped Topology

namespace TauCeti

variable {a q α β γ δ : ℂ}

/-- `q` is an eigenvalue of the Heun-function problem relative to `{0, 1}` (DLMF 31.4): the local
solution `Hl(a, q; α, β, γ, δ; ·)` continues analytically from the unit disc to the disc
`‖z‖ < ‖a‖`. The condition is meant for `1 < ‖a‖`, when it says that the local solution at `0` is
also analytic at the singular point `1`; for `‖a‖ ≤ 1` it always holds. -/
def IsHeunEigenvalue01 (a α β γ δ q : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 ‖a‖) ∧
    ∀ z ∈ ball (0 : ℂ) 1, f z = heunLocal a q α β γ δ z

/-- The defining condition of `IsHeunEigenvalue01`. -/
theorem isHeunEigenvalue01_iff : IsHeunEigenvalue01 a α β γ δ q ↔ ∃ f : ℂ → ℂ,
    AnalyticOnNhd ℂ f (ball 0 ‖a‖) ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = heunLocal a q α β γ δ z :=
  Iff.rfl

/-- For `‖a‖ ≤ 1` the condition `IsHeunEigenvalue01` is void: the local solution is analytic on
`‖z‖ < ‖a‖`. -/
theorem isHeunEigenvalue01_of_norm_le_one (ha : ‖a‖ ≤ 1) : IsHeunEigenvalue01 a α β γ δ q :=
  isHeunEigenvalue01_iff.mpr
    ⟨heunLocal a q α β γ δ, min_eq_right ha ▸ analyticOnNhd_heunLocal, fun _ _ ↦ rfl⟩

/-- `q` is an eigenvalue relative to `{0, 1}` if and only if the radius of convergence of the series
with coefficients `heunLocalCoeff a q α β γ δ` is at least `‖a‖`. -/
theorem isHeunEigenvalue01_iff_le_radius : IsHeunEigenvalue01 a α β γ δ q ↔
    (‖a‖₊ : ENNReal) ≤ (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [isHeunEigenvalue01_of_norm_le_one]
  constructor
  · intro h
    obtain ⟨f, hfa, hfe⟩ := isHeunEigenvalue01_iff.mp h
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    -- The Cauchy power series of the continuation on `‖z‖ ≤ r` is the series of `Hl`.
    have hf := (hfa.differentiableOn.mono (closedBall_subset_ball
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hr)))).hasFPowerSeriesOnBall
        (pos_iff_ne_zero.mpr hr0)
    have heq : f =ᶠ[𝓝 0] heunLocal a q α β γ δ :=
      Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) hfe
    rw [← hf.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      (hasFPowerSeriesOnBall_heunLocal ha).hasFPowerSeriesAt heq]
    exact hf.r_le
  · intro h
    have hHl := hasFPowerSeriesOnBall_tsum_mul_pow _ (by simpa using ha) h
    refine isHeunEigenvalue01_iff.mpr ⟨heunLocal a q α β γ δ, fun z hz ↦ ?_, fun _ _ ↦ rfl⟩
    simp only [← heunLocal_def] at hHl
    exact hHl.analyticAt_of_mem (by simpa using hz)

/-- **Heun functions.** For `γ ∉ {0, -1, -2, …}`, if `q` is an eigenvalue relative to `{0, 1}` then
the local solution at `0` has an analytic continuation `f` to the disc `‖z‖ < ‖a‖`, which solves
Heun's equation there off `0` and `1`. -/
theorem IsHeunEigenvalue01.exists_isHeunSolutionOn (h : IsHeunEigenvalue01 a α β γ δ q)
    (hγ : ∀ n : ℕ, γ ≠ -n) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 ‖a‖) ∧ EqOn f (heunLocal a q α β γ δ) (ball 0 1) ∧
      IsHeunSolutionOn a q α β γ δ f (ball 0 ‖a‖ \ {0, 1}) := by
  obtain ⟨f, hfa, hfe⟩ := isHeunEigenvalue01_iff.mp h
  refine ⟨f, hfa, hfe, ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp [isHeunSolutionOn_iff, differentiableOn_empty]
  have hr : 0 < min 1 ‖a‖ := lt_min one_pos (norm_pos_iff.mpr ha)
  have hopen : IsOpen (ball (0 : ℂ) (min 1 ‖a‖) \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine (((isHeunSolutionOn_heunLocal hγ).congr hopen fun z hz ↦
      (hfe z (ball_subset_ball (min_le_left _ _) hz.1)).symm).of_analyticOnNhd
    (convex_ball 0 ‖a‖).isPreconnected hfa hopen
    (sdiff_subset.trans (ball_subset_ball (min_le_right _ _)))
    ⟨((min 1 ‖a‖ / 2 : ℝ) : ℂ), ?_⟩).mono fun z hz ↦ ⟨hz.1, ?_⟩
  · refine ⟨?_, by simpa using hr.ne'⟩
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  · have : z ≠ a := by
      rintro rfl
      simpa using hz.1
    simpa [this] using hz.2

end TauCeti
