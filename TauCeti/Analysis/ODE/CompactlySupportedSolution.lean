/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Compactly supported solutions of linear equations on the line

Let `B` be a smooth family of bounded operators on a Banach space `E` and `Ψ` its Dyson series, the
solution of `Ψ' = Ψ B` with `Ψ(0) = 1`. For a test function `η` on the line with values in `E`, the
equation `ξ' + B ξ = η` has a compactly supported smooth solution `ξ` if and only if
`∫ Ψ(s) η(s) ds = 0`.

Indeed `(Ψ ξ)' = Ψ (ξ' + B ξ)`, so the integral of `Ψ η` vanishes when `ξ` has compact support.
Conversely, if the integral vanishes then `Ψ η` has a compactly supported primitive `g`, and
`ξ = Ψ⁻¹ g` solves the equation, since `Ψ` takes invertible values.

So the image of `ξ ↦ ξ' + B ξ` on test functions is cut out by the single `E`-valued condition
`∫ Ψ η = 0`: when `E` is finite dimensional it has codimension at most `dim E`, whatever the
behaviour of `B` at infinity. This bounds the codimension of the closure of the range of any
continuous extension of the operator to completions of the test functions
(`TauCeti.DegenerateEndWeight.finrank_quotient_closure_range_le_of_apply_toWeightedSobolev`).

The same identity `(Ψ x)' = Ψ η` describes every solution `x` of `x' + B x = η`, compactly
supported or not, for a continuous, compactly supported `η`: near `-∞` and near `+∞` it is a
solution `Φ c₋` and `Φ c₊` of the homogeneous equation, where `Φ = Ψ⁻¹` is the propagator, and
`c₊ - c₋ = ∫ Ψ η`. For a test function `η` the end at `-∞` can be prescribed.

## Main results

* `TauCeti.integral_deriv_smul_dysonSeries_eq_neg`: `∫ ψ' Ψ ξ = -∫ ψ Ψ (ξ' + B ξ)` for a `C¹`
  function `ψ`.
* `TauCeti.integral_dysonSeries_lineDerivOp_add_eq_zero`: `∫ Ψ (ξ' + B ξ) = 0`.
* `TauCeti.exists_lineDerivOp_add_bilinLeftCLM_eq_iff`: the criterion for a compactly supported
  solution.
* `TauCeti.exists_eventuallyEq_dysonSeriesLeft`: the two ends of any solution, and the jump
  `c₊ - c₋ = ∫ Ψ η` between them.
* `TauCeti.exists_contDiff_hasDerivAt_eventuallyEq_dysonSeriesLeft_atBot`: a smooth solution with a
  prescribed end at `-∞`.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℝ → E →L[ℝ] E}

/-- The value of `ξ' + B ξ` at a point, for a test function `ξ` on the line. -/
theorem lineDerivOp_add_bilinLeftCLM_apply (hB : ContDiff ℝ ∞ B) (ξ : 𝓓((⊤ : Opens ℝ), E))
    (s : ℝ) :
    (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) s =
      deriv ξ s + B s (ξ s) := by
  simp only [add_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
    TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]

variable [CompleteSpace E]

/-- **Integration by parts against the Dyson series** `Ψ` of `B`: since `(Ψ ξ)' = Ψ (ξ' + B ξ)`,
`∫ ψ' Ψ ξ = -∫ ψ Ψ (ξ' + B ξ)` for a test function `ξ` and a `C¹` function `ψ`. -/
theorem integral_deriv_smul_dysonSeries_eq_neg (hB : ContDiff ℝ ∞ B) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    ∫ s, deriv ψ s • dysonSeries B s (ξ s) = -∫ s, ψ s • dysonSeries B s
      ((∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) s) := by
  have hΨ : ContDiff ℝ ∞ (dysonSeries B) := by simpa using contDiff_dysonSeries (n := ⊤) hB
  have hd (s : ℝ) := (hasDerivAt_dysonSeries_apply hB.continuous
    ((ξ.contDiff.differentiable (by simp)) s).hasDerivAt).deriv
  have h := integral_smul_deriv_eq_neg_integral_deriv_smul_of_hasCompactSupport
    (fun _ _ ↦ hψ.contDiffAt) ((hΨ.clm_apply ξ.contDiff).of_le (by simp))
    (ξ.hasCompactSupport.mono fun s hs h0 ↦ hs (by simp [h0]))
  simp only [hd] at h
  simp only [lineDerivOp_add_bilinLeftCLM_apply, h, neg_neg]

/-- **The equation `ξ' + B ξ = η` forces `∫ Ψ η = 0` when `ξ` has compact support**, for the
Dyson series `Ψ` of `B`. -/
theorem integral_dysonSeries_lineDerivOp_add_eq_zero (hB : ContDiff ℝ ∞ B)
    (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    ∫ s, dysonSeries B s
      ((∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) s) = 0 := by
  simpa using integral_deriv_smul_dysonSeries_eq_neg hB (contDiff_const (c := (1 : ℝ))) ξ

/-- **Compactly supported solutions of a linear equation on the line.** For a smooth family `B` of
bounded operators with Dyson series `Ψ` (`Ψ' = Ψ B`, `Ψ(0) = 1`) and a test function `η`, the
equation `ξ' + B ξ = η` has a solution among the test functions if and only if `∫ Ψ η = 0`. -/
theorem exists_lineDerivOp_add_bilinLeftCLM_eq_iff (hB : ContDiff ℝ ∞ B)
    (η : 𝓓((⊤ : Opens ℝ), E)) :
    (∃ ξ : 𝓓((⊤ : Opens ℝ), E),
      ∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ = η) ↔
      ∫ s, dysonSeries B s (η s) = 0 := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ hξ ▸ integral_dysonSeries_lineDerivOp_add_eq_zero hB ξ, fun h ↦ ?_⟩
  have hΨ : ContDiff ℝ ∞ (dysonSeries B) := by simpa using contDiff_dysonSeries (n := ⊤) hB
  have hΦ : ContDiff ℝ ∞ (dysonSeriesLeft (-B)) := by
    simpa using contDiff_dysonSeriesLeft (n := ⊤) (p := -B) hB.neg
  have hinv (s : ℝ) : dysonSeriesLeft (-B) s * dysonSeries B s = 1 := by
    simpa using dysonSeriesLeft_mul_dysonSeries_neg hB.continuous.neg s
  have hΨηc : HasCompactSupport fun s ↦ dysonSeries B s (η s) :=
    η.hasCompactSupport.mono fun s hs h0 ↦ hs (by simp [h0])
  -- a compactly supported primitive `g` of `Ψ η`
  obtain ⟨R, hR⟩ := hΨηc.isCompact.isBounded.subset_ball 0
  rw [Real.ball_eq_Ioo] at hR
  obtain ⟨g, hg, hgs, hgd⟩ :=
    (hΨ.clm_apply η.contDiff).exists_contDiff_deriv_eq_of_integral_eq_zero (n := ⊤) hR h
  have hg' : ContDiff ℝ ∞ g := by simpa using hg
  have hgc : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (hgs.trans Ioo_subset_Icc_self)
  -- the solution `ξ = Ψ⁻¹ g`
  let ξ : 𝓓((⊤ : Opens ℝ), E) := ⟨fun s ↦ dysonSeriesLeft (-B) s (g s), hΦ.clm_apply hg',
    hgc.mono fun s hs h0 ↦ hs (by simp [h0]), by simp⟩
  refine ⟨ξ, TestFunction.ext fun s ↦ ?_⟩
  have hξ : HasDerivAt ξ (-(B s (ξ s)) + dysonSeriesLeft (-B) s (deriv g s)) s :=
    (hasDerivAt_dysonSeriesLeft hB.continuous.neg s).clm_apply
      ((hg'.differentiable (by simp)) s).hasDerivAt
  rw [lineDerivOp_add_bilinLeftCLM_apply, hξ.deriv, hgd, neg_add_cancel_comm]
  simpa using DFunLike.congr_fun (hinv s) (η s)

/-- **The two ends of a solution of `x' + B x = η`.** For a continuous family `B` and a
continuous, compactly supported `η`, a solution `x` is a solution `Φ c₋` of the homogeneous equation
near `-∞` and `Φ c₊` near `+∞`, and `c₊ - c₋ = ∫ Ψ η`, where `Φ` is the propagator and `Ψ = Φ⁻¹` the
Dyson series of `B`. -/
theorem exists_eventuallyEq_dysonSeriesLeft (hB : Continuous B) {η : ℝ → E} (hη : Continuous η)
    (hηc : HasCompactSupport η) {x : ℝ → E} (hx : ∀ s, HasDerivAt x (-B s (x s) + η s) s) :
    ∃ c c' : E, x =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) ∧
      x =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c') ∧
      c' - c = ∫ s, dysonSeries B s (η s) := by
  have hΨη : Continuous fun s ↦ dysonSeries B s (η s) :=
    (continuous_dysonSeries hB).clm_apply hη
  have hd (s : ℝ) : HasDerivAt (fun s ↦ dysonSeries B s (x s)) (dysonSeries B s (η s)) s := by
    simpa using hasDerivAt_dysonSeries_apply hB (hx s)
  have hΦΨ (s : ℝ) : x s = dysonSeriesLeft (-B) s (dysonSeries B s (x s)) := by
    simpa using (dysonSeriesLeft_apply_dysonSeries_neg_apply hB.neg s (x s)).symm
  have hsupp : HasCompactSupport fun s ↦ dysonSeries B s (η s) :=
    hηc.mono fun s hs h0 ↦ hs (by simp [h0])
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball 0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hR
  have h0 (s : ℝ) (hs : s ∉ Ioo (-R) R) : dysonSeries B s (η s) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun s ↦ dysonSeries B s (η s)) fun h ↦ hs (hR h)
  have hint (a b : ℝ) : ∫ s in a..b, dysonSeries B s (η s) =
      dysonSeries B b (x b) - dysonSeries B a (x a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hΨη.intervalIntegrable _ _)
  have hconst {a b : ℝ} (h : ∀ s ∈ uIcc a b, s ∉ Ioo (-R) R) :
      dysonSeries B b (x b) = dysonSeries B a (x a) := by
    rw [← sub_eq_zero, ← hint, intervalIntegral.integral_congr (g := fun _ ↦ 0)
      fun s hs ↦ h0 s (h s hs), intervalIntegral.integral_zero]
  refine ⟨dysonSeries B (-|R|) (x (-|R|)), dysonSeries B |R| (x |R|), ?_, ?_, ?_⟩
  · filter_upwards [eventually_le_atBot (-|R|)] with s hs
    rw [hconst (a := s) fun r hr hr' ↦ ?_, ← hΦΨ]
    rw [uIcc_of_le hs] at hr
    linarith [hr.2, hr'.1, le_abs_self R]
  · filter_upwards [eventually_ge_atTop |R|] with s hs
    rw [← hconst (b := s) fun r hr hr' ↦ ?_, ← hΦΨ]
    rw [uIcc_of_le hs] at hr
    linarith [hr.1, hr'.2, le_abs_self R]
  · rw [← hint]
    refine intervalIntegral.integral_eq_integral_of_support_subset fun s hs ↦ ?_
    have := hR (subset_tsupport _ hs)
    exact ⟨by linarith [this.1, le_abs_self R], by linarith [this.2, le_abs_self R]⟩

/-- **Solving `x' + B x = η` with a prescribed end.** For a smooth family `B`, a test function `η`
and a vector `c`, the equation has a smooth solution that is `Φ c` near `-∞`, where `Φ` is the
propagator of `x' + B x = 0`. -/
theorem exists_contDiff_hasDerivAt_eventuallyEq_dysonSeriesLeft_atBot (hB : ContDiff ℝ ∞ B)
    (η : 𝓓((⊤ : Opens ℝ), E)) (c : E) :
    ∃ x : ℝ → E, ContDiff ℝ ∞ x ∧ (∀ s, HasDerivAt x (-B s (x s) + η s) s) ∧
      x =ᶠ[atBot] fun s ↦ dysonSeriesLeft (-B) s c := by
  have hΨ : ContDiff ℝ ∞ (dysonSeries B) := by simpa using contDiff_dysonSeries (n := ⊤) hB
  have hΦ : ContDiff ℝ ∞ (dysonSeriesLeft (-B)) := by
    simpa using contDiff_dysonSeriesLeft (n := ⊤) (p := -B) hB.neg
  -- any solution, corrected by a homogeneous one
  set g : ℝ → E := fun s ↦ ∫ r in (0 : ℝ)..s, dysonSeries B r (η r)
  have hΨη : ContDiff ℝ ∞ fun s ↦ dysonSeries B s (η s) := hΨ.clm_apply η.contDiff
  have hgd (s : ℝ) : HasDerivAt g (dysonSeries B s (η s)) s :=
    (hΨη.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hg : ContDiff ℝ ∞ g := contDiff_infty_iff_deriv.2
    ⟨fun s ↦ (hgd s).differentiableAt, by rwa [funext fun s ↦ (hgd s).deriv]⟩
  have hsol (y : E) (s : ℝ) : HasDerivAt (fun s ↦ dysonSeriesLeft (-B) s (y + g s))
      (-B s (dysonSeriesLeft (-B) s (y + g s)) + η s) s := by
    simpa [g] using
      hasDerivAt_dysonSeriesLeft_apply_add_integral hB.continuous.neg η.continuous y s
  obtain ⟨c₀, -, h₀, -, -⟩ := exists_eventuallyEq_dysonSeriesLeft hB.continuous η.continuous
    η.hasCompactSupport (hsol 0)
  refine ⟨_, hΦ.clm_apply (contDiff_const.add hg), hsol (c - c₀), h₀.mono fun s hs ↦ ?_⟩
  simp only [zero_add] at hs
  simp [hs]

end TauCeti
