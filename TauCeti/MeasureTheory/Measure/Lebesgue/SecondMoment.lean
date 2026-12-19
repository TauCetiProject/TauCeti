/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Radial

/-!
# Centered intervals minimize radial moments

Among subsets of the real line of prescribed length, the centered interval minimizes the
lower integral of every even weight `φ |t|` with `φ` monotone on `[0, ∞)`
(`TauCeti.lintegral_eball_le`). For strictly increasing `φ`, a null-measurable set of finite
length attains the minimum precisely when it agrees with the interval almost everywhere
(`TauCeti.lintegral_eball_eq_iff`).

Steiner symmetrization centers each line section. On a line at squared distance `a` from
the origin, the squared norm is `a + t ^ 2`. Thus `TauCeti.lintegral_eball_add_sq_le` and
`TauCeti.lintegral_eball_add_sq_eq_iff` give the sectionwise comparison and equality case
for the decrease of the second moment. The closed-ball moment bounds in
`TauCeti.MeasureTheory.Integral.Lebesgue.Radial` give continuity in the convergence argument.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

private theorem exists_ball_eq_eball_half {m : ℝ≥0∞} (hm : m ≠ ∞) :
    ∃ r : ℝ, Metric.eball (0 : ℝ) (m / 2) = Metric.ball 0 r ∧
      volume (Metric.ball (0 : ℝ) r) = m := by
  refine ⟨(m / 2).toReal, ?_⟩
  rw [← Metric.eball_ofReal, ENNReal.ofReal_toReal (ENNReal.div_ne_top hm (by norm_num)),
    Real.volume_eball, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- Centering any subset of the real line decreases the lower Lebesgue integral of any even radial
weight `φ |t|` monotone on `[0, ∞)`. Neither `s` nor `φ` needs to be measurable, and `volume s`
may be infinite. -/
theorem lintegral_eball_le {φ : ℝ → ℝ≥0∞} (hφ : MonotoneOn φ (Ici 0)) (s : Set ℝ) :
    (∫⁻ t in Metric.eball (0 : ℝ) (volume s / 2), φ |t|) ≤ ∫⁻ t in s, φ |t| := by
  by_cases hfin : volume s = ∞
  · by_cases hzero : ∀ r : ℝ, 0 ≤ r → φ r = 0
    · simp [fun t : ℝ ↦ hzero |t| (abs_nonneg t)]
    · push Not at hzero
      obtain ⟨r, hr, hφr⟩ := hzero
      have htop : (∫⁻ t in s, φ |t|) = ∞ := by
        by_contra h
        refine measure_ne_top_of_setLIntegral_ne_top
          (t := Metric.ball (0 : ℝ) r) measure_ball_lt_top.ne hφr ?_
          h hfin
        refine Filter.Eventually.of_forall fun t ht ↦ hφ hr (abs_nonneg t) ?_
        simpa [Metric.mem_ball, dist_zero_right] using ht
      exact le_top.trans_eq htop.symm
  · obtain ⟨r, hball, hmass⟩ := exists_ball_eq_eball_half hfin
    rw [hball]
    simpa only [dist_zero_right, Real.norm_eq_abs] using
      setLIntegral_ball_le (μ := volume) (hmass.trans_ne hfin) hmass.le hφ

/-- Equality in `lintegral_eball_le` for a strictly monotone weight on `[0, ∞)` and a
null-measurable set of finite length characterizes the centered interval up to Lebesgue-null
sets. -/
theorem lintegral_eball_eq_iff {φ : ℝ → ℝ≥0∞} (hφ : StrictMonoOn φ (Ici 0))
    {s : Set ℝ} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) :
    (∫⁻ t in Metric.eball (0 : ℝ) (volume s / 2), φ |t|) = (∫⁻ t in s, φ |t|) ↔
      s =ᵐ[volume] Metric.eball (0 : ℝ) (volume s / 2) := by
  obtain ⟨r, hball, hmass⟩ := exists_ball_eq_eball_half hfin
  rw [hball]
  simpa only [dist_zero_right, Real.norm_eq_abs] using
    setLIntegral_ball_eq_iff (μ := volume) hs (hmass.trans_ne hfin) hmass hφ

/-- Centering any subset of the real line decreases its shifted quadratic moment
`∫⁻ t in s, ENNReal.ofReal (a + t ^ 2)`, allowing arbitrary `a : ℝ`, non-measurable `s`, infinite
length, and an infinite moment. -/
theorem lintegral_eball_add_sq_le (s : Set ℝ) (a : ℝ) :
    (∫⁻ t in Metric.eball (0 : ℝ) (volume s / 2), ENNReal.ofReal (a + t ^ 2)) ≤
      ∫⁻ t in s, ENNReal.ofReal (a + t ^ 2) := by
  have hmono : MonotoneOn (fun r : ℝ ↦ ENNReal.ofReal (a + r ^ 2)) (Ici 0) :=
    fun x hx y _ hxy ↦ ENNReal.ofReal_le_ofReal (by gcongr)
  simpa only [sq_abs] using lintegral_eball_le hmono s

/-- Equality in the centered-interval quadratic-moment comparison characterizes the centered
interval up to Lebesgue-null sets for a null-measurable set `s` of finite length and `0 ≤ a`. -/
theorem lintegral_eball_add_sq_eq_iff {s : Set ℝ} (hs : NullMeasurableSet s volume)
    (hfin : volume s ≠ ∞) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ t in Metric.eball (0 : ℝ) (volume s / 2), ENNReal.ofReal (a + t ^ 2)) =
      (∫⁻ t in s, ENNReal.ofReal (a + t ^ 2)) ↔
        s =ᵐ[volume] Metric.eball (0 : ℝ) (volume s / 2) := by
  have hstrict : StrictMonoOn (fun r : ℝ ↦ ENNReal.ofReal (a + r ^ 2)) (Ici 0) := by
    intro x (hx : 0 ≤ x) y _ hxy
    have hy : 0 < y := hx.trans_lt hxy
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  simpa only [sq_abs] using lintegral_eball_eq_iff hstrict hs hfin

end TauCeti
