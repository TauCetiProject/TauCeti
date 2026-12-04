/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Topology.Compactness.Normed

/-!
# Integrability against potentials of logarithmic growth

Let `V : ℝ → ℝ` be lower semicontinuous with `V y ≥ c log |y|` outside a compact set. Then
`a V y - a c log (1 + |y|)` is bounded below on all of `ℝ`, so `exp (-a V y)` is at most a
multiple of `(1 + |y|) ^ (-a c)`. Hence the weight `exp (-a V y) (1 + |y|) ^ b` is integrable
whenever `a c - b > 1`, by Mathlib's `integrable_one_add_norm`. This is the one-coordinate bound
behind the finiteness of the partition function of a beta gas
(`TauCeti.Probability.integrable_betaGasWeight`).

## Main declarations

* `TauCeti.integrable_exp_neg_mul_mul_one_add_abs_rpow`: integrability of
  `exp (-a V y) (1 + |y|) ^ b` for a potential of logarithmic growth.
-/

public section

open Filter MeasureTheory Real Topology

namespace TauCeti

/-- A weight `exp (-a V y) (1 + |y|) ^ b` on `ℝ` is integrable when `V` is lower semicontinuous,
`V y ≥ c log |y|` outside a compact set, and `a c - b > 1`. -/
theorem integrable_exp_neg_mul_mul_one_add_abs_rpow {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (habc : b + 1 < a * c)
    (hVc : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|) :
    Integrable (fun y ↦ rexp (-a * V y) * (1 + |y|) ^ b) := by
  -- the potential minus `c log (1 + |y|)`, scaled by `a`, is bounded below
  set h : ℝ → ℝ := fun y ↦ a * V y - a * c * Real.log (1 + |y|) with hh
  have hlog : Continuous fun y : ℝ ↦ Real.log (1 + |y|) :=
    (continuous_const.add continuous_abs).log fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne'
  have hlsc : LowerSemicontinuous h :=
    ((continuous_const_mul a).comp_lowerSemicontinuous hV (monotone_mul_left_of_nonneg ha)).add
      (continuous_const.mul hlog).neg.lowerSemicontinuous
  obtain ⟨K, hK, hKc⟩ :=
    mem_cocompact.mp (hVc.and (tendsto_abs_cocompact_atTop.eventually_gt_atTop 1))
  obtain ⟨m, hm⟩ := (hlsc.lowerSemicontinuousOn K).bddBelow_of_isCompact hK
  have hbound (y : ℝ) : min m (-(a * c * Real.log 2)) ≤ h y := by
    by_cases hy : y ∈ K
    · exact (min_le_left _ _).trans (hm ⟨y, hy, rfl⟩)
    obtain ⟨hyV, hy1⟩ := hKc hy
    refine (min_le_right _ _).trans ?_
    have hy0 : 0 < |y| := by linarith
    -- outside `K`, `c log (1 + |y|) ≤ c (log 2 + log |y|) ≤ c log 2 + V y`
    have hcV : c * Real.log |y| ≤ V y := (le_div_iff₀ (Real.log_pos hy1)).mp hyV
    have h2 : Real.log (1 + |y|) ≤ Real.log 2 + Real.log |y| := by
      rw [← Real.log_mul two_ne_zero hy0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left h2 hc
    simp only [hh]
    nlinarith [mul_le_mul_of_nonneg_left this ha]
  set M := min m (-(a * c * Real.log 2))
  refine Integrable.mono' ((integrable_one_add_norm (E := ℝ) (μ := volume)
      (r := a * c - b) (by simp; linarith)).const_mul (rexp (-M)))
    ((((hV.measurable.const_mul (-a)).exp).mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  have hy : 0 < 1 + |y| := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  -- `exp (-a V y) = exp (-h y) (1 + |y|) ^ (-a c)`
  have hsplit : rexp (-a * V y) = rexp (-h y) * (1 + |y|) ^ (-(a * c)) := by
    rw [Real.rpow_def_of_pos hy, ← exp_add, hh]
    ring_nf
  rw [hsplit, mul_assoc, ← Real.rpow_add hy, show -(a * c) + b = -(a * c - b) by ring]
  gcongr
  linarith [hbound y]

end TauCeti
