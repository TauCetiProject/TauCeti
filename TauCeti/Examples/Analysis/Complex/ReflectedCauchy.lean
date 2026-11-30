/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.ReflectedCauchy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Reflected Cauchy solutions for nonzero forcing

A smooth compactly supported disc bump with value `1` at the centre has a real-trace solution.
The derivative is in `L^(3/2)` and its conjugate Wirtinger component at the centre is `1`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace TauCeti.Examples.UnitDisc

/-- A nonzero smooth forcing admits a solution with real circle values and finite `L^(3/2)`
derivative. -/
theorem exists_reflectedCauchy_solution_three_halves :
    ∃ (u : ℂ → ℂ) (R : ℝ), 1 < R ∧ ContDiffOn ℝ 1 u (ball 0 R) ∧
      conjWirtingerDeriv u 0 1 = 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, (u z).im = 0) ∧
      eLpNorm (fderiv ℝ u) (3 / 2) (volume.restrict (ball 0 1)) < ⊤ := by
  obtain ⟨φ, hφs, hφc, hφ, -, hφ0⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (ball_mem_nhds (0 : ℂ) one_pos)
  let f : ℂ → ℂ := fun z ↦ (φ z : ℂ)
  have hf : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp hφ
  have hs : Function.support f = Function.support φ := by ext z; simp [f]
  have hfs : tsupport f ⊆ ball 0 1 := by simpa only [tsupport, hs] using hφs
  have hf₀ : f 0 = 1 := by simp [f, hφ0]
  have hfc : HasCompactSupport f := by simpa only [HasCompactSupport, tsupport, hs] using hφc
  have hp : (1 : ℝ≥0∞) < 3 / 2 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by simp)), one_mul]
    norm_num
  have hp_top : (3 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by norm_num)
  obtain ⟨C, hC, hsol⟩ := TauCeti.UnitDisc.exists_realTrace_solution_eLpNorm_fderiv_le
    hp hp_top
  obtain ⟨u, R, hR, hu, hdu, hreal, hbound⟩ := hsol hf hfs
  have hmem := hf.continuous.memLp_of_hasCompactSupport hfc (p := (3 / 2 : ℝ≥0∞)) (μ := volume)
  exact ⟨u, R, hR, hu, (hdu (mem_ball_self one_pos)).trans hf₀, hreal,
    hbound.trans_lt (ENNReal.mul_lt_top hC.lt_top hmem.eLpNorm_lt_top)⟩

end TauCeti.Examples.UnitDisc
