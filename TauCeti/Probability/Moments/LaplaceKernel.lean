/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.SpecialFunctions.Exp.LaplaceKernel
public import TauCeti.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!
# Integrability of the Laplace kernel

For a finite measure `P` and an integrable real variable `X` bounded below by any constant `b`
almost surely, the composed Laplace kernel `z ↦ laplaceKernel z (X / B)` is integrable for every
positive `B` and `0 ≤ z`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
namespace MeasureTheory
/-- The Laplace kernel composed with a scaled random variable bounded below by `b` is integrable,
provided `X` is integrable, `P` is finite, `B` is positive and `0 ≤ y`. -/
theorem Integrable.laplaceKernel_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hXint : Integrable X P) {b : ℝ}
    (hlower : ∀ᵐ ω ∂P, b ≤ X ω) {Bpos y : ℝ} (hBpos : 0 < Bpos) (hy : 0 ≤ y) :
    Integrable (fun ω : Ω => TauCeti.laplaceKernel y (X ω / Bpos)) P := by
  have hXmeas : AEMeasurable X P := hXint.aemeasurable
  have hXdiv : Integrable (fun ω : Ω => X ω / Bpos) P := hXint.div_const _
  have hdivmeas : AEMeasurable (fun ω : Ω => X ω / Bpos) P := hXmeas.div_const Bpos
  have hdivlower : ∀ᵐ ω ∂P, b / Bpos ≤ X ω / Bpos :=
    hlower.mono fun ω hlow => div_le_div_of_nonneg_right hlow hBpos.le
  have hexp : Integrable (fun ω : Ω => Real.exp ((-y) * (X ω / Bpos))) P :=
    TauCeti.integrable_exp_mul_of_ge (-y) (b / Bpos) (by linarith) hdivmeas hdivlower
  have h := (hexp.sub (integrable_const (1 : ℝ))).add (hXdiv.const_mul y)
  refine h.congr ?_
  filter_upwards with ω
  simp only [Pi.add_apply, Pi.sub_apply, TauCeti.laplaceKernel_def]
end MeasureTheory
