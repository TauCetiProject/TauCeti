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
# Integrability and convexity of the Laplace kernel

For a finite measure `P` and an integrable real variable `X` bounded below by `-1` almost
surely, the composed Laplace kernel `z ↦ phiKernel z (X / B)` is integrable for every positive
`B` and `z > 0`. Integrating it against `P` preserves convexity in `z` on `(0, ∞)`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
namespace MeasureTheory
/-- The Laplace kernel composed with a scaled random variable of lower bound `-1` is integrable,
provided `X` is integrable, `P` is finite, and `Bpos` and `y` are positive. -/
theorem Integrable.phiKernel_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hXint : Integrable X P)
    (hlower : ∀ᵐ ω ∂P, -1 ≤ X ω) {Bpos y : ℝ} (hBpos : 0 < Bpos) (hy : 0 < y) :
    Integrable (fun ω : Ω => TauCeti.phiKernel y (X ω / Bpos)) P := by
  have hXmeas : AEMeasurable X P := hXint.aemeasurable
  have hXdiv : Integrable (fun ω : Ω => X ω / Bpos) P := hXint.div_const _
  have hdivmeas : AEMeasurable (fun ω : Ω => X ω / Bpos) P := hXmeas.div_const Bpos
  have hdivlower : ∀ᵐ ω ∂P, (-1 : ℝ) / Bpos ≤ X ω / Bpos :=
    hlower.mono fun ω hlow => div_le_div_of_nonneg_right hlow hBpos.le
  have hexp : Integrable (fun ω : Ω => Real.exp ((-y) * (X ω / Bpos))) P :=
    TauCeti.integrable_exp_mul_of_ge (-y) (-1 / Bpos) (by linarith) hdivmeas hdivlower
  have h := (hexp.sub (integrable_const (1 : ℝ))).add (hXdiv.const_mul y)
  refine h.congr ?_
  filter_upwards with ω
  simp only [Pi.add_apply, Pi.sub_apply, TauCeti.phiKernel_def]
/-- The integral of the Laplace kernel against a finite measure is convex in its first argument
on `(0, ∞)`. -/
theorem convexOn_phiKernel_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZint : Integrable Z P)
    (hlower : ∀ᵐ ω ∂P, -1 ≤ Z ω) {Bval : ℝ} (hBpos : 0 < Bval) (n : ℕ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ =>
      (n : ℝ) * ∫ ω, TauCeti.phiKernel z (Z ω / Bval) ∂P) := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun z : ℝ => ∫ ω, TauCeti.phiKernel z (Z ω / Bval) ∂P) :=
    integral_convexOn_of_integrand_ae (f := fun ω z => TauCeti.phiKernel z (Z ω / Bval))
      (convex_Ioi 0) (ae_of_all _ fun ω => TauCeti.convexOn_phiKernel (Z ω / Bval))
      (fun z hz => hZint.phiKernel_comp hlower hBpos (by simpa using hz))
  have hsmul := hconv.smul (c := (n : ℝ)) (Nat.cast_nonneg n)
  simpa only [smul_eq_mul] using hsmul
end MeasureTheory
