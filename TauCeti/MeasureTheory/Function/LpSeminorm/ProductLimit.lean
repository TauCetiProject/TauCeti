/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Product limits for weighted pullback norms

`TauCeti.tendsto_lpNorm_smul_of_integral_norm_rpow` gives convergence of the `Lᵖ` norms of
weighted pullbacks to the product of the separate norms, from convergence of the integrals
of their norm powers. It applies to arbitrary measure spaces and finite positive exponents.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

/-- Convergence of the integrals of the `p`-th norm powers of weighted pullbacks to the
product of the separate integrals implies convergence of their `Lᵖ` norms to the product
of the separate norms, for finite positive `p`. -/
theorem tendsto_lpNorm_smul_of_integral_norm_rpow
    {α β 𝕜 X ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup 𝕜] [NormedAddCommGroup X] [SMul 𝕜 X] [NormSMulClass 𝕜 X]
    {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : α → 𝕜} {f : β → X} {q : ι → α → β} {l : Filter ι}
    (hw : AEStronglyMeasurable w μ) (hf : AEStronglyMeasurable f ν)
    (hmeas : ∀ᶠ R in l, AEStronglyMeasurable (fun x ↦ w x • f (q R x)) μ)
    (h : Tendsto (fun R ↦ ∫ x, ‖w x‖ ^ p.toReal * ‖f (q R x)‖ ^ p.toReal ∂μ) l
      (𝓝 ((∫ x, ‖w x‖ ^ p.toReal ∂μ) * ∫ z, ‖f z‖ ^ p.toReal ∂ν))) :
    Tendsto (fun R ↦ lpNorm (fun x ↦ w x • f (q R x)) p μ) l
      (𝓝 (lpNorm w p μ * lpNorm f p ν)) := by
  have hroot := (Real.continuous_rpow_const (q := p.toReal⁻¹) (by positivity)).tendsto
    ((∫ x, ‖w x‖ ^ p.toReal ∂μ) * ∫ z, ‖f z‖ ^ p.toReal ∂ν) |>.comp h
  have heq : (fun R ↦ (∫ x, ‖w x‖ ^ p.toReal * ‖f (q R x)‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹)
      =ᶠ[l] fun R ↦ lpNorm (fun x ↦ w x • f (q R x)) p μ := by
    filter_upwards [hmeas] with R hR
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hR]
    simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  convert hroot.congr' heq using 1
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hw,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf]
  congr 1
  exact (Real.mul_rpow (integral_nonneg fun x ↦ by positivity)
    (integral_nonneg fun x ↦ by positivity)).symm

end TauCeti
