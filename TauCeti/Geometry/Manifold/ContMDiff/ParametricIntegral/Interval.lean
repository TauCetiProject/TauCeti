/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic

/-!
# Interval integrals of time-dependent functions on a manifold

Let `G : ℝ → M → F` be a time-dependent function on a manifold `M`, jointly `C^n` on `ℝ × M`. Then
`x ↦ ∫_a^b G(t, x) dt` is `C^n` on `M` (`ContMDiff.parametric_intervalIntegral`). This is the case
of a compact interval of parameters in `IsCompact.contMDiffAt_parametric_setIntegral`. The manifold
may have boundary and corners.

The differential of this integral is computed in
`TauCeti.Geometry.Manifold.MFDeriv.Parametric.Integral`.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → M → F}

/-- For a jointly `C^n` time-dependent function `G`, the integral `x ↦ ∫_a^b G(t, x) dt` is
`C^n`. -/
theorem _root_.ContMDiff.parametric_intervalIntegral {n : ℕ∞} [IsManifold I n M]
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) n (uncurry G)) (a b : ℝ) :
    ContMDiff I 𝓘(ℝ, F) n fun x ↦ ∫ t in a..b, G t x := by
  wlog hab : a ≤ b with h
  · simp_rw [intervalIntegral.integral_symm b a]
    exact (h hG b a (le_of_not_ge hab)).neg
  simp_rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact fun x ↦ isCompact_Icc.contMDiffAt_parametric_setIntegral (J := 𝓘(ℝ, ℝ))
    isCompact_Icc.measure_lt_top.ne
    fun _ _ ↦ (hG.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffAt

end TauCeti
