/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.MeasureTheory.Function.MeasurableLogarithm

/-!
# Smoothness of the multiplicative characters of the real numbers

A multiplicative map `χ : ℝ →*₀ ℝ` that is continuous away from zero is a real power on `(0, ∞)`
(`TauCeti.exists_eq_rpow_of_map_mul_Ioi`). Since `χ y = χ x * χ (y / x)`, it is smooth, and even
analytic, at every nonzero point (`MonoidWithZeroHom.contDiffAt_of_continuousOn`). Examples are
`|·|`, `√|·|`, `|·|⁻¹` and the sign.
-/

public section

open Filter Topology

/-- A multiplicative map `ℝ →*₀ ℝ` that is continuous away from zero is smooth at every nonzero
point. -/
theorem MonoidWithZeroHom.contDiffAt_of_continuousOn {χ : ℝ →*₀ ℝ} (hχ : ContinuousOn χ {0}ᶜ)
    {x : ℝ} (hx : x ≠ 0) {n : WithTop ℕ∞} : ContDiffAt ℝ n χ x := by
  obtain ⟨r, hr⟩ := TauCeti.exists_eq_rpow_of_map_mul_Ioi (f := χ)
    (continuousOn_iff_continuous_domRestrict.1
      (hχ.mono fun _ hy ↦ ne_of_gt hy)).measurable
    (fun _ _ _ _ ↦ map_mul χ _ _) (by rw [map_one]; exact one_ne_zero)
  have hpos : ∀ᶠ y in 𝓝 x, 0 < y / x :=
    (continuousAt_id.div_const x).eventually_const_lt (by simp [hx])
  have h : χ =ᶠ[𝓝 x] fun y ↦ χ x * (y / x) ^ r := by
    filter_upwards [hpos] with y hy
    rw [← hr _ hy, ← map_mul, mul_div_cancel₀ _ hx]
  exact (contDiffAt_const.mul ((contDiffAt_id.div_const x).rpow_const_of_ne
    (by simp [hx]))).congr_of_eventuallyEq h
