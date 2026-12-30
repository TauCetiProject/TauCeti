/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Power densities on an interval

For `ρ > 0` the measure with density `ρ w ^ (ρ - 1)` on `(0, s]` gives the mass `x ^ ρ` to `(0, x]`
for `0 ≤ x ≤ s`. The masses of all half-lines `(x, ∞)` are computed in
`MeasureTheory.measureReal_withDensity_rpow_Ioi`.
-/

public section

open Set

namespace MeasureTheory

/-- The mass of `(x, ∞)` for the measure with density `ρ w ^ (ρ - 1)` on `(0, s]`. -/
theorem measureReal_withDensity_rpow_Ioi {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) (x : ℝ) :
    ((volume.restrict (Ioc 0 s)).withDensity
      fun w ↦ ENNReal.ofReal (ρ * w ^ (ρ - 1))).real (Ioi x) =
      s ^ ρ - max (min x s) 0 ^ ρ := by
  have ha : max (min x s) 0 ≤ s := max_le (min_le_right _ _) hs
  have hset : Ioi x ∩ Ioc 0 s = Ioc (max (min x s) 0) s := by
    ext w
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff, min_lt_iff]
    grind
  have hnn : 0 ≤ᵐ[(volume.restrict (Ioc 0 s)).restrict (Ioi x)] fun w ↦ ρ * w ^ (ρ - 1) :=
    ae_restrict_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦
      mul_nonneg hρ.le (Real.rpow_nonneg hw.1.le _))
  rw [TauCeti.MeasureTheory.measureReal_withDensity_ofReal hnn measurableSet_Ioi.nullMeasurableSet
    (by fun_prop), Measure.restrict_restrict measurableSet_Ioi, hset,
    ← intervalIntegral.integral_of_le ha]
  have hint : ∫ w in max (min x s) 0..s, w ^ (ρ - 1) = (s ^ ρ - max (min x s) 0 ^ ρ) / ρ := by
    rw [integral_rpow (.inl (by linarith)), sub_add_cancel]
  rw [intervalIntegral.integral_const_mul, hint, mul_div_cancel₀ _ hρ.ne']

end MeasureTheory
