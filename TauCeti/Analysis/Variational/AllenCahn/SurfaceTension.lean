/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Calculus.Morse.IntervalBase.Potential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Allen–Cahn surface tension

We use the full transition cost between the wells at ±1. Guaraco's normalizing
constant is half this cost. The quartic example uses the same potential as
the base of a Morse continuation.
-/

public section

namespace TauCeti.AllenCahn

/-- Surface tension between the two phases at `-1` and `1`, with the kinetic
energy normalized as half the squared gradient. -/
noncomputable def surfaceTension (W : ℝ → ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, Real.sqrt (2 * W s)

/-- Express the surface tension as an integral between the two wells. -/
theorem surfaceTension_def (W : ℝ → ℝ) :
    surfaceTension W = ∫ s in (-1 : ℝ)..1, Real.sqrt (2 * W s) := by
  rfl

/-- The zero potential has no transition cost. -/
@[simp]
theorem surfaceTension_zero : surfaceTension 0 = 0 := by
  simp [surfaceTension_def]

/-- A potential continuous between the wells has positive transition cost if it
is positive anywhere on the closed transition interval. -/
theorem surfaceTension_pos {W : ℝ → ℝ} (hW : ContinuousOn W (Set.Icc (-1) 1))
    (hpos : ∃ x ∈ Set.Icc (-1 : ℝ) 1, 0 < W x) : 0 < surfaceTension W := by
  obtain ⟨x, hx, hp⟩ := hpos
  rw [surfaceTension_def]
  exact intervalIntegral.integral_pos (f := fun y ↦ Real.sqrt (2 * W y))
    (by norm_num : (-1 : ℝ) < 1) (continuousOn_const.mul hW).sqrt
    (fun _ _ ↦ Real.sqrt_nonneg _) ⟨x, hx, Real.sqrt_pos.2 (mul_pos two_pos hp)⟩

/-- On the transition interval the square root of twice the quartic potential
is a quadratic. The identity extends to negative rates by the real square root
convention. -/
theorem sqrt_two_mul_intervalBasePotential (C : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (2 * intervalBasePotential C s) = Real.sqrt (2 * C) * ((1 - s ^ 2) / 2) := by
  have h : 0 ≤ (1 - s ^ 2) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)]
  rw [intervalBasePotential_apply, show 2 * (C * ((s ^ 2 - 1) ^ 2 / 4)) =
    2 * C * ((1 - s ^ 2) / 2) ^ 2 by ring, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq h]

/-- The transition cost of the quartic double well with rate `C`.
At unit rate this is `2√2/3`, giving Guaraco's constant `√2/3`. -/
@[simp]
theorem surfaceTension_intervalBasePotential (C : ℝ) :
    surfaceTension (intervalBasePotential C) = 2 * Real.sqrt (2 * C) / 3 := by
  rw [surfaceTension_def]
  calc
    _ = ∫ s in (-1 : ℝ)..1, Real.sqrt (2 * C) * ((1 - s ^ 2) / 2) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact fun _ hs ↦ sqrt_two_mul_intervalBasePotential C hs
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_pow 2),
        intervalIntegral.integral_const, integral_pow, smul_eq_mul]
      norm_num
      ring

end TauCeti.AllenCahn
