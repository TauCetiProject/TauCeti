/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import TauCeti.NumberTheory.LocalField.RankinSelberg.LowRank
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.Topology.MetricSpace.Polish.Matrix
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup

/-!
# Checks for the local Rankin–Selberg integrals

Worked examples over `ℝ` for `TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank` and
`TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank`, with constant functions `W = 2` and
`W' = 3` and a unit mass at one point of `N \ GL₁(ℝ) = ℝˣ`.

* *Equal rank* (`equalRankIntegral_dirac`). At the point `2`, with `Φ = 5` and `s = 1`, the integral
  of `GL₁ × GL₁` is `2 · 3 · 5 · 2 = 60`. With the exponent `s - (n - m) / 2` it would not change,
  but without `Φ` it would be `12`. For `Φ = 0` every equal-rank integral vanishes.
* *Unequal rank* (`unequalRankIntegral_dirac`). At the point `4`, with `s = 1`, the integral of
  `GL₂ × GL₁` is `2 · 3 · 4 ^ (1 - 1/2) = 12`. With the exponent `s` it would be `24`.
* *Three auxiliary indices.* For `n = m + 3` the condition `m + j < n` on `j` means `j ∈ {0, 1, 2}`.
* *The invariant measure exists*: over `ℝ` the hypotheses on `ρ` in the translation formulas can be
  satisfied by a nonzero measure.
-/

public section

open Matrix GeneralLinearGroup MeasureTheory Measure

open TauCeti.RankinSelberg

namespace TauCeti.Examples.RankinSelberg

/-- The module of `ℝ` at a positive real number is that number. -/
private theorem distribHaarChar_mk0 {a : ℝ} (ha : 0 < a) :
    (distribHaarChar ℝ (Units.mk0 a ha.ne') : ℝ) = a := by
  rw [distribHaarChar_real_eq]
  simp [abs_of_pos ha]

/-- The equal-rank integral for a point mass, `W = 2`, `W' = 3`, `Φ = 5`, `|det| = 2`, `s = 1`. -/
theorem equalRankIntegral_dirac : equalRankIntegral
    ((dirac (Units.mk0 (2 : ℝ) two_ne_zero)).map (unitsEquivUpperUnitriangularQuotient ℝ))
    (fun _ ↦ 2) (fun _ ↦ 3) (fun _ ↦ 5) 1 = 60 := by
  rw [equalRankIntegral_def, integral_map_equiv, integral_dirac, equalRankIntegrand_def,
    out_unitsEquivUpperUnitriangularQuotient, absDet_apply,
    GeneralLinearGroup.det_uniqueContinuousMulEquiv_symm_apply (m := Fin 1),
    distribHaarChar_mk0 two_pos]
  norm_num

/-- The unequal-rank integral for a point mass, `W = 2`, `W' = 3`, `|det| = 4`, `s = 1`. -/
theorem unequalRankIntegral_dirac (h : 1 + 0 < 2) : unequalRankIntegral h
    ((dirac (Units.mk0 (4 : ℝ) four_ne_zero)).map (unitsEquivUpperUnitriangularQuotient ℝ))
    (dirac 0) (fun _ : GL (Fin 2) ℝ ↦ 2) (fun _ ↦ 3) 1 = 12 := by
  have h4 : ((4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow four_pos.le,
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    norm_num
  rw [unequalRankIntegral_eq_integral_units _ h _ _ fun _ ↦ 3, integral_dirac,
    distribHaarChar_mk0 four_pos,
    show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, h4]
  norm_num

/-- The equal-rank integral vanishes for `Φ = 0`. -/
example {n : ℕ} (ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) ℝ))
    (W W' : GL (Fin (n + 1)) ℝ → ℂ) (s : ℂ) :
    equalRankIntegral ρ W W' 0 s = 0 := by
  simpa using equalRankIntegral_const_smul_test ρ W W' 0 s 0

/-- For `n = m + 3` there are three auxiliary indices. -/
example (m j : ℕ) : m + j < m + 3 ↔ j = 0 ∨ j = 1 ∨ j = 2 := by omega

/-- Over `ℝ` there is a nonzero invariant measure on `N \ GLₘ`. -/
example (m : ℕ) : ∃ ρ : Measure (UpperUnitriangularQuotient (Fin m) ℝ), ρ ≠ 0 ∧
    IsFiniteMeasureOnCompacts ρ ∧
    SMulInvariantMeasure (GL (Fin m) ℝ)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin m) ℝ) ρ :=
  UpperUnitriangularGroup.exists_smulInvariantMeasure (Fin m)

end TauCeti.Examples.RankinSelberg
