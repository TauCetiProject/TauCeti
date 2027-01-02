/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DivFunction.OfReal
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# The divergence function of the Kullback–Leibler divergence

The Kullback–Leibler divergence of two finite measures is their `f`-divergence for Mathlib's
`InformationTheory.klFun`, `x ↦ x log x + 1 - x`. This file defines the divergence function
`TauCeti.klDivFun` obtained from it, computes its values, its real function and its right
derivative, and records that its real function is strictly convex on `[0, ∞)`.

## Main definitions

* `TauCeti.klDivFun`: the divergence function `x ↦ x log x + 1 - x`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne:
file `Statlib/Divergence/KullbackLeibler/KLDivFun.lean` by Rémy Degenne and Lorenzo
Luccioli, declarations `klDivFun`, `klDivFun_apply_top`, `klDivFun_apply`, `klDivFun_zero`,
`klDivFun_realFun_apply` and `strictConvexOn_klDivFun`.
That file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open InformationTheory Real Set
open scoped ENNReal

namespace TauCeti

/-- The divergence function of the Kullback–Leibler divergence, `x ↦ x log x + 1 - x`, with the
value `∞` at `∞`. -/
noncomputable def klDivFun : DivFunction := DivFunction.ofReal klFun convexOn_Ioi_klFun klFun_one

/-- `klDivFun` is the divergence function of `InformationTheory.klFun`. -/
theorem klDivFun_def : klDivFun = DivFunction.ofReal klFun convexOn_Ioi_klFun klFun_one := (rfl)

/-- At a finite point, `klDivFun x` is `klFun x`. -/
theorem klDivFun_apply {x : ℝ≥0∞} (hx : x ≠ ∞) :
    klDivFun x = ENNReal.ofReal (klFun x.toReal) := by
  rw [klDivFun_def, DivFunction.ofReal_apply_of_continuousWithinAt
    continuous_klFun.continuousWithinAt hx]

@[simp]
theorem klDivFun_apply_zero : klDivFun 0 = 1 := by simp [klDivFun_apply, klFun_zero]

@[simp]
theorem klDivFun_apply_top : klDivFun ∞ = ∞ :=
  DivFunction.ofReal_apply_top_of_tendsto_atTop tendsto_klFun_atTop

/-- The real function of `klDivFun` is `klFun` on `[0, ∞)`. -/
@[simp]
theorem realFun_klDivFun {x : ℝ} (hx : 0 ≤ x) : klDivFun.realFun x = klFun x := by
  rw [klDivFun_def, DivFunction.realFun_ofReal_of_continuousWithinAt
    continuous_klFun.continuousWithinAt hx (klFun_nonneg hx)]

/-- The real function of `klDivFun` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_realFun_klDivFun : StrictConvexOn ℝ (Ici 0) klDivFun.realFun :=
  strictConvexOn_klFun.congr fun _ hx ↦ (realFun_klDivFun hx).symm

/-- The only zero of `klDivFun` is `1`. -/
@[simp]
theorem klDivFun_eq_zero_iff {x : ℝ≥0∞} : klDivFun x = 0 ↔ x = 1 :=
  DivFunction.apply_eq_zero_iff (Ici_mem_nhds one_pos) strictConvexOn_realFun_klDivFun

/-- The right derivative of `klDivFun` is `log` on `[0, ∞)`. At `0`, where the function is not
differentiable from the right, both are `0`. -/
@[simp]
theorem rightDeriv_klDivFun {x : ℝ} (hx : 0 ≤ x) : klDivFun.rightDeriv x = log x := by
  rw [klDivFun_def, DivFunction.rightDeriv_ofReal_of_continuousWithinAt
      continuous_klFun.continuousWithinAt hx
      (eventually_mem_nhdsWithin.mono fun y hy ↦ klFun_nonneg (hx.trans hy)),
    rightDeriv_klFun]

@[simp]
theorem xmin_klDivFun : klDivFun.xmin = 0 := by rw [klDivFun_def, DivFunction.xmin_ofReal]

@[simp]
theorem xmax_klDivFun : klDivFun.xmax = ∞ := by rw [klDivFun_def, DivFunction.xmax_ofReal]

end TauCeti
