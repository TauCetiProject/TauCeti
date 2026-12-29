/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Singular functions of a plane sector

The plane sector `K_ω = {r e^{iθ} : r > 0, 0 < θ < ω}` has homogeneous harmonic singular
functions written with the principal complex power `z ^ s`:

* `TauCeti.PDE.sectorDirichletSingular ω z = Re (z ^ (π / ω))`, the Dirichlet singular
  function, which vanishes on both sides of the rotated sector `|arg z| = ω / 2`;
* `TauCeti.PDE.sectorDirichletDual ω z = Re (z ^ (-π / ω))`, the dual Dirichlet singular
  function, with the same boundary values;
* `TauCeti.PDE.mixedSingular z = Im (√z)`, the mixed singular function of the upper half-plane,
  which is real on `[0, ∞)`.

Their boundary and reality properties are
`TauCeti.PDE.sectorDirichletSingular_eq_zero_of_arg`,
`TauCeti.PDE.sectorDirichletDual_eq_zero_of_arg` and `TauCeti.PDE.mixedSingular_ofReal`.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985, Chapter 4.
* V. A. Kozlov, V. G. Maz'ya, J. Rossmann, *Elliptic Boundary Value Problems in Domains with
  Point Singularities*, Mathematical Surveys and Monographs 52, American Mathematical Society,
  1997, Chapter 2.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti.PDE

/-- The Dirichlet singular function `S_ω = Re z ^ (π / ω)` in the rotated sector
`|arg z| < ω / 2`. -/
def sectorDirichletSingular (ω : ℝ) (z : ℂ) : ℝ :=
  (z ^ ((π / ω : ℝ) : ℂ)).re

/-- The dual Dirichlet singular function `S_ω⁻ = Re z ^ (-π / ω)`. -/
def sectorDirichletDual (ω : ℝ) (z : ℂ) : ℝ :=
  (z ^ (-(π / ω : ℝ) : ℂ)).re

/-- The mixed singular function `Im √z` of the upper half-plane. -/
def mixedSingular (z : ℂ) : ℝ :=
  (z ^ (1 / 2 : ℂ)).im

/-- The Dirichlet singular function `S_ω` vanishes on both sides `|arg z| = ω / 2` of the
rotated sector. -/
theorem sectorDirichletSingular_eq_zero_of_arg {ω : ℝ} (hω : 0 < ω) {z : ℂ}
    (hz : |Complex.arg z| = ω / 2) : sectorDirichletSingular ω z = 0 := by
  rw [sectorDirichletSingular, Complex.cpow_ofReal_re]
  have hωne : ω ≠ 0 := hω.ne'
  rcases eq_or_eq_neg_of_abs_eq hz with h | h
  · rw [h]
    have hp : ω / 2 * (Real.pi / ω) = Real.pi / 2 := by
      field_simp [hωne]
    rw [hp, Real.cos_pi_div_two, mul_zero]
  · rw [h]
    have hp : -(ω / 2) * (Real.pi / ω) = -(Real.pi / 2) := by
      field_simp [hωne]
    rw [hp, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

/-- The dual Dirichlet singular function `S_ω⁻` vanishes on both sides `|arg z| = ω / 2` of the
rotated sector. -/
theorem sectorDirichletDual_eq_zero_of_arg {ω : ℝ} (hω : 0 < ω) {z : ℂ}
    (hz : |Complex.arg z| = ω / 2) : sectorDirichletDual ω z = 0 := by
  rw [sectorDirichletDual]
  have hcast : -((Real.pi / ω : ℝ) : ℂ) = ((-(Real.pi / ω) : ℝ) : ℂ) := by simp
  rw [hcast, Complex.cpow_ofReal_re]
  have hωne : ω ≠ 0 := hω.ne'
  rcases eq_or_eq_neg_of_abs_eq hz with h | h
  · rw [h]
    have hp : ω / 2 * -(Real.pi / ω) = -(Real.pi / 2) := by
      field_simp [hωne]
    rw [hp, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · rw [h]
    have hp : -(ω / 2) * -(Real.pi / ω) = Real.pi / 2 := by
      field_simp [hωne]
    rw [hp, Real.cos_pi_div_two, mul_zero]

/-- The mixed singular function `Im √z` vanishes on the closed positive real axis. -/
theorem mixedSingular_ofReal {x : ℝ} (hx : 0 ≤ x) : mixedSingular (x : ℂ) = 0 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [mixedSingular, hhalf, Complex.cpow_ofReal_im, Complex.arg_ofReal_of_nonneg hx]
  simp

end TauCeti.PDE
