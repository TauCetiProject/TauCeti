/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Singular functions of a plane sector

In the rotated sector `{z ≠ 0 : |arg z| < ω / 2}` the homogeneous harmonic singular functions
are written with the principal complex power `z ^ s`:

* `TauCeti.PDE.sectorDirichletSingular ω z = Re (z ^ (π / ω))`, the Dirichlet singular
  function, which vanishes on both sides `|arg z| = ω / 2`;
* `TauCeti.PDE.sectorDirichletDual ω z = Re (z ^ (-π / ω))`, the dual Dirichlet singular
  function, with the same boundary values;
* `TauCeti.PDE.mixedSingular z = Im (√z)`, the mixed singular function of the upper half-plane,
  which vanishes on `[0, ∞)` because the principal square root is real there.

For `0 < ω < 2π` these formulas give the singular functions of the sector `K_ω = {r e^{iθ} :
r > 0, 0 < θ < ω}` after rotation by `ω / 2`; the boundary results below are stated for the
more general values of `ω` allowed by their proofs.

Their values and boundary properties are
`TauCeti.PDE.sectorDirichletSingular_def`, `TauCeti.PDE.sectorDirichletDual_def`,
`TauCeti.PDE.mixedSingular_def`, `TauCeti.PDE.sectorDirichletSingular_eq_zero_of_arg`,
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

/-- The value of the Dirichlet singular function is `Re (z ^ (π / ω))`. -/
theorem sectorDirichletSingular_def (ω : ℝ) (z : ℂ) :
    sectorDirichletSingular ω z = (z ^ ((π / ω : ℝ) : ℂ)).re := (rfl)

/-- The value of the dual Dirichlet singular function is `Re (z ^ (-π / ω))`. -/
theorem sectorDirichletDual_def (ω : ℝ) (z : ℂ) :
    sectorDirichletDual ω z = (z ^ (-(π / ω : ℝ) : ℂ)).re := (rfl)

/-- The value of the mixed singular function is `Im (z ^ (1 / 2))`. -/
theorem mixedSingular_def (z : ℂ) : mixedSingular z = (z ^ (1 / 2 : ℂ)).im := (rfl)

/-- The Dirichlet singular function `S_ω` vanishes on both sides `|arg z| = ω / 2` of the
rotated sector. -/
@[simp] theorem sectorDirichletSingular_eq_zero_of_arg {ω : ℝ} (hω : 0 < ω) {z : ℂ}
    (hz : |Complex.arg z| = ω / 2) : sectorDirichletSingular ω z = 0 := by
  rw [sectorDirichletSingular_def]
  have hβ : 0 < ω / π := div_pos hω Real.pi_pos
  have h := TauCeti.im_I_mul_cpow_inv_eq_zero (w := z) (β := ω / π) hβ (by
    intro _
    rw [hz]
    field_simp [Real.pi_ne_zero])
  rw [inv_div] at h
  simpa [Complex.I_mul_im] using h

/-- The dual Dirichlet singular function `S_ω⁻` vanishes on both sides `|arg z| = ω / 2` of the
rotated sector. -/
@[simp] theorem sectorDirichletDual_eq_zero_of_arg {ω : ℝ} (hω : 0 < ω) {z : ℂ}
    (hz : |Complex.arg z| = ω / 2) : sectorDirichletDual ω z = 0 := by
  rw [sectorDirichletDual_def, Complex.cpow_neg, Complex.inv_re]
  have hre : (z ^ ((π / ω : ℝ) : ℂ)).re = 0 := by
    simpa [sectorDirichletSingular_def] using sectorDirichletSingular_eq_zero_of_arg hω hz
  rw [hre, zero_div]

/-- The mixed singular function `Im √z` vanishes on the closed positive real axis. -/
@[simp] theorem mixedSingular_ofReal {x : ℝ} (hx : 0 ≤ x) : mixedSingular (x : ℂ) = 0 := by
  rw [mixedSingular_def, ← Complex.ofReal_sqrt_eq_cpow hx, Complex.ofReal_im]

end TauCeti.PDE
