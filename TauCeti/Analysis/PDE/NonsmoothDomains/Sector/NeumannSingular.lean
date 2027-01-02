/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The first Neumann singular function of a plane sector

In the rotated sector `rotatedSector ω = {z ≠ 0 : |arg z| < ω / 2}`, the first Neumann singular
function is `sectorNeumannSingular ω z = Im (z ^ (π / ω))`. Away from the slit plane it is the
imaginary part of an analytic function, so it is harmonic on the rotated sector:
`TauCeti.PDE.harmonicOnNhd_sectorNeumannSingular`.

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

/-- The rotated sector `{z ≠ 0 : |arg z| < ω / 2}` of opening `ω`. -/
def rotatedSector (ω : ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ |Complex.arg z| < ω / 2}

/-- The first Neumann singular function `Im z ^ (π / ω)` in the rotated sector. -/
def sectorNeumannSingular (ω : ℝ) (z : ℂ) : ℝ :=
  (z ^ ((π / ω : ℝ) : ℂ)).im

/-- **§4.1.** `Im z ^ (π / ω)` is harmonic in the rotated sector. For `ω ≤ 0` the rotated
sector is empty, so the hypothesis `0 < ω` of the roadmap statement is not needed. -/
theorem harmonicOnNhd_sectorNeumannSingular {ω : ℝ} (hω' : ω < 2 * π) :
    InnerProductSpace.HarmonicOnNhd (sectorNeumannSingular ω) (rotatedSector ω) := by
  intro z hz
  have harg_lt : |Complex.arg z| < π := by
    have hhalf : ω / 2 < π := by linarith [Real.pi_pos, hω']
    exact lt_trans hz.2 hhalf
  have hslit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨(abs_lt.mp harg_lt).2.ne, hz.1⟩
  have hanalytic : AnalyticAt ℂ (fun w : ℂ => w ^ ((π / ω : ℝ) : ℂ)) z :=
    analyticAt_id.cpow analyticAt_const hslit
  change InnerProductSpace.HarmonicAt (fun z : ℂ => (z ^ ((π / ω : ℝ) : ℂ)).im) z
  exact hanalytic.harmonicAt_im

end TauCeti.PDE
