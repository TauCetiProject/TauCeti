/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Complex conjugation on `H^s(ℝⁿ)`

Let `E` be a finite-dimensional real inner product space. An `L²` function `u : E → ℂ` lying in
the Bessel-potential space `H^s` has complex conjugate `conj u` in `H^s` again, with the same norm,
for every real order `s`. Consequently the real and imaginary parts of `u` lie in the real Sobolev
functions `TemperedDistribution.realSobolevFunctions E s 2`. This is what is needed to pass
between complex `H^s` functions, such as the coordinate `u - 1` of a circle-valued gauge, and the
pairs of real `H^s` functions that define them.

Preservation of `H^s` membership and of the `H^s` norm under complex conjugation are the case
`L = conj` of the conjugate-linear postcomposition results of
`TauCeti/Analysis/Sobolev/BesselPotential/Conjugation.lean`
(`TemperedDistribution.MemSobolev.of_ae_eq_conj`,
`TemperedDistribution.MemSobolev.norm_toBesselPotentialSpace_of_ae_eq_conj`), since an `L²`
function agreeing almost everywhere with `conj u` is `star u` in `Lp`; this file derives the real
and imaginary parts from the membership statement.

The statements are for Lebesgue measure `volume`, the measure of Mathlib's Bessel-potential
spaces.

## Main declarations

* `TemperedDistribution.re_mem_realSobolevFunctions`,
  `TemperedDistribution.im_mem_realSobolevFunctions`: the real and imaginary parts of an `L²`
  function in `H^s` are real `H^s` functions.
-/

public section

noncomputable section

open Complex ComplexConjugate MeasureTheory
open scoped FourierTransform SchwartzMap

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

namespace TemperedDistribution

/-- **The real part of an `H^s` function.** The real part of an `L²` function in `H^s` is a real
`H^s` function. -/
theorem re_mem_realSobolevFunctions {s : ℝ} {u : Lp ℂ 2 (volume : Measure E)}
    (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))) :
    (fun x ↦ (u x).re) ∈ realSobolevFunctions E s 2 := by
  set u' : Lp ℂ 2 (volume : Measure E) := (Lp.memLp u).star.toLp _
  have hu' : u' =ᵐ[volume] fun x ↦ conj (u x) := (Lp.memLp u).star.coeFn_toLp
  refine mem_realSobolevFunctions_of_ae_eq_ofReal
    ((hu.toTemperedDistribution_add (hu.of_ae_eq_conj hu')).toTemperedDistribution_smul
      (2⁻¹ : ℂ)) ?_
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ) (u + u'), Lp.coeFn_add u u', hu'] with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃, smul_eq_mul, Complex.add_conj]
  push_cast
  ring

/-- **The imaginary part of an `H^s` function.** The imaginary part of an `L²` function in `H^s`
is a real `H^s` function. -/
theorem im_mem_realSobolevFunctions {s : ℝ} {u : Lp ℂ 2 (volume : Measure E)}
    (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))) :
    (fun x ↦ (u x).im) ∈ realSobolevFunctions E s 2 := by
  set u' : Lp ℂ 2 (volume : Measure E) := (Lp.memLp u).star.toLp _
  have hu' : u' =ᵐ[volume] fun x ↦ conj (u x) := (Lp.memLp u).star.coeFn_toLp
  refine mem_realSobolevFunctions_of_ae_eq_ofReal
    ((hu.toTemperedDistribution_sub (hu.of_ae_eq_conj hu')).toTemperedDistribution_smul
      (-I / 2)) ?_
  filter_upwards [Lp.coeFn_smul (-I / 2) (u - u'), Lp.coeFn_sub u u', hu'] with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, smul_eq_mul, Complex.sub_conj]
  push_cast
  linear_combination (-((u x).im : ℂ)) * I_sq

end TemperedDistribution
