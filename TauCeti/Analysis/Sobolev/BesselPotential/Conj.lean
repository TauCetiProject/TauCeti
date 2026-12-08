/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Complex conjugation on `H^s(ℝⁿ)`

Let `E` be a finite-dimensional real inner product space. An `L²` function `u : E → ℂ` lying in
the Bessel-potential space `H^s` has complex conjugate `conj u` in `H^s` again, with the same norm,
for every real order `s`. Consequently the real and imaginary parts of `u` lie in the real Sobolev
functions `TemperedDistribution.realSobolevFunctions E s 2`. These are the facts needed to pass
between complex `H^s` functions, such as the coordinate `u - 1` of a circle-valued gauge, and the
pairs of real `H^s` functions that define them.

Both facts are the case `L = conj` of the conjugate-linear postcomposition results of
`TauCeti/Analysis/Sobolev/BesselPotential/Conjugation.lean`
(`TemperedDistribution.MemSobolev.compLp_conj`, `BesselPotentialSpace.norm_conjPostcomp_apply`),
since an `L²` function agreeing almost everywhere with `conj u` is `star u` in `Lp`.

The statements are for Lebesgue measure `volume`, the measure of Mathlib's Bessel-potential
spaces.

## Main declarations

* `TemperedDistribution.MemSobolev.of_ae_eq_conj`: the conjugate of an `L²` function in `H^s`
  lies in `H^s`.
* `TemperedDistribution.MemSobolev.norm_toBesselPotentialSpace_of_ae_eq_conj`: it has the same
  `H^s` norm.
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

/-- **`H^s` is closed under complex conjugation.** If an `L²` function `u` lies in `H^s`, so does
every `L²` function agreeing almost everywhere with `conj u`. -/
theorem MemSobolev.of_ae_eq_conj {s : ℝ} {u u' : Lp ℂ 2 (volume : Measure E)}
    (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))) (hu' : u' =ᵐ[volume] fun x ↦ conj (u x)) :
    MemSobolev s 2 (u' : 𝓢'(E, ℂ)) := by
  have hc := hu.compLp_conj (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  rw [Lp.starL_compLp] at hc
  rwa [show u' = star u from Lp.ext (hu'.trans (Lp.coeFn_star u).symm)]

/-- **Complex conjugation is an isometry of `H^s`.** Let `u` be an `L²` function in `H^s`, and `u'`
an `L²` function agreeing almost everywhere with `conj u`. Then `u'` has the same `H^s` norm as
`u`. -/
theorem MemSobolev.norm_toBesselPotentialSpace_of_ae_eq_conj {s : ℝ}
    {u u' : Lp ℂ 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ)))
    (hu' : u' =ᵐ[volume] fun x ↦ conj (u x)) (hu'' : MemSobolev s 2 (u' : 𝓢'(E, ℂ))) :
    ‖hu''.toBesselPotentialSpace‖ = ‖hu.toBesselPotentialSpace‖ := by
  have heq : u' = star u := Lp.ext (hu'.trans (Lp.coeFn_star u).symm)
  -- `u'` is the conjugate-linear postcomposition of `u` with `conj`.
  have h : hu''.toBesselPotentialSpace = BesselPotentialSpace.conjPostcomp E s 2
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap hu.toBesselPotentialSpace := by
    ext1
    rw [hu''.toBesselPotentialSpace_toDistr, BesselPotentialSpace.toDistr_conjPostcomp,
      hu.toBesselPotentialSpace_toDistr, conjPostcompCLM_toTemperedDistribution_eq,
      Lp.starL_compLp, heq]
  rw [h, BesselPotentialSpace.norm_conjPostcomp_apply _ (fun x ↦ by simp)]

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
