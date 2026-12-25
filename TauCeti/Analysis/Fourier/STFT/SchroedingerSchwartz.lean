/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Comparison

/-!
# Centered shifts of Schwartz functions

On a finite-dimensional real inner product space `E`, the centered time-frequency shift
`TauCeti.TimeFrequencyAnalysis.centeredShift z` is the `L²` Schrödinger operator of `innerₗ E` at
the point `⟨1, ofAdd (-z.1, z.2)⟩` of its Heisenberg group
(`TauCeti.TimeFrequencyAnalysis.centeredShift_eq_schroedingerLp`). Taking `L²` classes commutes
with the Schrödinger operators of the Schwartz model (`LinearMap.toLp_schroedingerSchwartz`), so
the centered shift of the class of a Schwartz function is the class of a Schwartz function.

## Main results

* `TauCeti.TimeFrequencyAnalysis.centeredShift_toLp`: the centered shift of the class of a
  Schwartz function is the class of a Schwartz function, its image under the Schwartz model of the
  Schrödinger representation.

## References

* The centered shift is that of `TauCeti.Analysis.Fourier.STFT.Basic`; the Schwartz model of the
  Schrödinger representation and its comparison with the `L²` model are those of
  `TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Schwartz` and
  `TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Comparison`.
-/

public section

open MeasureTheory
open scoped SchwartzMap

namespace TauCeti.TimeFrequencyAnalysis

-- The Heisenberg group of `innerₗ E` is the central extension with trivial action, as for
-- `centeredShift`.
attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The centered shift of the class of a Schwartz function `f` is the class of a Schwartz function:
the image of `f` under the Schrödinger operator of the Schwartz model
`LinearMap.schroedingerSchwartz` at the point that defines `centeredShift z`. -/
theorem centeredShift_toLp (z : E × E) (f : 𝓢(E, ℂ)) :
    centeredShift z (f.toLp 2 volume) =
      ((innerₗ E).schroedingerSchwartz (Circle.coeHom.compAddChar Real.fourierChar) ℂ
        (continuous_subtypeVal.comp Real.continuous_fourierChar)
        (fun s ↦ Circle.norm_coe (Real.fourierChar s))
        (fun _ ↦ continuous_id.inner continuous_const)
        ⟨1, Multiplicative.ofAdd (-z.1, z.2)⟩ f).toLp 2 volume :=
  (centeredShift_eq_schroedingerLp z _).trans (LinearMap.toLp_schroedingerSchwartz _ _ _ _ _).symm

end TauCeti.TimeFrequencyAnalysis
