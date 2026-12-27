/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Comparison
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.LpSpace.Modulation

/-!
# Centered shifts of Schwartz functions

On a finite-dimensional real inner product space `E`, the centered time-frequency shift
`TauCeti.TimeFrequencyAnalysis.centeredShift z` is the `L²` Schrödinger operator of `innerₗ E` at
the point `⟨1, ofAdd (-z.1, z.2)⟩` of its Heisenberg group
(`TauCeti.TimeFrequencyAnalysis.centeredShift_eq_schroedingerLp`). Taking `L²` classes commutes
with the Schrödinger operators of the Schwartz model (`LinearMap.toLp_schroedingerSchwartz`), so
the centered shift of the class of a Schwartz function is the class of a Schwartz function.

The centered shifts `centeredShift (0, y)` are the modulations by `𝐞 ⟪·, y⟫`, so their
derivative in `L²` is that of
`MeasureTheory.Lp.hasFDerivAt_fderivModulation_of_ae_eq_fourierChar_inner_smul`; on the class of a
Schwartz function `f`, the derivative at `y = 0` in the direction `h` is the class of the Schwartz
function `2πi ⟪·, h⟫ f`.

## Main results

* `TauCeti.TimeFrequencyAnalysis.centeredShift_toLp`: the centered shift of the class of a
  Schwartz function is the class of a Schwartz function, its image under the Schwartz model of the
  Schrödinger representation.
* `TauCeti.TimeFrequencyAnalysis.hasDerivAt_centeredShift_toLp`: the centered shifts
  `τ ↦ centeredShift (0, τ • h)` of the class of a Schwartz function `f` have derivative
  `2πi ⟪·, h⟫ f` at `0` in `L²`.

## References

* The centered shift is that of `TauCeti.Analysis.Fourier.STFT.Basic`; the Schwartz model of the
  Schrödinger representation and its comparison with the `L²` model are those of
  `TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Schwartz` and
  `TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Comparison`.
* The derivative of the modulations in `L²` is that of
  `TauCeti.Analysis.Fourier.LpSpace.Modulation`.
-/

public section

open MeasureTheory
open scoped SchwartzMap
open scoped InnerProductSpace Real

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

/-- **The derivative of the modulations of a Schwartz function.** For a Schwartz function `f`
and a direction `h`, the centered shifts `τ ↦ centeredShift (0, τ • h)` of `f`, which modulate
`f` by `𝐞 ⟪·, τ • h⟫`, have derivative at `0` in `L²` the class of `ζ ↦ 2πi ⟪ζ, h⟫ f(ζ)`. -/
theorem hasDerivAt_centeredShift_toLp (f : 𝓢(E, ℂ)) (h : E) :
    HasDerivAt (fun τ : ℝ ↦ centeredShift (0, τ • h) (f.toLp 2 volume))
      ((SchwartzMap.smulLeftCLM ℂ (fun ζ : E ↦ (⟪ζ, h⟫_ℝ * (2 * π * Complex.I) : ℂ)) f).toLp 2
        volume) 0 := by
  -- `‖ζ‖ f(ζ)` is square integrable, and so is the Schwartz function `2πi ⟪ζ, h'⟫ f(ζ)`.
  have hf₁ : MemLp (fun ζ ↦ ‖ζ‖ • f ζ) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
    refine (f.integrable_norm_pow_mul_norm_sq 2).congr (.of_forall fun ζ ↦ ?_)
    simp [mul_pow]
  have hfh (h' : E) :
      MemLp (fun ζ ↦ (⟪ζ, h'⟫_ℝ * (2 * π * Complex.I) : ℂ) • f ζ) 2 volume := by
    convert (SchwartzMap.smulLeftCLM ℂ (fun ζ : E ↦ (⟪ζ, h'⟫_ℝ * (2 * π * Complex.I) : ℂ))
      f).memLp 2 two_ne_zero (μ := volume) using 1
    funext ζ
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  -- The centered shifts by `(0, y)` are the modulations `𝐞 ⟪·, y⟫ f`.
  have hmod : HasFDerivAt (fun y ↦ centeredShift (0, y) (f.toLp 2 volume))
      (Lp.fderivModulation hfh 0) 0 := by
    refine Lp.hasFDerivAt_fderivModulation_of_ae_eq_fourierChar_inner_smul
      (f.memLp 2 two_ne_zero) hf₁ hfh (fun y ↦ ?_) 0
    filter_upwards [coeFn_centeredShift (0, y) (f.toLp 2 volume), f.coeFn_toLp two_ne_zero]
      with ζ h1 h2
    simp [h1, h2]
  refine (hmod.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const h)
    (by simp)).congr_deriv (Lp.ext ?_)
  -- At `y = 0` the modulation is trivial, so the derivative is the class of `2πi ⟪ζ, h⟫ f(ζ)`.
  filter_upwards [Lp.coeFn_fderivModulation hfh 0 _,
    (SchwartzMap.smulLeftCLM ℂ (fun ζ : E ↦ (⟪ζ, h⟫_ℝ * (2 * π * Complex.I) : ℂ)) f).coeFn_toLp
      two_ne_zero] with ζ h1 h2
  rw [h1, h2, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp

end TauCeti.TimeFrequencyAnalysis
