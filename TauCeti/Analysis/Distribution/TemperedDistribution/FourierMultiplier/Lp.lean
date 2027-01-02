/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Operator.CodRestrict

/-!
# Fourier multipliers with Schwartz symbols as operators on `Lᵖ`

Let `σ` be a Schwartz function on a finite-dimensional real inner product space `E`. For every
`1 ≤ p ≤ ∞` the Fourier multiplier `σ(D) = 𝓕⁻ σ 𝓕` on tempered distributions maps `Lᵖ` to itself,
with `‖σ(D) f‖_p ≤ ‖𝓕⁻ σ‖₁ ‖f‖_p`
(`TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le`). This file bundles it as a
bounded operator on `Lᵖ(E, F)`.

## Main declarations

* `SchwartzMap.fourierMultiplierLp`: the bounded operator `f ↦ σ(D) f` on `Lᵖ`, characterized by
  `SchwartzMap.toTemperedDistribution_fourierMultiplierLp` and
  `SchwartzMap.fourierMultiplierLp_eq_iff`.
* `SchwartzMap.norm_fourierMultiplierLp_le`: its norm is at most `∫ ‖𝓕⁻ σ x‖ dx`.
* `SchwartzMap.fourierMultiplierLp_toLp`: on Schwartz functions it is Mathlib's
  `SchwartzMap.fourierMultiplierCLM`.
* `SchwartzMap.fourierMultiplierLp_mem_closure_range_toLp`: it preserves the `Lᵖ` closure of the
  Schwartz functions.
* `SchwartzMap.fourierMultiplierLp_ae_eq_fourierMultiplierCLM`: on `Lᵖ ∩ L²` it agrees with the `L²`
  Fourier multiplier `MeasureTheory.Lp.fourierMultiplierCLM`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 2.5.
-/

public section

open FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (F) in
/-- The Fourier multiplier with Schwartz symbol `σ` on `Lᵖ`, `1 ≤ p ≤ ∞`: the bounded operator
`f ↦ σ(D) f = 𝓕⁻ (σ • 𝓕 f)` on `Lᵖ(E, F)`. -/
noncomputable def fourierMultiplierLp (σ : 𝓢(E, ℂ)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  ((TemperedDistribution.fourierMultiplierCLM F σ).toLinearMap ∘ₗ
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap).mkContinuousCodRestrictOfInjective
      (Lp.toTemperedDistributionCLM F volume p).toLinearMap Lp.toTemperedDistribution_injective
      ⟨_, fun f ↦ (exists_fourierMultiplierCLM_eq_and_norm_le σ f).imp fun _ h ↦ ⟨h.1.symm, h.2⟩⟩

/-- The tempered distribution of `σ.fourierMultiplierLp F p f` is `σ(D) f`. -/
@[simp]
theorem toTemperedDistribution_fourierMultiplierLp (σ : 𝓢(E, ℂ))
    (f : Lp F p (volume : Measure E)) :
    (σ.fourierMultiplierLp F p f : 𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F σ (f : 𝓢'(E, F)) :=
  LinearMap.mkContinuousCodRestrictOfInjective_comp_apply _
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap _ _ f

/-- `σ.fourierMultiplierLp F p f` is the `Lᵖ` function that represents `σ(D) f`. -/
theorem fourierMultiplierLp_eq_iff {σ : 𝓢(E, ℂ)} {f g : Lp F p (volume : Measure E)} :
    σ.fourierMultiplierLp F p f = g ↔
      TemperedDistribution.fourierMultiplierCLM F σ (f : 𝓢'(E, F)) = g := by
  rw [← toTemperedDistribution_fourierMultiplierLp, Lp.toTemperedDistribution_injective.eq_iff]

variable (F p) in
/-- The norm of the Fourier multiplier with Schwartz symbol `σ` on `Lᵖ` is at most the `L¹` norm of
its kernel `𝓕⁻ σ`. -/
theorem norm_fourierMultiplierLp_le (σ : 𝓢(E, ℂ)) :
    ‖σ.fourierMultiplierLp F p‖ ≤ ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ :=
  LinearMap.norm_mkContinuousCodRestrictOfInjective_le _ _ _ (by positivity) fun f ↦
    (exists_fourierMultiplierCLM_eq_and_norm_le σ f).imp fun _ h ↦ ⟨h.1.symm, h.2⟩

/-- On Schwartz functions, the Fourier multiplier with Schwartz symbol `σ` on `Lᵖ` is the one on
Schwartz space. -/
@[simp]
theorem fourierMultiplierLp_toLp (σ : 𝓢(E, ℂ)) (g : 𝓢(E, F)) :
    σ.fourierMultiplierLp F p (g.toLp p) = (SchwartzMap.fourierMultiplierCLM F σ g).toLp p := by
  rw [fourierMultiplierLp_eq_iff, Lp.toTemperedDistribution_toLp_eq,
    Lp.toTemperedDistribution_toLp_eq,
    fourierMultiplierCLM_toTemperedDistributionCLM_eq σ.hasTemperateGrowth]

/-- **Fourier multipliers with Schwartz symbols preserve the `Lᵖ` closure of the Schwartz
functions.** -/
theorem fourierMultiplierLp_mem_closure_range_toLp (σ : 𝓢(E, ℂ))
    {f : Lp F p (volume : Measure E)} (hf : f ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p)) :
    σ.fourierMultiplierLp F p f ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p) :=
  map_mem_closure (σ.fourierMultiplierLp F p).continuous hf <|
    Set.forall_mem_range.2 fun g ↦ ⟨_, (fourierMultiplierLp_toLp σ g).symm⟩

/-- **The `Lᵖ` and the `L²` Fourier multipliers agree.** If `f ∈ Lᵖ` and `f' ∈ L²` are almost
everywhere equal, then `σ(D) f` in `Lᵖ` is almost everywhere equal to the `L²` Fourier multiplier
with symbol `σ` applied to `f'`. The symbol enters as any element of `L^∞` almost everywhere equal
to `σ`. -/
theorem fourierMultiplierLp_ae_eq_fourierMultiplierCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : 𝓢(E, ℂ)} {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] σ) {f : Lp H p (volume : Measure E)} {f' : Lp H 2 (volume : Measure E)}
    (hf : f =ᵐ[volume] f') :
    σ.fourierMultiplierLp H p f =ᵐ[volume] Lp.fourierMultiplierCLM H m f' := by
  have hσ : MemLp σ ∞ volume := σ.memLp_top
  obtain rfl : m = hσ.toLp _ := Lp.ext (hm.trans hσ.coeFn_toLp.symm)
  rw [← Lp.toTemperedDistribution_eq_toTemperedDistribution_iff,
    toTemperedDistribution_fourierMultiplierLp,
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hf,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq f' σ.hasTemperateGrowth hσ]

end SchwartzMap
