/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Orthogonality of conditionally centred Hilbert-valued functions

An integrable, square-integrable function whose conditional expectation given `m` vanishes is
orthogonal in `L²(μ; H)` to every square-integrable `m`-measurable function. This is the
self-adjointness of Mathlib's `MeasureTheory.condExpL2` projection, transported to
`MeasureTheory.condExp` by `MeasureTheory.MemLp.condExpL2_ae_eq_condExp`. The Pythagorean
identity in `L²` follows.

## Main results

* `MeasureTheory.integral_inner_eq_zero_of_condExp_eq_zero`: orthogonality of an integrable
  function with vanishing conditional expectation to the conditioning-measurable functions.
* `MeasureTheory.eLpNorm_add_sq_eq_of_condExp_eq_zero`: the corresponding Pythagorean identity in
  `L²`.
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H]

/-- An integrable and square-integrable function `g` with `μ[g | m] = 0` is orthogonal in
`L²(μ; H)` to every square-integrable a.e. `m`-measurable function `f`. -/
theorem integral_inner_eq_zero_of_condExp_eq_zero (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f g : Ω → H} (hf : AEStronglyMeasurable[m] f μ) (hf₂ : MemLp f 2 μ) (hg₁ : Integrable g μ)
    (hg₂ : MemLp g 2 μ) (hg : μ[g | m] =ᵐ[μ] 0) : ∫ ω, ⟪g ω, f ω⟫_𝕜 ∂μ = 0 := by
  have h := inner_condExpL2_eq_inner_fun (𝕜 := 𝕜) hm (hg₂.toLp g) (hf₂.toLp f)
    (hf.congr hf₂.coeFn_toLp.symm)
  rw [L2.inner_def, L2.inner_def] at h
  have hzero : ∫ ω, ⟪(condExpL2 H 𝕜 hm (hg₂.toLp g) : Ω →₂[μ] H) ω, hf₂.toLp f ω⟫_𝕜 ∂μ = 0 :=
    integral_eq_zero_of_ae <| by
      filter_upwards [hg₂.condExpL2_ae_eq_condExp' (𝕜 := 𝕜) hm hg₁, hg] with ω h₁ h₂
      simp [h₁, h₂]
  rw [hzero] at h
  refine (integral_congr_ae ?_).trans h.symm
  filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂]

variable (𝕜) in
include 𝕜 in
/-- **Pythagoras for conditionally centred functions.** If `f` is square-integrable and
a.e. `m`-measurable and `g` is integrable and square-integrable with `μ[g | m] = 0`, then
`‖f + g‖₂² = ‖f‖₂² + ‖g‖₂²` in a Hilbert space over `𝕜`. -/
theorem eLpNorm_add_sq_eq_of_condExp_eq_zero (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f g : Ω → H} (hf : AEStronglyMeasurable[m] f μ) (hf₂ : MemLp f 2 μ) (hg₁ : Integrable g μ)
    (hg₂ : MemLp g 2 μ) (hg : μ[g | m] =ᵐ[μ] 0) :
    eLpNorm (f + g) 2 μ ^ 2 = eLpNorm f 2 μ ^ 2 + eLpNorm g 2 μ ^ 2 := by
  have hinner : ⟪hg₂.toLp g, hf₂.toLp f⟫_𝕜 = 0 := by
    rw [L2.inner_def, ← integral_inner_eq_zero_of_condExp_eq_zero (𝕜 := 𝕜) hm hf hf₂ hg₁ hg₂ hg]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with ω h₁ h₂
    rw [h₁, h₂]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_eq_zero_symm.1 hinner)
  rw [← MemLp.toLp_add, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h
  -- Transport the real identity `h` back to `ℝ≥0∞`, where all three norms are finite.
  have hf' := hf₂.eLpNorm_ne_top
  have hg' := hg₂.eLpNorm_ne_top
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp [(hf₂.add hg₂).eLpNorm_ne_top])
    (by simp [hf', hg']), ENNReal.toReal_add (by simp [hf']) (by simp [hg'])]
  simpa only [sq, ENNReal.toReal_mul] using h

end MeasureTheory
