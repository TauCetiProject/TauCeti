/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Hilbert-valued conditional expectation in `L²`

On an `m`-measurable set `s` of finite measure, Mathlib's `MeasureTheory.condExpL2` projection of a
class `f` in `L²(μ; H)` is the conditional expectation of `f` for the restricted measure
`μ.restrict s`. This holds for every measure `μ`, also when the trimmed measure `μ.trim hm` is not
σ-finite and `μ[f | m]` is zero by convention.

The other results assume that `μ.trim hm` is σ-finite; otherwise `μ[g | m] = 0` holds for every
function `g`. Under this assumption, an integrable, square-integrable function whose conditional
expectation given `m` vanishes is orthogonal in `L²(μ; H)` to every square-integrable
`m`-measurable function. This is the self-adjointness of the `MeasureTheory.condExpL2` projection,
transported to `MeasureTheory.condExp` by `MeasureTheory.MemLp.condExpL2_ae_eq_condExp'`. The
Pythagorean identity in `L²` follows.

## Main results

* `MeasureTheory.condExpL2_ae_eq_restrict_condExp_restrict`: for an arbitrary measure, on an
  `m`-measurable set of finite measure, the `L²` projection is the conditional expectation for the
  restricted measure.
* `MeasureTheory.integral_inner_eq_zero_of_condExp_eq_zero`: if `μ.trim hm` is σ-finite, an
  integrable, square-integrable function with vanishing conditional expectation is orthogonal to the
  square-integrable `m`-measurable functions.
* `MeasureTheory.eLpNorm_add_sq_eq_of_condExp_eq_zero`: the corresponding Pythagorean identity in
  `L²`, again if `μ.trim hm` is σ-finite.
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H]

/-- On an `m`-measurable set `s` of finite measure, the `L²` conditional expectation of `f` is
almost everywhere the conditional expectation of `f` for the restricted measure `μ.restrict s`. The
trimmed measure `μ.trim hm` need not be σ-finite. -/
theorem condExpL2_ae_eq_restrict_condExp_restrict (hm : m ≤ m₀) (f : Lp H 2 μ) {s : Set Ω}
    (hs : MeasurableSet[m] s) (hμs : μ s ≠ ∞) :
    (condExpL2 H 𝕜 hm f : Ω → H) =ᵐ[μ.restrict s] (μ.restrict s)[f | m] := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  refine ae_eq_condExp_of_forall_setIntegral_eq hm
    (integrableOn_Lp_of_measure_ne_top f one_le_two hμs)
    (fun t _ _ => (integrableOn_condExpL2_of_measure_ne_top hm hμs f).integrableOn)
    (fun t ht _ => ?_) (aestronglyMeasurable_condExpL2 hm f).restrict
  rw [Measure.restrict_restrict (hm t ht)]
  exact integral_condExpL2_eq hm f (ht.inter hs)
    (measure_ne_top_of_subset Set.inter_subset_right hμs)

/-- Let the trimmed measure `μ.trim hm` be σ-finite. An integrable and square-integrable function
`g` with `μ[g | m] = 0` is orthogonal in `L²(μ; H)` to every square-integrable a.e. `m`-measurable
function `f`. -/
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
/-- **Pythagoras for conditionally centred functions.** Let the trimmed measure `μ.trim hm` be
σ-finite. If `f` is square-integrable and a.e. `m`-measurable and `g` is integrable and
square-integrable with `μ[g | m] = 0`, then `‖f + g‖₂² = ‖f‖₂² + ‖g‖₂²` in a Hilbert space over
`𝕜`. -/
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
