/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The conditional expectation on `L∞` under a change of density

Let `m ≤ m0` be a sub-σ-algebra on which `μ` is σ-finite. For an `m`-measurable density
`ρ : α → (0, ∞)`, the measure `ρ · μ` has the null sets of `μ`, is σ-finite on `m`
(`TauCeti.sigmaFinite_trim_withDensity`), and has the same conditional expectation on `L∞` as `μ`
(`TauCeti.condExpLinftyCLM_withDensity_ae_eq`): a bounded function `g` lies in `L∞` of both
measures, and `E_{ρ·μ}[g | m] = E_μ[g | m]` almost everywhere.

Choosing for `ρ` an everywhere positive `m`-measurable function with finite integral, which exists
because `μ` is σ-finite on `m`, gives a finite measure `w · μ` with the null sets of `μ` for which
the conditional expectation on `L∞` is Mathlib's conditional expectation `(w · μ)[g | m]`
(`TauCeti.exists_condExpLinftyCLM_ae_eq_condExp_withDensity`).

These are the change of density and the finite equivalent measure of the
SchattenClassesAndSchurMultipliers roadmap, §2.5.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedSpace 𝕜 F]
  {m m0 : MeasurableSpace α} {hm : m ≤ m0} {μ : Measure α}

/-- An `m`-measurable finite density preserves σ-finiteness on `m`. -/
theorem sigmaFinite_trim_withDensity [SigmaFinite (μ.trim hm)] {ρ : α → ℝ≥0}
    (hρm : Measurable[m] ρ) : SigmaFinite ((μ.withDensity fun x ↦ ρ x).trim hm) := by
  rw [trim_withDensity hm hρm.coe_nnreal_ennreal]
  infer_instance

omit [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F] in
/-- A bounded function for `μ` is bounded for every measure absolutely continuous with respect
to `μ`. -/
theorem memLp_top_of_absolutelyContinuous {ν : Measure α} {g : α → F} (hg : MemLp g ∞ μ)
    (hνμ : ν ≪ μ) : MemLp g ∞ ν :=
  memLp_top_of_bound (hg.aestronglyMeasurable.mono_ac hνμ) _
    (hνμ.ae_le (ae_le_lpNorm_exponent_top hg))

variable [SigmaFinite (μ.trim hm)]

/-- **Change of density.** For an everywhere positive `m`-measurable density `ρ`, the conditional
expectation on `L∞` for `ρ · μ` agrees with that for `μ`. The σ-finiteness of `ρ · μ` on `m` is
`TauCeti.sigmaFinite_trim_withDensity`. -/
theorem condExpLinftyCLM_withDensity_ae_eq {ρ : α → ℝ≥0} (hρm : Measurable[m] ρ)
    (hρ : ∀ x, 0 < ρ x) [SigmaFinite ((μ.withDensity fun x ↦ ρ x).trim hm)] {g : α → F}
    (hg : MemLp g ∞ μ) :
    condExpLinftyCLM 𝕜 F hm (μ.withDensity fun x ↦ ρ x)
        ((memLp_top_of_absolutelyContinuous hg (withDensity_absolutelyContinuous _ _)).toLp g) =ᵐ[μ]
      condExpLinftyCLM 𝕜 F hm μ (hg.toLp g) := by
  set ν := μ.withDensity fun x ↦ (ρ x : ℝ≥0∞)
  have hρm0 : Measurable ρ := hρm.mono hm le_rfl
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous' hρm0.coe_nnreal_ennreal.aemeasurable
    (Eventually.of_forall fun x ↦ ENNReal.coe_ne_zero.2 (hρ x).ne')
  have hgν := memLp_top_of_absolutelyContinuous hg
    (withDensity_absolutelyContinuous μ fun x ↦ (ρ x : ℝ≥0∞))
  set h := condExpLinftyCLM 𝕜 F hm ν (hgν.toLp g)
  -- `h` is `m`-measurable and bounded for `μ`, because `μ ≪ ν`
  have hhm : AEStronglyMeasurable[m] h μ := by
    obtain ⟨h', hh'm, hhh'⟩ := aestronglyMeasurable_condExpLinftyCLM 𝕜 (hm := hm) (hgν.toLp g)
    exact ⟨h', hh'm, hμν.ae_le hhh'⟩
  have hhμ : MemLp h ∞ μ := memLp_top_of_bound (hhm.mono hm) ‖h‖
    (hμν.ae_le (Lp.ae_norm_le_norm_top h))
  refine ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 (hg.toLp g)
    (fun s _ hs ↦ ?_) (fun s hs hμs ↦ ?_) hhm
  · have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs.ne
    exact (hhμ.restrict s).integrable le_top
  -- test against `ψ = 1_s / ρ`, which is `m`-measurable and `ν`-integrable
  set ψ : α → ℝ := s.indicator fun x ↦ (ρ x : ℝ)⁻¹
  have hψm : StronglyMeasurable[m] ψ :=
    (hρm.coe_nnreal_real.inv.stronglyMeasurable).indicator hs
  have hρψ : (fun x ↦ ρ x • ψ x) = s.indicator fun _ ↦ (1 : ℝ) := by
    ext x
    by_cases hx : x ∈ s
    · simp [ψ, hx, NNReal.smul_def, (hρ x).ne']
    · simp [ψ, hx]
  have hψ : Integrable ψ ν := by
    rw [integrable_withDensity_iff_integrable_smul hρm0, hρψ]
    exact (integrable_indicator_iff (hm s hs)).2 (integrableOn_const hμs.ne)
  -- `∫ ψ • u dν = ∫_s u dμ`
  have hconv (u : α → F) : ∫ x, ψ x • u x ∂ν = ∫ x in s, u x ∂μ := by
    rw [integral_withDensity_eq_integral_smul hρm0, ← integral_indicator (hm s hs)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · simp [ψ, hx, NNReal.smul_def, smul_smul, (hρ x).ne']
    · simp [ψ, hx]
  have key := integral_smul_condExpLinftyCLM_of_aestronglyMeasurable 𝕜 (hm := hm) (hgν.toLp g)
    hψm.aestronglyMeasurable hψ
  rw [hconv, hconv] at key
  rw [key]
  refine setIntegral_congr_ae (hm s hs) ?_
  filter_upwards [hμν.ae_le hgν.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂ _
  rw [h₁, h₂]

/-- **A finite equivalent measure.** There is an everywhere positive `m`-measurable `w` such that
`w · μ` is a finite measure with the null sets of `μ`, for which the conditional expectation on
`L∞` of every bounded `g` is Mathlib's conditional expectation `(w · μ)[g | m]`. -/
theorem exists_condExpLinftyCLM_ae_eq_condExp_withDensity :
    ∃ w : α → ℝ≥0, (∀ x, 0 < w x) ∧ Measurable[m] w ∧
      IsFiniteMeasure (μ.withDensity fun x ↦ w x) ∧ μ ≪ μ.withDensity (fun x ↦ w x) ∧
      ∀ (g : α → F) (hg : MemLp g ∞ μ),
        condExpLinftyCLM 𝕜 F hm μ (hg.toLp g) =ᵐ[μ] (μ.withDensity fun x ↦ w x)[g | m] := by
  obtain ⟨w, hpos, hwm, hlt⟩ :=
    @exists_pos_lintegral_lt_of_sigmaFinite α m (μ.trim hm) _ 1 one_ne_zero
  have hwm0 : Measurable w := hwm.mono hm le_rfl
  have hfin : IsFiniteMeasure (μ.withDensity fun x ↦ w x) := by
    refine isFiniteMeasure_withDensity ?_
    rw [← lintegral_trim hm hwm.coe_nnreal_ennreal]
    exact (hlt.trans ENNReal.one_lt_top).ne
  have hμν : μ ≪ μ.withDensity fun x ↦ (w x : ℝ≥0∞) :=
    withDensity_absolutelyContinuous' hwm0.coe_nnreal_ennreal.aemeasurable
      (Eventually.of_forall fun x ↦ ENNReal.coe_ne_zero.2 (hpos x).ne')
  refine ⟨w, hpos, hwm, hfin, hμν, fun g hg ↦ ?_⟩
  have := sigmaFinite_trim_withDensity hwm (hm := hm) (μ := μ)
  have hgν := memLp_top_of_absolutelyContinuous hg
    (withDensity_absolutelyContinuous μ fun x ↦ (w x : ℝ≥0∞))
  refine (condExpLinftyCLM_withDensity_ae_eq 𝕜 hwm hpos hg).symm.trans ?_
  refine hμν.ae_le ((condExpLinftyCLM_ae_eq_condExp 𝕜 _ ((Lp.memLp _).integrable le_top)).trans ?_)
  exact condExp_congr_ae hgν.coeFn_toLp

end TauCeti
