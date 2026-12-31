/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.Process.StochasticInterval
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
import TauCeti.Probability.Process.SimpleProcess.Density

/-!
# The control measure of an increasing process strictly before a random time

Let `A : ι → Ω → ℝ` be a process with nondecreasing right-continuous paths, `P` a measure on `Ω`
and `τ` a random time. The *control measure* of `A` at `τ` is the measure

`ν_τ(C) = E[A_{τ-} ∫_{(⊥, τ)} 1_C(s, ω) dA_s(ω)]`

on `ι × Ω`, where `A_{τ-}` is the left value `TauCeti.leftValue A τ` and `dA` is the Stieltjes
measure of the path of `A`.

In Métivier's construction of the stochastic integral, a control process `A` of an integrator `X`
(`ContinuousLinearMap.IsControlProcess`) bounds the elementary integrals of simple processes `V`
strictly before a stopping time `τ` by the squared control seminorm
`P.controlNormSq A τ V = E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`. This bound is the squared norm of `V` in
`L²(ν_τ)`. If `ν_τ` is finite, every predictable process in `L²(ν_τ)` is approximated by simple
processes, and the elementary integrals of these approximations converge strictly before `τ`.

The measure only sees times strictly before `τ`, through the open interval `(⊥, τ)` and through the
left value. So if `A` is nonnegative at the initial time, a bound `A_{τ-} ≤ c` with `c < ∞` makes
`ν_τ` finite for a finite measure `P`, even if `A` has a large jump at `τ`. The first time at which
`A` reaches the level `c` satisfies this bound (`TauCeti.leftValue_hittingAfter_Ici_le`).

## Main definitions

* `MeasureTheory.Measure.controlMeasure P A τ`: the control measure `ν_τ`. It is the Doléans measure
  of `A` for the measure `A_{τ-} P`, restricted to the stochastic interval `]]⊥, τ[[`.

## Main statements

Here `P` is s-finite, `A` has measurable values and nondecreasing right-continuous paths, `τ` is
measurable, for instance a stopping time (`MeasureTheory.IsStoppingTime.measurable'`), and the
closed intervals of `ι` are compact.

* `MeasureTheory.Measure.lintegral_controlMeasure`: `∫ f dν_τ = E[A_{τ-} ∫_{(⊥, τ)} f dA]`.
* `MeasureTheory.Measure.lintegral_controlMeasure_eq_controlNormSq`:
  `∫ ‖V‖² dν_τ = P.controlNormSq A τ V`.
* `MeasureTheory.Measure.ae_tendsto_of_tsum_controlNormSq_ne_top`: if the squared control seminorms
  of the processes `U n` are summable, then almost surely `A_{τ-} ∫_{(⊥, τ)} ‖U n‖² dA → 0`.
* `MeasureTheory.Measure.controlMeasure_mono`: `ν_τ` increases with `τ`, and with `A` when `dA`
  increases as well.
* `MeasureTheory.Measure.controlMeasure_const_mul`: for `c ≥ 0`, the control measure of `c A` is
  `c² ν_τ`.
* `MeasureTheory.Measure.controlMeasure_univ_le`: if `A` is nonnegative at the initial time, the
  mass of `ν_τ` is at most `E[A_{τ-}²]`.
* `TauCeti.SimpleProcess.exists_controlNormSq_sub_lt`: if `ν_τ` is finite, every predictable
  process `V` with `P.controlNormSq A τ V < ∞` is approximated by simple processes `W`, in the sense
  that `P.controlNormSq A τ (W - V)` is as small as wanted.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§23–24.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/ControlMeasure.lean` by Rémy Degenne, declarations `controlMeasure`,
`lintegral_controlMeasure` and `controlMeasure_univ_le`. There the measure is defined by a density
on `ι × Ω`, and `τ` is a stopping time.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {P : Measure Ω} {A A' : ι → Ω → ℝ} {τ σ : Ω → WithTop ι}

namespace Measure

/-- The **control measure** `ν_τ(C) = E[A_{τ-} ∫_{(⊥, τ)} 1_C(s, ω) dA_s(ω)]` on `ι × Ω` of a
process `A` at a random time `τ`: the Doléans measure of `A` for the measure on `Ω` with density
`A_{τ-}` with respect to `P`, restricted to the stochastic interval `]]⊥, τ[[`. The formula holds if
the closed intervals of `ι` are compact, `P` is s-finite, `A` has measurable values and
nondecreasing right-continuous paths and `τ` is measurable (`controlMeasure_apply`,
`lintegral_controlMeasure`). -/
def controlMeasure (P : Measure Ω) (A : ι → Ω → ℝ) (τ : Ω → WithTop ι) : Measure (ι × Ω) :=
  ((P.withDensity (leftValue A τ)).doleansMeasureOfMono A).restrict (stochIoo (fun _ ↦ ⊥) τ)

/-- The control measure as a restricted Doléans measure. -/
theorem controlMeasure_def (P : Measure Ω) (A : ι → Ω → ℝ) (τ : Ω → WithTop ι) :
    P.controlMeasure A τ = ((P.withDensity (leftValue A τ)).doleansMeasureOfMono A).restrict
      (stochIoo (fun _ ↦ ⊥) τ) := (rfl)

instance : SFinite (P.controlMeasure A τ) := by
  rw [controlMeasure_def]
  infer_instance

/-- There is no time strictly before `⊥`, so the control measure at `⊥` is `0`. -/
@[simp]
theorem controlMeasure_bot (P : Measure Ω) (A : ι → Ω → ℝ) :
    P.controlMeasure A (fun _ ↦ ⊥) = 0 := by
  have h : stochIoo (fun _ : Ω ↦ (⊥ : WithTop ι)) (fun _ ↦ ⊥) = ∅ := by
    ext p
    simp [mem_stochIoo]
  rw [controlMeasure_def, h, restrict_empty]

/-- The control measure is carried by the stochastic interval `]]⊥, τ[[`. -/
theorem ae_mem_stochIoo_controlMeasure (P : Measure Ω) (A : ι → Ω → ℝ) (hτ : Measurable τ) :
    ∀ᵐ p ∂P.controlMeasure A τ, p ∈ stochIoo (fun _ ↦ ⊥) τ := by
  rw [controlMeasure_def]
  exact ae_restrict_mem (measurableSet_stochIoo measurable_const hτ)

/-- The control measure increases with the random time `τ`, and with the process `A` when both the
values and the Stieltjes measures of the paths increase. Only the larger family of Stieltjes
measures has to be measurable. -/
theorem controlMeasure_mono [SFinite P]
    (hdA' : Measurable fun ω ↦ stieltjesMeasureOfMono (A' · ω))
    (h_le : ∀ᵐ ω ∂P, ∀ t, A t ω ≤ A' t ω)
    (h_dA : ∀ᵐ ω ∂P, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω))
    (hτσ : τ ≤ᵐ[P] σ) :
    P.controlMeasure A τ ≤ P.controlMeasure A' σ := by
  have h_ac := withDensity_absolutelyContinuous P (leftValue A τ)
  rw [controlMeasure_def, controlMeasure_def]
  refine restrict_mono' ?_ (doleansMeasureOfMono_mono hdA' (withDensity_mono ?_) (h_ac.ae_le h_dA))
  · -- `]]⊥, τ[[ ⊆ ]]⊥, σ[[` outside `ι × {σ < τ}`, a null set for the Doléans measure
    refine measure_mono_null (fun p hp ↦ ?_)
      (doleansMeasureOfMono_univ_prod_eq_zero A (h_ac (ae_iff.1 hτσ)))
    refine ⟨mem_univ _, fun h ↦ hp fun hpτ ↦ ?_⟩
    exact mem_stochIoo.2 ⟨(mem_stochIoo.1 hpτ).1, (mem_stochIoo.1 hpτ).2.trans_le h⟩
  · filter_upwards [h_le, hτσ] with ω h_le hτσ
    exact (leftValue_mono fun t _ ↦ h_le t).trans (leftValue_mono_right hτσ)

/-- The control measure increases with the random time. -/
theorem controlMeasure_mono_right [SFinite P] (hτσ : τ ≤ᵐ[P] σ) :
    P.controlMeasure A τ ≤ P.controlMeasure A σ := by
  by_cases hdA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω)
  · exact controlMeasure_mono hdA (ae_of_all _ fun _ _ ↦ le_rfl) (ae_of_all _ fun _ ↦ le_rfl) hτσ
  · simp [controlMeasure_def, hdA]

/-- The control measure is homogeneous of degree `2` in the process: that of `c A` is `c²` times
that of `A`, for `c ≥ 0`. -/
theorem controlMeasure_const_mul {c : ℝ} (hc : 0 ≤ c) :
    P.controlMeasure (fun t ω ↦ c * A t ω) τ = ENNReal.ofReal c ^ 2 • P.controlMeasure A τ := by
  have h_left : leftValue (fun t ω ↦ c * A t ω) τ = ENNReal.ofReal c • leftValue A τ :=
    funext fun ω ↦ leftValue_const_mul hc
  rw [controlMeasure_def, controlMeasure_def, h_left, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    doleansMeasureOfMono_const_mul hc, doleansMeasureOfMono_smul_left, smul_smul, ← sq,
    restrict_smul]

/-- The integral along the path `ω` of a function restricted to the stochastic interval `]]⊥, τ[[`
is its integral over `(⊥, τ ω)`. -/
private theorem lintegral_indicator_stochIoo_bot (hτ : Measurable τ) (f : ι × Ω → ℝ≥0∞) (ω : Ω)
    (ν : Measure ι) :
    ∫⁻ s, (stochIoo (fun _ ↦ ⊥) τ).indicator f (s, ω) ∂ν =
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω) ∂ν := by
  have h_slice (s : ι) : (s, ω) ∈ stochIoo (fun _ ↦ ⊥) τ ↔ ⊥ < s ∧ (s : WithTop ι) < τ ω := by
    rw [mem_stochIoo, ← WithTop.coe_bot, WithTop.coe_lt_coe]
  have hJω : MeasurableSet {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω} := by
    have h_eq : {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω}
        = (fun s ↦ (s, ω)) ⁻¹' stochIoo (fun _ ↦ ⊥) τ := Set.ext fun s ↦ (h_slice s).symm
    rw [h_eq]
    exact measurable_prodMk_right (measurableSet_stochIoo measurable_const hτ)
  rw [← lintegral_indicator hJω]
  simp only [indicator, h_slice, mem_ofPred_eq]

variable [CompactIccSpace ι] [SFinite P]

section Integral

variable (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
  (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hτ : Measurable τ)

include hA hA_mono hA_rc hτ

/-- The integral of a nonnegative function for the control measure is
`E[A_{τ-} ∫_{(⊥, τ)} f(s, ω) dA_s(ω)]`. -/
theorem lintegral_controlMeasure {f : ι × Ω → ℝ≥0∞} (hf : AEMeasurable f (P.controlMeasure A τ)) :
    ∫⁻ p, f p ∂P.controlMeasure A τ
      = ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
          ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  have hJ : MeasurableSet (stochIoo (fun _ ↦ ⊥) τ) := measurableSet_stochIoo measurable_const hτ
  have hdA := measurable_stieltjesMeasureOfMono hA hA_mono hA_rc
  rw [controlMeasure_def] at hf ⊢
  have hf' := (aemeasurable_indicator_iff hJ).2 hf
  rw [← lintegral_indicator hJ, lintegral_doleansMeasureOfMono hdA hf',
    lintegral_withDensity_eq_lintegral_mul₀' (measurable_leftValue hA hA_rc hτ).aemeasurable
      (hf'.lintegral_stieltjesMeasureOfMono hdA)]
  simp only [Pi.mul_apply, lintegral_indicator_stochIoo_bot hτ]

/-- The integral of `‖V‖²` for the control measure is the squared control seminorm of `V`. -/
theorem lintegral_controlMeasure_eq_controlNormSq {E : Type*} [ENorm E] {V : ι → Ω → E}
    (hV : AEMeasurable (fun p : ι × Ω ↦ ‖V p.1 p.2‖ₑ) (P.controlMeasure A τ)) :
    ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂P.controlMeasure A τ = P.controlNormSq A τ V := by
  rw [lintegral_controlMeasure hA hA_mono hA_rc hτ (hV.pow_const 2), controlNormSq_def]

/-- **Almost sure convergence from summable control seminorms.** If the squared control seminorms at
`τ` of a sequence of processes `U n` with jointly measurable norms are summable, then almost surely
`A_{τ-} ∫_{(⊥, τ)} ‖U n‖² dA → 0`. -/
theorem ae_tendsto_of_tsum_controlNormSq_ne_top {E : Type*} [ENorm E] {U : ℕ → ι → Ω → E}
    (hU : ∀ n, Measurable fun p : ι × Ω ↦ ‖U n p.1 p.2‖ₑ)
    (h : ∑' n, P.controlNormSq A τ (U n) ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ leftValue A τ ω *
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖U n s ω‖ₑ ^ 2
        ∂stieltjesMeasureOfMono (A · ω)) atTop (𝓝 0) := by
  have h_meas (n : ℕ) : AEMeasurable (fun ω ↦ leftValue A τ ω *
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖U n s ω‖ₑ ^ 2
        ∂stieltjesMeasureOfMono (A · ω)) P := by
    simp only [← lintegral_indicator_stochIoo_bot hτ fun p ↦ ‖U n p.1 p.2‖ₑ ^ 2]
    exact (measurable_leftValue hA hA_rc hτ).aemeasurable.mul
      ((((hU n).pow_const 2).indicator (measurableSet_stochIoo measurable_const hτ)).aemeasurable
        |>.lintegral_stieltjesMeasureOfMono (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc))
  simp only [controlNormSq_def] at h
  rw [← lintegral_tsum h_meas] at h
  filter_upwards [ae_lt_top' (AEMeasurable.tsum h_meas) h] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

/-- The control measure of a measurable set is `E[A_{τ-} dA({s ∈ (⊥, τ) | (s, ω) ∈ C})]`. -/
theorem controlMeasure_apply {C : Set (ι × Ω)} (hC : MeasurableSet C) :
    P.controlMeasure A τ C
      = ∫⁻ ω, leftValue A τ ω * stieltjesMeasureOfMono (A · ω)
          {s | (s, ω) ∈ C ∧ ⊥ < s ∧ (s : WithTop ι) < τ ω} ∂P := by
  rw [← lintegral_indicator_one hC, lintegral_controlMeasure hA hA_mono hA_rc hτ
    (measurable_one.indicator hC).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have hCω : MeasurableSet {s | (s, ω) ∈ C} := measurable_prodMk_right hC
  have h_ind : (fun s ↦ C.indicator (1 : ι × Ω → ℝ≥0∞) (s, ω)) = {s | (s, ω) ∈ C}.indicator 1 := by
    ext s
    by_cases h : (s, ω) ∈ C <;> simp [h]
  rw [h_ind, lintegral_indicator_one hCω, restrict_apply hCω]
  simp only [inter_def, mem_ofPred_eq]

/-! ### Finiteness -/

/-- The total mass of the control measure is at most `E[A_{τ-}²]`, if `A` is nonnegative at the
initial time. -/
theorem controlMeasure_univ_le (hA_nonneg : ∀ᵐ ω ∂P, 0 ≤ A ⊥ ω) :
    P.controlMeasure A τ univ ≤ ∫⁻ ω, leftValue A τ ω ^ 2 ∂P := by
  rw [controlMeasure_apply hA hA_mono hA_rc hτ .univ]
  refine lintegral_mono_ae ?_
  filter_upwards [hA_nonneg] with ω hω
  rw [sq]
  gcongr
  simpa using stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le_leftValue hω τ

/-- If `A` is nonnegative at the initial time and `A_{τ-} ≤ c`, the total mass of the control
measure is at most `c² P(Ω)`. The value of `A` at `τ` itself plays no role. -/
theorem controlMeasure_univ_le_of_leftValue_le (hA_nonneg : ∀ᵐ ω ∂P, 0 ≤ A ⊥ ω) {c : ℝ≥0∞}
    (hc : ∀ᵐ ω ∂P, leftValue A τ ω ≤ c) :
    P.controlMeasure A τ univ ≤ c ^ 2 * P univ := by
  rw [← lintegral_const]
  refine (controlMeasure_univ_le hA hA_mono hA_rc hτ hA_nonneg).trans (lintegral_mono_ae ?_)
  filter_upwards [hc] with ω hω
  gcongr

/-- If `A` is nonnegative at the initial time and `A_{τ-}` is in `L²(P)`, the control measure is
finite. -/
theorem isFiniteMeasure_controlMeasure (hA_nonneg : ∀ᵐ ω ∂P, 0 ≤ A ⊥ ω)
    (h : ∫⁻ ω, leftValue A τ ω ^ 2 ∂P ≠ ∞) : IsFiniteMeasure (P.controlMeasure A τ) :=
  ⟨(controlMeasure_univ_le hA hA_mono hA_rc hτ hA_nonneg).trans_lt h.lt_top⟩

end Integral

end Measure

end MeasureTheory

namespace TauCeti.SimpleProcess

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}
  {P : Measure Ω} [SFinite P] {A : ι → Ω → ℝ} {τ : Ω → WithTop ι} {V : ι → Ω → E}

/-- **Density of simple processes for a control**: if the control measure of `A` at `τ` is finite, a
predictable process `V` with finite squared control seminorm at `τ` is approximated by simple
processes `W`, with `P.controlNormSq A τ (W - V)` as small as wanted. -/
theorem exists_controlNormSq_sub_lt (hA : ∀ t, Measurable (A t))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hτ : Measurable τ) [IsFiniteMeasure (P.controlMeasure A τ)] (hV : IsStronglyPredictable 𝓕 V)
    (hV_lt : P.controlNormSq A τ V < ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ W : SimpleProcess E 𝓕, P.controlNormSq A τ (⇑W - V) < ε := by
  have h_eq {U : ι → Ω → E} (hU : IsStronglyPredictable 𝓕 U) :
      ∫⁻ p, ‖U p.1 p.2‖ₑ ^ 2 ∂P.controlMeasure A τ = P.controlNormSq A τ U :=
    Measure.lintegral_controlMeasure_eq_controlNormSq hA hA_mono hA_rc hτ
      (hU.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable.eNorm
  obtain ⟨W, hW⟩ := exists_lintegral_sub_lt hV ((h_eq hV).trans_lt hV_lt) hε
  exact ⟨W, (h_eq (W.isStronglyPredictable.sub hV)).symm.trans_lt hW⟩

end TauCeti.SimpleProcess
