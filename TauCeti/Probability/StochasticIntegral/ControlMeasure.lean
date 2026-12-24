/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.LeftValue
public import TauCeti.Probability.Process.SimpleProcess.Basic
public import TauCeti.Probability.Process.Stieltjes.Doleans
public import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.SimpleProcess.Density

/-!
# The control measure of an increasing process strictly before a random time

Let `A : ι → Ω → ℝ` be a process with nondecreasing right-continuous paths, `P` a measure on `Ω`
and `τ` a random time. The *control measure* of `A` at `τ` is the measure

`ν_τ(C) = E[A_{τ-} ∫_{(⊥, τ)} 1_C(s, ω) dA_s(ω)]`

on `ι × Ω`, where `A_{τ-}` is the left value `TauCeti.leftValue A τ` and `dA` is the Stieltjes
measure of the path of `A`.

In Métivier's construction of the stochastic integral, a process `A` controls an integrator `X` if,
for every simple process `V` and every stopping time `τ`, the expectation of the supremum over
`t < τ` of the squared norm of the elementary integral of `V` against `X` is at most
`E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`. This bound is the squared norm of `V` in `L²(ν_τ)`. If `ν_τ` is
finite, every predictable process in `L²(ν_τ)` is approximated by simple processes, and the
elementary integrals of these approximations converge strictly before `τ`.

The measure only sees times strictly before `τ`, through the open interval `(⊥, τ)` and through the
left value. So a bound `A_{τ-} ≤ c` makes `ν_τ` finite for a finite measure `P`, even if `A` has a
large jump at `τ`. The first time at which `A` reaches the level `c` has this property
(`TauCeti.leftValue_hittingAfter_Ici_le`).

## Main definitions

* `MeasureTheory.Measure.controlMeasure P A τ`: the control measure `ν_τ`. It is the Doléans measure
  of `A` for the measure `A_{τ-} P`, restricted to the stochastic interval `]]⊥, τ[[`.

## Main statements

Here `P` is s-finite, `A` has measurable values and nondecreasing right-continuous paths, `τ` is
measurable, for instance a stopping time (`MeasureTheory.IsStoppingTime.measurable'`), and the
closed intervals of `ι` are compact.

* `MeasureTheory.Measure.lintegral_controlMeasure`: `∫ f dν_τ = E[A_{τ-} ∫_{(⊥, τ)} f dA]`.
* `MeasureTheory.Measure.controlMeasure_mono`: `ν_τ` increases with `τ`, and with `A` when `dA`
  increases as well.
* `MeasureTheory.Measure.controlMeasure_const_mul`: the control measure of `c A` is `c² ν_τ`.
* `MeasureTheory.Measure.controlMeasure_univ_le`: the mass of `ν_τ` is at most `E[A_{τ-}²]`.
* `TauCeti.SimpleProcess.exists_lintegral_leftValue_mul_sub_lt`: if `ν_τ` is finite, every
  predictable process `V` with `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA] < ∞` is approximated by simple
  processes `W`, in the sense that `E[A_{τ-} ∫_{(⊥, τ)} ‖W - V‖² dA]` is as small as wanted.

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

open Filter Function ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {P : Measure Ω} {A A' : ι → Ω → ℝ} {τ σ : Ω → WithTop ι}

namespace Measure

/-- The **control measure** `ν_τ(C) = E[A_{τ-} ∫_{(⊥, τ)} 1_C(s, ω) dA_s(ω)]` on `ι × Ω` of a
process `A` at a random time `τ`: the Doléans measure of `A` for the measure on `Ω` with density
`A_{τ-}` with respect to `P`, restricted to the stochastic interval `]]⊥, τ[[`. The formula holds if
`P` is s-finite, `A` has measurable values and nondecreasing right-continuous paths and `τ` is
measurable (`controlMeasure_apply`, `lintegral_controlMeasure`). -/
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
  refine lintegral_congr fun ω ↦ ?_
  have h_slice (s : ι) : (s, ω) ∈ stochIoo (fun _ ↦ ⊥) τ ↔ ⊥ < s ∧ (s : WithTop ι) < τ ω := by
    rw [mem_stochIoo, ← WithTop.coe_bot, WithTop.coe_lt_coe]
  have hJω : MeasurableSet {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω} := by
    have h_eq : {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω}
        = (fun s ↦ (s, ω)) ⁻¹' stochIoo (fun _ ↦ ⊥) τ := Set.ext fun s ↦ (h_slice s).symm
    rw [h_eq]
    exact measurable_prodMk_right hJ
  rw [Pi.mul_apply, ← lintegral_indicator hJω]
  simp only [indicator, h_slice, mem_ofPred_eq]

/-- The control measure of a measurable set is `E[A_{τ-} dA({s ∈ (⊥, τ) | (s, ω) ∈ C})]`. -/
theorem controlMeasure_apply {C : Set (ι × Ω)} (hC : MeasurableSet C) :
    P.controlMeasure A τ C
      = ∫⁻ ω, leftValue A τ ω * stieltjesMeasureOfMono (A · ω)
          {s | (s, ω) ∈ C ∧ ⊥ < s ∧ (s : WithTop ι) < τ ω} ∂P := by
  rw [← lintegral_indicator_one hC, lintegral_controlMeasure hA hA_mono hA_rc hτ
    (measurable_one.indicator hC).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have hCω : MeasurableSet {s | (s, ω) ∈ C} := measurable_prodMk_right hC
  rw [show (fun s ↦ C.indicator 1 (s, ω)) = {s | (s, ω) ∈ C}.indicator (1 : ι → ℝ≥0∞) from rfl,
    lintegral_indicator_one hCω, restrict_apply hCω]
  rfl

/-- The control measure increases with the random time `τ`, and with the process `A` when both the
values and the Stieltjes measures of the paths increase. -/
theorem controlMeasure_mono (hA' : ∀ t, Measurable (A' t)) (hA'_mono : ∀ ω, Monotone (A' · ω))
    (hA'_rc : ∀ ω, IsRightContinuous (A' · ω)) (hσ : Measurable σ)
    (h_le : ∀ᵐ ω ∂P, ∀ t, A t ω ≤ A' t ω)
    (h_dA : ∀ᵐ ω ∂P, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω))
    (hτσ : τ ≤ᵐ[P] σ) :
    P.controlMeasure A τ ≤ P.controlMeasure A' σ := by
  refine Measure.le_iff.2 fun C hC ↦ ?_
  rw [controlMeasure_apply hA hA_mono hA_rc hτ hC,
    controlMeasure_apply hA' hA'_mono hA'_rc hσ hC]
  refine lintegral_mono_ae ?_
  filter_upwards [h_le, h_dA, hτσ] with ω h_le h_dA hτσ
  exact mul_le_mul' ((leftValue_mono fun t _ ↦ h_le t).trans (leftValue_mono_right hτσ))
    ((h_dA _).trans (measure_mono fun s hs ↦ ⟨hs.1, hs.2.1, hs.2.2.trans_le hτσ⟩))

/-- The control measure increases with the random time. -/
theorem controlMeasure_mono_right (hσ : Measurable σ) (hτσ : τ ≤ᵐ[P] σ) :
    P.controlMeasure A τ ≤ P.controlMeasure A σ :=
  controlMeasure_mono hA hA_mono hA_rc hτ hA hA_mono hA_rc hσ (ae_of_all _ fun _ _ ↦ le_rfl)
    (ae_of_all _ fun _ ↦ le_rfl) hτσ

/-- The control measure is homogeneous of degree `2` in the process: that of `c A` is `c²` times
that of `A`, for `c ≥ 0`. -/
theorem controlMeasure_const_mul {c : ℝ} (hc : 0 ≤ c) :
    P.controlMeasure (fun t ω ↦ c * A t ω) τ = ENNReal.ofReal c ^ 2 • P.controlMeasure A τ := by
  ext C hC
  rw [controlMeasure_apply (fun t ↦ (hA t).const_mul c)
      (fun ω ↦ (hA_mono ω).const_mul hc) (fun ω ↦ IsRightContinuous.const.mul (hA_rc ω)) hτ hC,
    smul_apply, controlMeasure_apply hA hA_mono hA_rc hτ hC, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun ω ↦ ?_
  rw [leftValue_const_mul hc, stieltjesMeasureOfMono_const_mul hc, smul_apply, smul_eq_mul]
  ring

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
  -- `(⊥, τ)` is a countable increasing union of intervals `(⊥, u n]` with `u n < τ`
  rcases isEmpty_or_nonempty {s : ι | (s : WithTop ι) < τ ω} with h | h
  · simp [show ∀ s : ι, ¬ (s : WithTop ι) < τ ω from fun s hs ↦ h.false ⟨s, hs⟩]
  have : OrdConnected {s : ι | (s : WithTop ι) < τ ω} :=
    IsLowerSet.ordConnected fun _ _ hba ha ↦ (WithTop.coe_le_coe.2 hba).trans_lt ha
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop {s : ι | (s : WithTop ι) < τ ω}
  have h_union : {s : ι | (s, ω) ∈ univ ∧ ⊥ < s ∧ (s : WithTop ι) < τ ω}
      = ⋃ n, Ioc ⊥ (u n : ι) := by
    ext s
    simp only [mem_univ, true_and, mem_iUnion, mem_Ioc, exists_and_left, mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun hs ↦ (hu.eventually_ge_atTop ⟨s, hs⟩).exists, ?_⟩
    rintro ⟨n, hn⟩
    exact (WithTop.coe_le_coe.2 hn).trans_lt (u n).property
  have h_mono : Monotone fun n ↦ Ioc ⊥ (u n : ι) :=
    fun m n hmn ↦ Ioc_subset_Ioc_right (hu_mono hmn)
  rw [h_union, h_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  rw [(hA_mono ω).stieltjesMeasureOfMono_Ioc (hA_rc ω)]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ hω)).trans (le_leftValue (u n).property)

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

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}
  {P : Measure Ω} [SFinite P] {A : ι → Ω → ℝ} {τ : Ω → WithTop ι} {V : ι → Ω → E}

/-- **Density of simple processes for a control**: if the control measure of `A` at `τ` is finite, a
predictable process `V` with `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA] < ∞` is approximated by simple processes
`W`, with `E[A_{τ-} ∫_{(⊥, τ)} ‖W - V‖² dA]` as small as wanted. -/
theorem exists_lintegral_leftValue_mul_sub_lt (hA : ∀ t, Measurable (A t))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hτ : Measurable τ) [IsFiniteMeasure (P.controlMeasure A τ)] (hV : IsStronglyPredictable 𝓕 V)
    (hV_lt : ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
      ∂stieltjesMeasureOfMono (A · ω) ∂P < ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ W : SimpleProcess E 𝓕,
      ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖W s ω - V s ω‖ₑ ^ 2
        ∂stieltjesMeasureOfMono (A · ω) ∂P < ε := by
  have h_eq {U : ι → Ω → E} (hU : IsStronglyPredictable 𝓕 U) :
      ∫⁻ p, ‖U p.1 p.2‖ₑ ^ 2 ∂P.controlMeasure A τ = _ :=
    Measure.lintegral_controlMeasure hA hA_mono hA_rc hτ ((hU.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).aestronglyMeasurable.eNorm.pow_const 2)
  obtain ⟨W, hW⟩ := exists_lintegral_sub_lt hV ((h_eq hV).trans_lt hV_lt) hε
  exact ⟨W, (h_eq (W.isStronglyPredictable.sub hV)).symm.trans_lt hW⟩

end TauCeti.SimpleProcess
