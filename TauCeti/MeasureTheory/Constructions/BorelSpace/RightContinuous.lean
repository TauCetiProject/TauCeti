/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Topology.Order.LeftRight
import Mathlib.Topology.Order.WithTop

/-!
# Measurability of the running maximum of a right-continuous process

The event `{∃ t ≤ T, a < X_t}` and the running maximum `sup_{t ≤ T} X_t` of a process `X` involve
uncountably many times, so they need not be measurable even when every `X_t` is. If the paths of
`X` are almost surely right-continuous before `T` and the time set is second countable (for
instance `ℝ≥0` or `ℕ`), the running maximum agrees almost everywhere with a supremum over countably
many times, hence is almost everywhere measurable whenever every `X_t` is. The same holds for the
supremum of `X` strictly before a random time `τ` for which the events `{t < τ}` are measurable, for
instance a stopping time; this supremum is measurable if every `X_t` is and every path is
right-continuous before `τ`.

## Main declarations

* `MeasureTheory.exists_countable_subset_Iic_iSup_ae_eq`: the running supremum of an `ℝ≥0∞`-valued
  process with right-continuous paths before `T` agrees almost everywhere with the supremum over a
  countable set of times `≤ T`.
* `MeasureTheory.exists_countable_subset_Iic_iSup_ofReal_ae_eq` and
  `MeasureTheory.exists_countable_subset_Iic_iSup_eNorm_ae_eq`: specializations to `ENNReal.ofReal`
  of a real-valued process and `‖·‖ₑ` of a `ContinuousENorm`-valued process.
* `MeasureTheory.aemeasurable_iSup_le`, `MeasureTheory.aemeasurable_iSup_le_ofReal`, and
  `MeasureTheory.aemeasurable_iSup_le_eNorm`: almost everywhere measurability of the running
  maximum for `ℝ≥0∞`-, `ℝ`-, and `ContinuousENorm`-valued right-continuous processes.
* `MeasureTheory.exists_countable_iSup_lt_eq_biSup_indicator`: the supremum of a right-continuous
  `ℝ≥0∞`-valued path strictly before a random time is a supremum over a fixed countable set of
  times.
* `MeasureTheory.measurable_iSup_lt` and `MeasureTheory.aemeasurable_iSup_lt`: measurability and
  almost everywhere measurability of the supremum of an `ℝ≥0∞`-valued right-continuous process
  strictly before a random time.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- The running supremum `⨆ t ≤ T, Y t ω` of an `ℝ≥0∞`-valued process whose paths are almost
surely right-continuous before `T` agrees almost everywhere with the supremum over a single
countable set of times `≤ T`. -/
theorem exists_countable_subset_Iic_iSup_ae_eq {Y : ι → Ω → ℝ≥0∞} {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ Y u ω) (Ioi t) t) :
    ∃ S : Set ι, S.Countable ∧ S ⊆ Iic T ∧
      (fun ω ↦ ⨆ t ≤ T, Y t ω) =ᵐ[μ] fun ω ↦ ⨆ t ∈ S, Y t ω := by
  obtain ⟨S, hSc, hST, hS⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := ℝ≥0∞) T
  exact ⟨S, hSc, hST, hcont.mono fun _ hω ↦ (hS hω).symm⟩

/-- The running supremum `⨆ t ≤ T, Y t ω` of an `ℝ≥0∞`-valued process with almost everywhere
measurable values on `(-∞, T]` and almost surely right-continuous paths before `T` is almost
everywhere measurable. -/
theorem aemeasurable_iSup_le {Y : ι → Ω → ℝ≥0∞} {T : ι}
    (hY : ∀ t ≤ T, AEMeasurable (Y t) μ)
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ Y u ω) (Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t ≤ T, Y t ω) μ := by
  obtain ⟨S, hSc, hST, hae⟩ := exists_countable_subset_Iic_iSup_ae_eq hcont
  have := hSc.to_subtype
  refine (AEMeasurable.iSup fun s : S ↦ hY s (hST s.property)).congr ?_
  filter_upwards [hae] with ω hω
  rw [hω, iSup_subtype']

/-- There is a countable set `S` of times such that, for every random time `τ` and every
`ℝ≥0∞`-valued process `Y`, the supremum `⨆ t < τ ω, Y t ω` along a path which is right-continuous
before `τ ω` is the supremum over `t ∈ S` of the values `Y t ω` cut off to `0` from `τ ω` on. -/
theorem exists_countable_iSup_lt_eq_biSup_indicator :
    ∃ S : Set ι, S.Countable ∧ ∀ (Y : ι → Ω → ℝ≥0∞) (τ : Ω → WithTop ι) (ω : Ω),
      (∀ t : ι, (t : WithTop ι) < τ ω → ContinuousWithinAt (fun u ↦ Y u ω) (Ioi t) t) →
        ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), Y t ω =
          ⨆ t ∈ S, {ω | (t : WithTop ι) < τ ω}.indicator (Y t) ω := by
  obtain ⟨S, hSc, hS⟩ :=
    TopologicalSpace.exists_countable_forall_isOpen_biSup_inter_eq (ι := ι) (α := ℝ≥0∞)
  refine ⟨S, hSc, fun Y τ ω hω ↦ ?_⟩
  refine (hS (isOpen_Iio.preimage WithTop.continuous_coe) hω).symm.trans (iSup_congr fun t ↦ ?_)
  by_cases ht : (t : WithTop ι) < τ ω <;> simp [ht]

/-- Let `τ` be a random time such that every event `{t < τ}` is measurable, for instance a
stopping time. The supremum `⨆ t < τ ω, Y t ω` of an `ℝ≥0∞`-valued process with measurable values
and right-continuous paths before `τ` is measurable. -/
theorem measurable_iSup_lt {Y : ι → Ω → ℝ≥0∞} {τ : Ω → WithTop ι} (hY : ∀ t, Measurable (Y t))
    (hcont : ∀ ω, ∀ t : ι, (t : WithTop ι) < τ ω →
      ContinuousWithinAt (fun u ↦ Y u ω) (Ioi t) t)
    (hτ : ∀ t : ι, MeasurableSet {ω | (t : WithTop ι) < τ ω}) :
    Measurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), Y t ω) := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_iSup_lt_eq_biSup_indicator (ι := ι) (Ω := Ω)
  simp_rw [fun ω ↦ hS Y τ ω (hcont ω)]
  exact .biSup S hSc fun t _ ↦ (hY t).indicator (hτ t)

/-- Let `τ` be a random time such that every event `{t < τ}` is null-measurable, for instance a
stopping time. The supremum `⨆ t < τ ω, Y t ω` of an `ℝ≥0∞`-valued process with almost everywhere
measurable values and almost surely right-continuous paths before `τ` is almost everywhere
measurable. -/
theorem aemeasurable_iSup_lt {Y : ι → Ω → ℝ≥0∞} {τ : Ω → WithTop ι}
    (hY : ∀ t, AEMeasurable (Y t) μ)
    (hcont : ∀ᵐ ω ∂μ, ∀ t : ι, (t : WithTop ι) < τ ω →
      ContinuousWithinAt (fun u ↦ Y u ω) (Ioi t) t)
    (hτ : ∀ t : ι, NullMeasurableSet {ω | (t : WithTop ι) < τ ω} μ) :
    AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), Y t ω) μ := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_iSup_lt_eq_biSup_indicator (ι := ι) (Ω := Ω)
  exact (AEMeasurable.biSup S hSc fun t _ ↦ (hY t).indicator₀ (hτ t)).congr
    (hcont.mono fun ω hω ↦ (hS Y τ ω hω).symm)

/-- For a real-valued process whose paths are almost surely right-continuous before `T`, the
running supremum `⨆ t ≤ T, ENNReal.ofReal (X t ω)` agrees almost everywhere with the supremum over
a countable set of times `≤ T`. -/
theorem exists_countable_subset_Iic_iSup_ofReal_ae_eq {X : ι → Ω → ℝ} {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Ioi t) t) :
    ∃ S : Set ι, S.Countable ∧ S ⊆ Iic T ∧
      (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (X t ω)) =ᵐ[μ] fun ω ↦ ⨆ t ∈ S, ENNReal.ofReal (X t ω) :=
  exists_countable_subset_Iic_iSup_ae_eq <| hcont.mono fun _ hω t ht ↦
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt (hω t ht)

/-- The running maximum `sup_{t ≤ T} X_t` of a process whose values `X_t` are almost everywhere
measurable and whose paths are almost surely right-continuous before `T` is almost everywhere
measurable: it agrees almost everywhere with the supremum over a countable set of times. -/
theorem aemeasurable_iSup_le_ofReal {X : ι → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (X t ω)) μ :=
  aemeasurable_iSup_le (fun t _ ↦ (hX t).ennreal_ofReal) <| hcont.mono fun _ hω t ht ↦
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt (hω t ht)

/-- For a process valued in a `ContinuousENorm` space whose paths are almost surely
right-continuous before `T`, the running extended norm supremum `⨆ t ≤ T, ‖X t ω‖ₑ` agrees almost
everywhere with the supremum over a countable set of times `≤ T`. -/
theorem exists_countable_subset_Iic_iSup_eNorm_ae_eq {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {X : ι → Ω → E} {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Ioi t) t) :
    ∃ S : Set ι, S.Countable ∧ S ⊆ Iic T ∧
      (fun ω ↦ ⨆ t ≤ T, ‖X t ω‖ₑ) =ᵐ[μ] fun ω ↦ ⨆ t ∈ S, ‖X t ω‖ₑ :=
  exists_countable_subset_Iic_iSup_ae_eq <| hcont.mono fun _ hω t ht ↦
    ContinuousENorm.continuous_eNorm.continuousAt.comp_continuousWithinAt (hω t ht)

/-- The running extended norm supremum `⨆ t ≤ T, ‖X t ω‖ₑ` of a `ContinuousENorm`-valued process
with almost everywhere measurable extended norms on `(-∞, T]` and almost surely right-continuous
paths before `T` is almost everywhere measurable. -/
theorem aemeasurable_iSup_le_eNorm {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {X : ι → Ω → E} {T : ι} (hX : ∀ t ≤ T, AEMeasurable (fun ω ↦ ‖X t ω‖ₑ) μ)
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t ≤ T, ‖X t ω‖ₑ) μ :=
  aemeasurable_iSup_le hX <| hcont.mono fun _ hω t ht ↦
    ContinuousENorm.continuous_eNorm.continuousAt.comp_continuousWithinAt (hω t ht)

end MeasureTheory
