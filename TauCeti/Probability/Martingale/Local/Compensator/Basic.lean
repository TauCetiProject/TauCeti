/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Process.IntegrableVariation
import TauCeti.Probability.Martingale.DoobMeyer.Discrete
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.IntegrableSup.Variation

/-!
# Compensators

A *compensator*, or *dual predictable projection*, of a process `A` with values in a normed space is
a predictable process `C` of finite variation and locally integrable variation, vanishing at the
initial time `⊥`, such that `A - C` is a local martingale. This file defines the predicate
`ProbabilityTheory.IsPredictableCompensator A C 𝓕 P` and a chosen compensator
`ProbabilityTheory.compensator A 𝓕 P`, which is `0` if `A` has none. It gives their basic properties
and the behaviour of compensators under linear operations. Uniqueness up to indistinguishability is
in `TauCeti/Probability/Martingale/Local/Compensator/Uniqueness.lean`.

Locally integrable variation (`TauCeti.HasLocallyIntegrableVariation`) means that, along some
localizing sequence `τ`, the stopped process `1_{τ n > ⊥} C^{τ n}` has finite variation, and the
total variation of its paths has finite expectation.

The time index is a linear order with a least element and the order topology, so that `ℕ`, `ℝ≥0` and
compact intervals are treated together.

## Main definitions

* `ProbabilityTheory.IsPredictableCompensator A C 𝓕 P`: `C` is a compensator of `A`.
* `ProbabilityTheory.compensator A 𝓕 P`: a compensator of `A`, if there is one, and `0` otherwise.

## Main statements

* `ProbabilityTheory.IsPredictableCompensator.isPredictableCompensator_compensator`: if `A` has a
  compensator, then `compensator A 𝓕 P` is one.
* `ProbabilityTheory.IsPredictableCompensator.hasLocallyIntegrableSup`: a compensator has locally
  integrable supremum.
* `ProbabilityTheory.IsPredictableCompensator.continuousLinearMap_comp`,
  `ProbabilityTheory.IsPredictableCompensator.add`,
  `ProbabilityTheory.IsPredictableCompensator.sub`: compensators of images by continuous linear
  maps, of sums and of differences. For sums and differences, the filtration is σ-finite and the
  order topology of the time index is second-countable.
* `ProbabilityTheory.IsLocalMartingale.isPredictableCompensator_zero`: a local martingale has the
  compensator `0`.
* `MeasureTheory.IsStronglyPredictable.isPredictableCompensator_sub_bot`: for a σ-finite filtration,
  a predictable process `A` with values in a Banach space, of finite variation and locally
  integrable variation, has the compensator `A - A ⊥`.
* `LocallyBoundedVariationOn.isPredictableCompensator_deterministic`: the case of deterministic
  processes with values in a Banach space, for a σ-finite filtration and a time index whose order
  topology is second-countable.
* `MeasureTheory.StronglyAdapted.isPredictableCompensator_predictablePart`: in discrete time and for
  a σ-finite filtration, the predictable part of Doob's decomposition of an adapted process with
  values in a Banach space and integrable increments is a compensator.

## Implementation notes

The convention `C ⊥ = 0` is consistent with integrals over `(⊥, t]` and with Doléans measures, which
do not charge `{⊥} × Ω`. The initial value `A ⊥` is then part of the local martingale `A - C`. For a
σ-finite filtration and values in a Banach space, a process constant in time with a strongly
`𝓕 ⊥`-measurable value is a local martingale, even if that value is not integrable, and `0` is a
compensator of it. He, Wang and Yan use the convention `C_0 = A_0` instead.

The paths of `compensator A 𝓕 P` are not controlled beyond the defining properties. In particular
they need not be nondecreasing for every `ω` when the paths of `A` are, so results which need this
are stated for an arbitrary compensator with nondecreasing paths.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Basic.lean` by Rémy Degenne, the definitions `IsCompensator` (here
`IsPredictableCompensator`) and `compensator`, and the statements of
`IsLocalMartingale.isCompensator_zero`, `isCompensator_compensator_of_exists`,
`IsCompensator.isCompensator_compensator`, `isStronglyPredictable_compensator`,
`stronglyAdapted_compensator`, `hasFiniteVariation_compensator`,
`hasLocallyIntegrableVariation_compensator`, `compensator_bot` and `isCadlag_compensator`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §14 and §15.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter V, §2.
* J. Jacod, A. N. Shiryaev, *Limit theorems for stochastic processes*, second edition, Springer,
  2003, Chapter I, §3b.
-/

public section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A B C D M : ι → Ω → E}

/-! ### Definitions -/

/-- The process `C` is a **compensator**, or dual predictable projection, of the process `A`: it is
predictable, it has finite variation and locally integrable variation, it vanishes at `⊥`, and
`A - C` is a local martingale. -/
structure IsPredictableCompensator (A C : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- A compensator is predictable. -/
  isStronglyPredictable : IsStronglyPredictable 𝓕 C
  /-- A compensator has finite variation. -/
  hasFiniteVariation : HasFiniteVariation C
  /-- A compensator has locally integrable variation. -/
  hasLocallyIntegrableVariation : HasLocallyIntegrableVariation C 𝓕 P
  /-- A compensator vanishes at the initial time, for every `ω`. -/
  bot_eq_zero : C ⊥ = 0
  /-- The difference between a process and its compensator is a local martingale. -/
  isLocalMartingale_sub : IsLocalMartingale (A - C) 𝓕 P

open Classical in
/-- The **compensator**, or dual predictable projection, of the process `A`: a process `C` with
`IsPredictableCompensator A C 𝓕 P`, chosen if there is one, and `0` otherwise. -/
noncomputable def compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : ι → Ω → E :=
  if h : ∃ C, IsPredictableCompensator A C 𝓕 P then h.choose else 0

/-! ### Properties of compensators -/

namespace IsPredictableCompensator

/-- A compensator is adapted. -/
theorem stronglyAdapted (hC : IsPredictableCompensator A C 𝓕 P) : StronglyAdapted 𝓕 C :=
  hC.isStronglyPredictable.stronglyMeasurable_apply

/-- The paths of a compensator with values in a Banach space are càdlàg. -/
theorem isCadlag [CompleteSpace E] (hC : IsPredictableCompensator A C 𝓕 P) (ω : Ω) :
    IsCadlag (C · ω) :=
  hC.hasFiniteVariation.isCadlag ω

/-- A compensator is locally integrable at every time. -/
theorem locally_integrable (hC : IsPredictableCompensator A C 𝓕 P) :
    Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 C P :=
  hC.hasLocallyIntegrableVariation.locally_integrable_of_isStronglyPredictable
    hC.isStronglyPredictable (by simp [hC.bot_eq_zero])

/-- A compensator has locally integrable supremum. No condition on the measure or the filtration
is needed, since a compensator vanishes at `⊥`. -/
theorem hasLocallyIntegrableSup [SecondCountableTopology ι] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (hC : IsPredictableCompensator A C 𝓕 P) :
    HasLocallyIntegrableSup C 𝓕 P :=
  hC.stronglyAdapted.hasLocallyIntegrableSup_of_locally_lintegral_eVariationOn_lt_top
    hC.hasFiniteVariation.isRightContinuous
    ((hasLocallyIntegrableVariation_def.1 hC.hasLocallyIntegrableVariation).mono
      fun _ h ↦ h.lintegral_eVariationOn_lt_top)
    (by rw [hC.bot_eq_zero]; exact (integrable_zero _ _ _).sigmaIntegrable)

end IsPredictableCompensator

/-- The process `0` is a compensator of every local martingale. -/
theorem IsLocalMartingale.isPredictableCompensator_zero (hM : IsLocalMartingale M 𝓕 P) :
    IsPredictableCompensator M 0 𝓕 P where
  isStronglyPredictable := isStronglyPredictable_const 𝓕 0
  hasFiniteVariation := hasFiniteVariation_zero
  hasLocallyIntegrableVariation := hasLocallyIntegrableVariation_zero
  bot_eq_zero := rfl
  isLocalMartingale_sub := by simpa only [sub_zero] using hM

/-! ### The chosen compensator -/

section Compensator

/-- If `A` has a compensator, then `compensator A 𝓕 P` is one. -/
theorem isPredictableCompensator_compensator_of_exists
    (h : ∃ C, IsPredictableCompensator A C 𝓕 P) :
    IsPredictableCompensator A (compensator A 𝓕 P) 𝓕 P := by
  rw [compensator, dite_eq_left h]
  exact h.choose_spec

/-- If `A` has a compensator, then `compensator A 𝓕 P` is one. -/
theorem IsPredictableCompensator.isPredictableCompensator_compensator
    (hC : IsPredictableCompensator A C 𝓕 P) :
    IsPredictableCompensator A (compensator A 𝓕 P) 𝓕 P :=
  isPredictableCompensator_compensator_of_exists ⟨C, hC⟩

/-- The process `compensator A 𝓕 P` is `0` if `A` has no compensator. -/
theorem compensator_of_not_exists (h : ¬ ∃ C, IsPredictableCompensator A C 𝓕 P) :
    compensator A 𝓕 P = 0 :=
  dite_eq_right h

/-- Whether or not `A` has a compensator, `compensator A 𝓕 P` is a compensator of some process. -/
private theorem exists_isPredictableCompensator_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : ∃ B, IsPredictableCompensator B (compensator A 𝓕 P) 𝓕 P := by
  by_cases h : ∃ C, IsPredictableCompensator A C 𝓕 P
  · exact ⟨A, isPredictableCompensator_compensator_of_exists h⟩
  · rw [compensator_of_not_exists h]
    exact ⟨0, ((martingale_zero E 𝓕 P).isLocalMartingale
      fun _ ↦ IsCadlag.const).isPredictableCompensator_zero⟩

/-- The compensator is predictable. -/
theorem isStronglyPredictable_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    IsStronglyPredictable 𝓕 (compensator A 𝓕 P) :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.isStronglyPredictable

/-- The compensator is adapted. -/
theorem stronglyAdapted_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    StronglyAdapted 𝓕 (compensator A 𝓕 P) :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.stronglyAdapted

/-- The compensator has finite variation. -/
theorem hasFiniteVariation_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    HasFiniteVariation (compensator A 𝓕 P) :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.hasFiniteVariation

/-- The compensator has locally integrable variation. -/
theorem hasLocallyIntegrableVariation_compensator (A : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : HasLocallyIntegrableVariation (compensator A 𝓕 P) 𝓕 P :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.hasLocallyIntegrableVariation

/-- The compensator vanishes at the initial time. -/
@[simp]
theorem compensator_bot (A : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    compensator A 𝓕 P ⊥ = 0 :=
  (exists_isPredictableCompensator_compensator A 𝓕 P).choose_spec.bot_eq_zero

/-- The paths of the compensator of a process with values in a Banach space are càdlàg. -/
theorem isCadlag_compensator [CompleteSpace E] (A : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (ω : Ω) : IsCadlag (compensator A 𝓕 P · ω) :=
  (hasFiniteVariation_compensator A 𝓕 P).isCadlag ω

end Compensator

/-! ### Linear operations -/

namespace IsPredictableCompensator

variable [CompleteSpace E]

/-- If `C` is a compensator of `A` and `L` is a continuous linear map between Banach spaces, then
`L ∘ C` is a compensator of `L ∘ A`. -/
theorem continuousLinearMap_comp [CompleteSpace F] (hC : IsPredictableCompensator A C 𝓕 P)
    (L : E →L[ℝ] F) :
    IsPredictableCompensator (fun t ω ↦ L (A t ω)) (fun t ω ↦ L (C t ω)) 𝓕 P where
  isStronglyPredictable := hC.isStronglyPredictable.continuous_comp L.continuous
  hasFiniteVariation := hC.hasFiniteVariation.continuousLinearMap_comp L
  hasLocallyIntegrableVariation := hC.hasLocallyIntegrableVariation.continuousLinearMap_comp L
  bot_eq_zero := by
    ext ω
    simp [hC.bot_eq_zero]
  isLocalMartingale_sub := by
    convert hC.isLocalMartingale_sub.continuousLinearMap_comp L using 1
    ext t ω
    simp

/-- If `C` is a compensator of `A`, then `c • C` is a compensator of `c • A`. -/
protected theorem const_smul (hC : IsPredictableCompensator A C 𝓕 P) (c : ℝ) :
    IsPredictableCompensator (c • A) (c • C) 𝓕 P :=
  hC.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ E)

/-- If `C` is a compensator of `A`, then `-C` is a compensator of `-A`. -/
protected theorem neg (hC : IsPredictableCompensator A C 𝓕 P) :
    IsPredictableCompensator (-A) (-C) 𝓕 P := by
  simpa only [neg_smul, one_smul] using hC.const_smul (-1)

variable [SecondCountableTopology ι]

/-- The sum of a compensator of `A` and a compensator of `B` is a compensator of `A + B`. -/
protected theorem add [SigmaFiniteFiltration P 𝓕] (hC : IsPredictableCompensator A C 𝓕 P)
    (hD : IsPredictableCompensator B D 𝓕 P) : IsPredictableCompensator (A + B) (C + D) 𝓕 P where
  isStronglyPredictable := hC.isStronglyPredictable.add hD.isStronglyPredictable
  hasFiniteVariation := hC.hasFiniteVariation.add hD.hasFiniteVariation
  hasLocallyIntegrableVariation :=
    hC.hasLocallyIntegrableVariation.add hD.hasLocallyIntegrableVariation
      fun t ↦ ((hC.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
  bot_eq_zero := by
    rw [Pi.add_apply, hC.bot_eq_zero, hD.bot_eq_zero, add_zero]
  isLocalMartingale_sub := by
    rw [add_sub_add_comm]
    exact hC.isLocalMartingale_sub.add hD.isLocalMartingale_sub

/-- The difference of a compensator of `A` and a compensator of `B` is a compensator of `A - B`. -/
protected theorem sub [SigmaFiniteFiltration P 𝓕] (hC : IsPredictableCompensator A C 𝓕 P)
    (hD : IsPredictableCompensator B D 𝓕 P) : IsPredictableCompensator (A - B) (C - D) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hC.add hD.neg

/-- Adding a local martingale to a process does not change its compensators. -/
theorem add_isLocalMartingale [SigmaFiniteFiltration P 𝓕] (hC : IsPredictableCompensator A C 𝓕 P)
    (hM : IsLocalMartingale M 𝓕 P) : IsPredictableCompensator (A + M) C 𝓕 P := by
  simpa only [add_zero] using hC.add hM.isPredictableCompensator_zero

end IsPredictableCompensator

/-- For a σ-finite filtration, a predictable process `A` with values in a Banach space, with finite
variation and locally integrable variation, has the compensator `A - A ⊥`. The initial value `A ⊥`
need not be integrable. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.isPredictableCompensator_sub_bot
    [CompleteSpace E] [SigmaFiniteFiltration P 𝓕] (hA : IsStronglyPredictable 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hA_int : HasLocallyIntegrableVariation A 𝓕 P) :
    IsPredictableCompensator A (A - fun _ ↦ A ⊥) 𝓕 P where
  isStronglyPredictable :=
    hA.sub (isStronglyPredictable_const_bot (hA.stronglyMeasurable_apply ⊥))
  hasFiniteVariation := hA_fv.sub_const (A ⊥)
  hasLocallyIntegrableVariation := hA_int.sub_const (A ⊥)
  bot_eq_zero := sub_self _
  isLocalMartingale_sub := by
    rw [sub_sub_cancel]
    exact isLocalMartingale_const_of_stronglyMeasurable (hA.stronglyMeasurable_apply ⊥)

/-! ### Deterministic processes and discrete time -/

section Examples

/-- For a σ-finite filtration and a time index whose order topology is second-countable, a
deterministic process `(t, ω) ↦ a t`, where `a` is a right-continuous function with values in a
Banach space and with locally bounded variation, has the compensator `a - a ⊥`. In particular a
compensator may jump. -/
theorem _root_.LocallyBoundedVariationOn.isPredictableCompensator_deterministic
    [SecondCountableTopology ι] [CompleteSpace E] [SigmaFiniteFiltration P 𝓕] {a : ι → E}
    (ha : LocallyBoundedVariationOn a univ) (ha_rc : IsRightContinuous a) :
    IsPredictableCompensator (fun t _ ↦ a t) (fun t _ ↦ a t - a ⊥) 𝓕 P := by
  borelize ι
  have ha_meas : StronglyMeasurable a := ha_rc.stronglyMeasurable
  have h_fv : HasFiniteVariation fun t (_ : Ω) ↦ a t := ⟨fun _ ↦ ha_rc, fun _ ↦ ha⟩
  refine IsStronglyPredictable.isPredictableCompensator_sub_bot
    (A := fun t (_ : Ω) ↦ a t) (ha_meas.comp_measurable 𝓕.measurable_fst_predictable) h_fv
    (h_fv.hasLocallyIntegrableVariation_of_eVariationOn_Iic_le (r := fun t ↦ eVariationOn a (Iic t))
      (C := 0) (fun t ↦ ?_) (by simp) fun t ↦ by simp)
  rw [← Icc_bot, ← univ_inter (Icc ⊥ t)]
  exact ha ⊥ t (mem_univ _) (mem_univ _)

/-- **The compensator in discrete time.** For a σ-finite filtration, the predictable part
`n ↦ ∑ k ∈ range n, P[A (k + 1) - A k | 𝓕 k]` of Doob's decomposition of an adapted process `A`
with values in a Banach space and integrable increments is a compensator of `A`. The initial value
`A 0` need not be integrable. -/
theorem _root_.MeasureTheory.StronglyAdapted.isPredictableCompensator_predictablePart
    [CompleteSpace E] {𝓕 : Filtration ℕ mΩ} [SigmaFiniteFiltration P 𝓕] {A : ℕ → Ω → E}
    (hA : StronglyAdapted 𝓕 A) (hA_int : ∀ n, Integrable (A (n + 1) - A n) P) :
    IsPredictableCompensator A (predictablePart A 𝓕 P) 𝓕 P := by
  -- `A - A 0` is integrable and has the same predictable part as `A`.
  set B : ℕ → Ω → E := A - fun _ ↦ A 0 with hB_def
  have hB : StronglyAdapted 𝓕 B := fun n ↦ (hA n).sub ((hA 0).mono (𝓕.mono n.zero_le))
  have hB_int (n : ℕ) : Integrable (B n) P := by
    change Integrable (A n - A 0) P
    rw [← Finset.sum_range_sub A n]
    exact integrable_finsetSum' _ fun k _ ↦ hA_int k
  have hBA : predictablePart B 𝓕 P = predictablePart A 𝓕 P := by
    ext1 n
    simp only [hB_def, predictablePart, Pi.sub_apply, sub_sub_sub_cancel_right]
  exact
    { isStronglyPredictable := .of_measurable_add_one
        (by simpa only [predictablePart_zero] using stronglyMeasurable_zero)
        stronglyAdapted_predictablePart
      hasFiniteVariation := hasFiniteVariation_of_locallyFiniteOrder _
      hasLocallyIntegrableVariation := hBA ▸
        hasLocallyIntegrableVariation_of_integrable 𝓕 (integrable_predictablePart hB_int)
      bot_eq_zero := predictablePart_zero
      isLocalMartingale_sub := by
        -- `A - predictablePart A` is the martingale part of `A - A 0` plus the constant `A 0`.
        have h : A - predictablePart A 𝓕 P = martingalePart B 𝓕 P + fun _ ↦ A 0 := by
          rw [eq_sub_of_add_eq (martingalePart_add_predictablePart 𝓕 P B), hBA, hB_def,
            sub_right_comm, sub_add_cancel]
        rw [h]
        exact ((martingale_martingalePart hB hB_int).isLocalMartingale
          (hasFiniteVariation_of_locallyFiniteOrder _).isCadlag).add
          (isLocalMartingale_const_of_stronglyMeasurable (hA 0)) }

end Examples

end ProbabilityTheory
