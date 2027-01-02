/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.Predictable.StrictPast
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Version

/-!
# The jump of a process at a random time

For a process `X` and a random time `τ`, the random variable `MeasureTheory.jumpAt X τ` is the jump
`ΔX_τ 1_{τ < ∞}`: its value is `X t - X₋ t` where `τ = t < ∞`, and `0` where `τ = ∞`. The left value
`X₋` is given by `MeasureTheory.leftLimProcess`, so that it is the value at the predecessor when `t`
has one and the topological left limit of the path otherwise. In particular there is no jump at the
initial time, and on `ℕ` the jump at `n` is the increment `X n - X (n - 1)`.

This is the quantity through which martingales and compensators are studied at predictable times.

## Main definitions

* `MeasureTheory.jumpAt X τ`: the jump `ΔX_τ 1_{τ < ∞}` of `X` at the random time `τ`.

## Main statements

* `ProbabilityTheory.Indistinguishable.jumpAt_ae_eq`: indistinguishable processes have almost
  surely equal jumps.
* `MeasureTheory.jumpAt_stopIndicator`: the jump of `1_{σ > ⊥} X^σ` at `τ` is that of `X` on the
  event `{⊥ < σ, τ ≤ σ}`, and `0` elsewhere.
* `MeasureTheory.IsStronglyPredictable.stronglyMeasurable_jumpAt`: the jump of a predictable process
  at a random time `τ` is known strictly before `τ`.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_jumpAt`: the jump of an adapted càdlàg process
  at a stopping time `τ` is known at `τ`.
* `MeasureTheory.aestronglyMeasurable_jumpAt`: the jump at a stopping time of a process with almost
  everywhere strongly measurable values and almost surely càdlàg paths is almost everywhere strongly
  measurable.
* `MeasureTheory.eNorm_jumpAt_le_eVariationOn`: a jump is at most the total variation of the path.
* `TauCeti.HasLocallyIntegrableVariation.exists_integrable_indicator_jumpAt`: the jump of a process
  of locally integrable variation, with almost everywhere strongly measurable values in a complete
  space, at a stopping time `τ` is integrable on events of `𝓕_{τ−}` which exhaust `{τ < ∞}`. For
  incomplete values, see
  `TauCeti.HasLocallyIntegrableVariation.exists_integrable_indicator_jumpAt_of_ae_isCadlag`.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, Chapter IV.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter III.

## Provenance

The definition of `MeasureTheory.jumpAt` and several statements here follow
[brownian-motion](https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Copyright (c) 2026 Rémy Degenne, Apache 2.0:
`jumpAt`, `jumpAt_of_eq_top`, `jumpAt_of_eq_coe` and `StronglyAdapted.stronglyMeasurable_jumpAt`
from `BrownianMotion/MartingaleStructure/PredictableJump.lean`, and `jumpAt_stopIndicator`,
`eNorm_jump_le_eVariationOn`, `IsStronglyPredictable.stronglyMeasurable_jumpAt` and
`HasLocallyIntegrableVariation.exists_integrable_indicator_jumpAt` from
`BrownianMotion/MartingaleStructure/CompensatorJump.lean`. Here the left value is
`MeasureTheory.leftLimProcess`, and the proofs use the lemmas of this library.
-/

public section

open Filter ProbabilityTheory Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι]

section Values

variable [TopologicalSpace E]

section Nonempty

variable [Nonempty ι]

/-- The **jump of the process `X` at the random time `τ`**, `ΔX_τ 1_{τ < ∞}`: it is
`X t ω - X₋ t ω` where `τ ω = t` is finite, and `0` where `τ ω = ∞`. Here `X₋` is
`MeasureTheory.leftLimProcess X`. -/
noncomputable def jumpAt [Zero E] [Sub E] (X : ι → Ω → E) (τ : Ω → WithTop ι) : Ω → E :=
  {ω | τ ω ≠ ⊤}.indicator (stoppedValue (X - leftLimProcess X) τ)

section ZeroSub

variable [Zero E] [Sub E] {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}

/-- The jump at `τ` as the difference of the values of `X` and of `X₋` at `τ`, where `τ` is
finite. -/
theorem jumpAt_eq_indicator_sub (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    jumpAt X τ =
      {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ - stoppedValue (leftLimProcess X) τ) :=
  (rfl)

/-- There is no jump where the random time is infinite. -/
theorem jumpAt_of_eq_top (h : τ ω = ⊤) : jumpAt X τ ω = 0 :=
  indicator_of_notMem (s := {ω | τ ω ≠ ⊤}) (not_not.2 h) _

/-- Where the random time is `t`, the jump is `X t - X₋ t`. -/
theorem jumpAt_of_eq_coe (h : τ ω = t) : jumpAt X τ ω = X t ω - leftLimProcess X t ω := by
  have h' : τ ω ≠ ⊤ := h ▸ WithTop.coe_ne_top
  rw [jumpAt, indicator_of_mem (s := {ω | τ ω ≠ ⊤}) h', stoppedValue_of_eq h, Pi.sub_apply,
    Pi.sub_apply]

/-- The jump at `τ` only depends on the path up to `τ`. -/
theorem jumpAt_congr {Y : ι → Ω → E} (h : ∀ s : ι, (s : WithTop ι) ≤ τ ω → X s ω = Y s ω) :
    jumpAt X τ ω = jumpAt Y τ ω := by
  by_cases hτ : τ ω = ⊤
  · rw [jumpAt_of_eq_top hτ, jumpAt_of_eq_top hτ]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ
  have h' : ∀ s ≤ t, X s ω = Y s ω := fun s hs ↦ h s ((WithTop.coe_le_coe.2 hs).trans_eq ht)
  rw [jumpAt_of_eq_coe ht.symm, jumpAt_of_eq_coe ht.symm, h' t le_rfl, leftLimProcess_congr h']

/-- Indistinguishable processes have almost surely equal jumps at every random time. -/
protected theorem _root_.ProbabilityTheory.Indistinguishable.jumpAt_ae_eq {_ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ι → Ω → E} (h : X ≡ᵐ[P] Y) (τ : Ω → WithTop ι) :
    jumpAt X τ =ᵐ[P] jumpAt Y τ := by
  filter_upwards [h] with ω hω using jumpAt_congr fun s _ ↦ hω s

/-- The jump at a deterministic time `t` is `X t - X₋ t`. -/
@[simp]
theorem jumpAt_const_coe (X : ι → Ω → E) (t : ι) :
    jumpAt X (fun _ ↦ (t : WithTop ι)) = X t - leftLimProcess X t :=
  funext fun _ ↦ jumpAt_of_eq_coe rfl

/-- There is no jump at the infinite time. -/
@[simp]
theorem jumpAt_const_top (X : ι → Ω → E) : jumpAt X (fun _ ↦ ⊤) = 0 :=
  funext fun _ ↦ jumpAt_of_eq_top rfl

end ZeroSub

/-- A process constant in time does not jump. -/
@[simp]
theorem jumpAt_const [AddGroup E] [T2Space E] (Y : Ω → E) (τ : Ω → WithTop ι) :
    jumpAt (fun _ : ι ↦ Y) τ = 0 := by
  ext ω
  by_cases hτ : τ ω = ⊤
  · exact jumpAt_of_eq_top hτ
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ
  rw [jumpAt_of_eq_coe ht.symm, leftLimProcess_const, sub_self, Pi.zero_apply]

/-- The zero process does not jump. -/
@[simp]
theorem jumpAt_zero [AddGroup E] [T2Space E] (τ : Ω → WithTop ι) :
    jumpAt (0 : ι → Ω → E) τ = 0 :=
  jumpAt_const 0 τ

/-- The jump of the negation of a process is the negation of its jump. No regularity of the paths
is needed. -/
@[simp]
theorem jumpAt_neg [AddCommGroup E] [ContinuousNeg E] [T2Space E] (X : ι → Ω → E)
    (τ : Ω → WithTop ι) : jumpAt (-X) τ = -jumpAt X τ := by
  ext ω
  by_cases hτ : τ ω = ⊤
  · simp [jumpAt_of_eq_top hτ]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ
  simp only [Pi.neg_apply, jumpAt_of_eq_coe ht.symm, leftLimProcess_neg]
  abel

end Nonempty

section OrderBot

variable [OrderBot ι]

/-- There is no jump at the initial time. -/
@[simp]
theorem jumpAt_const_bot [AddGroup E] (X : ι → Ω → E) : jumpAt X (fun _ ↦ ⊥) = 0 := by
  rw [← WithTop.coe_bot, jumpAt_const_coe, leftLimProcess_bot, sub_self]

/-- **The jumps of a stopped process**: the jump of `1_{σ > ⊥} X^σ` at `τ` is the jump of `X` at `τ`
on the event `{⊥ < σ, τ ≤ σ}`, and `0` elsewhere. No regularity of the paths is needed. -/
theorem jumpAt_stopIndicator [T2Space E] [AddGroup E] (σ τ : Ω → WithTop ι) (X : ι → Ω → E) :
    jumpAt (stopIndicator σ X) τ = {ω | ⊥ < σ ω ∧ τ ω ≤ σ ω}.indicator (jumpAt X τ) := by
  ext ω
  by_cases hτ : τ ω = ⊤
  · rw [jumpAt_of_eq_top hτ, indicator_apply, jumpAt_of_eq_top hτ, ite_self]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ
  rw [jumpAt_of_eq_coe ht.symm, stopIndicator_sub_leftLimProcess, indicator_apply,
    jumpAt_of_eq_coe ht.symm]
  simp only [mem_ofPred_eq, ← ht]
  split_ifs with h₁ h₂ h₂
  · rfl
  · -- The two conditions differ only if `σ = τ = ⊥`, where there is no jump.
    have hσ : σ ω = ⊥ := not_bot_lt_iff.1 fun h ↦ h₂ ⟨h, h₁⟩
    have htbot : t = ⊥ := le_bot_iff.1 (WithTop.coe_le_coe.1 (h₁.trans_eq hσ))
    rw [htbot, leftLimProcess_bot, sub_self]
  · exact absurd h₂.2 h₁
  · rfl

end OrderBot

section Limits

variable [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [T2Space E] [AddCommGroup E]
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω}

/-- The jump of a sum is the sum of the jumps, for paths with left limits. -/
theorem jumpAt_add [ContinuousAdd E] (hX : ∀ t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l))
    (hY : ∀ t, ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l)) :
    jumpAt (X + Y) τ ω = jumpAt X τ ω + jumpAt Y τ ω := by
  by_cases hτ : τ ω = ⊤
  · simp only [jumpAt_of_eq_top hτ, add_zero]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ
  simp only [jumpAt_of_eq_coe ht.symm, leftLimProcess_add (hX t) (hY t), Pi.add_apply]
  abel

/-- The jump of a difference is the difference of the jumps, for paths with left limits. -/
theorem jumpAt_sub [ContinuousSub E] (hX : ∀ t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l))
    (hY : ∀ t, ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l)) :
    jumpAt (X - Y) τ ω = jumpAt X τ ω - jumpAt Y τ ω := by
  by_cases hτ : τ ω = ⊤
  · simp only [jumpAt_of_eq_top hτ, sub_zero]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ
  simp only [jumpAt_of_eq_coe ht.symm, leftLimProcess_sub (hX t) (hY t), Pi.sub_apply]
  abel

end Limits

/-- The jump of a scalar multiple is the scalar multiple of the jump, for paths with left limits. -/
theorem jumpAt_const_smul [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [T2Space E]
    [AddGroup E] {R : Type*} [DistribSMul R E] [ContinuousConstSMul R E] {X : ι → Ω → E}
    {τ : Ω → WithTop ι} {ω : Ω} (c : R) (hX : ∀ t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    jumpAt (c • X) τ ω = c • jumpAt X τ ω := by
  by_cases hτ : τ ω = ⊤
  · simp only [jumpAt_of_eq_top hτ, smul_zero]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ
  simp only [jumpAt_of_eq_coe ht.symm, leftLimProcess_const_smul c (hX t), Pi.smul_apply, smul_sub]


end Values

section Variation

variable [Nonempty ι] [SeminormedAddCommGroup E]

/-- A jump of a process is at most the total variation of the path. No regularity of the path is
needed: where it has no left limit, the jump is measured from the value at the predecessor, or
vanishes. -/
theorem eNorm_jumpAt_le_eVariationOn (X : ι → Ω → E) (τ : Ω → WithTop ι) (ω : Ω) :
    ‖jumpAt X τ ω‖ₑ ≤ eVariationOn (X · ω) univ := by
  let _ : TopologicalSpace ι := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  by_cases hτ : τ ω = ⊤
  · simp [jumpAt_of_eq_top hτ]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ
  rw [jumpAt_of_eq_coe ht.symm, ← eDist_eq_eNorm_sub]
  have hle (s : ι) : edist (X t ω) (X s ω) ≤ eVariationOn (X · ω) univ :=
    eVariationOn.edist_le (X · ω) (mem_univ t) (mem_univ s)
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    rw [leftLimProcess_of_covBy hs]
    exact hle s
  rw [leftLimProcess_of_not_covBy (not_exists.1 hcov)]
  have hclosed : IsClosed {y | edist (X t ω) y ≤ eVariationOn (X · ω) univ} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  exact hclosed.mem_of_mapClusterPt (mapClusterPt_leftLim (X · ω) t) (.of_forall hle)

end Variation

/-! ### Measurability -/

section Measurability

variable [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [TopologicalSpace E] [PseudoMetrizableSpace E]
  {X : ι → Ω → E} {τ : Ω → WithTop ι}

/-- **The jump of a predictable process at a random time is known strictly before that time**: if
`X` is predictable and its paths have left limits, then `ΔX_τ 1_{τ < ∞}` is strongly measurable for
the strict past `𝓕_{τ−}`. -/
theorem IsStronglyPredictable.stronglyMeasurable_jumpAt [Zero E] [Sub E] [ContinuousSub E]
    (hX : IsStronglyPredictable 𝓕 X) (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l))
    (τ : Ω → WithTop ι) : StronglyMeasurable[𝓕.leftMeasurableSpace τ] (jumpAt X τ) :=
  (hX.sub (StronglyAdapted.isStronglyPredictable_leftLimProcess hX.stronglyMeasurable_apply
    hlim)).stronglyMeasurable_indicator_stoppedValue_left τ

/-- The jump of a strongly adapted càdlàg process at a stopping time `τ` is strongly measurable for
the σ-algebra of `τ`. -/
theorem StronglyAdapted.stronglyMeasurable_jumpAt [AddGroup E] [ContinuousSub E]
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hτ : IsStoppingTime 𝓕 τ) :
    StronglyMeasurable[hτ.measurableSpace] (jumpAt X τ) := by
  borelize ι
  exact ((hX.isStronglyProgressive_jump hXc).stronglyMeasurable_stoppedValue hτ).indicator
    (hτ.measurable (measurableSet_singleton ⊤)).compl

/-- The jump at a stopping time of a process with almost everywhere strongly measurable values and
almost surely càdlàg paths is almost everywhere strongly measurable. The process need not be
adapted. -/
theorem aestronglyMeasurable_jumpAt [AddGroup E] [ContinuousSub E] {P : Measure Ω}
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hXc : ∀ᵐ ω ∂P, IsCadlag (X · ω))
    (hτ : IsStoppingTime 𝓕 τ) : AEStronglyMeasurable (jumpAt X τ) P := by
  obtain ⟨Y, hY, hYc, hXY⟩ := TauCeti.Probability.exists_stronglyMeasurable_indist_forall_of_ae
    (p := IsCadlag) ⟨fun _ ↦ 0, IsCadlag.const⟩ (fun _ h ↦ h.isRightContinuous) hX hXc
  -- Every σ-algebra of the filtration `⊤` is `mΩ`, so `Y` is adapted to it.
  have h_top (s : ι) : mΩ ≤ (⊤ : Filtration ι mΩ) s := le_rfl
  have hY_top : StronglyAdapted (⊤ : Filtration ι mΩ) Y := fun s ↦ (hY s).mono (h_top s)
  have hτ_top : IsStoppingTime (⊤ : Filtration ι mΩ) τ := fun s ↦ h_top s _ (𝓕.le s _ (hτ s))
  refine ((hY_top.stronglyMeasurable_jumpAt hYc hτ_top).mono
    hτ_top.measurableSpace_le).aestronglyMeasurable.congr ?_
  filter_upwards [hXY] with ω hω
  exact jumpAt_congr fun s _ ↦ (hω s).symm

end Measurability

end MeasureTheory

/-! ### Integrability -/

open MeasureTheory

namespace TauCeti.HasLocallyIntegrableVariation

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [SeminormedAddCommGroup E] {A : ι → Ω → E} {τ : Ω → WithTop ι}

/-- Let `A` be a process of locally integrable variation with almost everywhere strongly measurable
values and almost surely càdlàg paths, and `τ` a stopping time. There are events `G n` of the strict
past `𝓕_{τ−}`, which almost surely eventually contain every point of `{τ < ∞}`, on which the jump
`ΔA_τ` is integrable. For values in a complete space the paths are automatically càdlàg, see
`TauCeti.HasLocallyIntegrableVariation.exists_integrable_indicator_jumpAt`. -/
theorem exists_integrable_indicator_jumpAt_of_ae_isCadlag
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P) (hAm : ∀ t, AEStronglyMeasurable (A t) P)
    (hAc : ∀ᵐ ω ∂P, IsCadlag (A · ω)) (hτ : IsStoppingTime 𝓕 τ) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet[𝓕.leftMeasurableSpace τ] (G n)) ∧
      (∀ᵐ ω ∂P, τ ω ≠ ⊤ → ∀ᶠ n in atTop, ω ∈ G n) ∧
      ∀ n, Integrable ((G n).indicator (jumpAt A τ)) P := by
  obtain ⟨ρ, hρ, h⟩ := hasLocallyIntegrableVariation_iff.1 hA_loc
  refine ⟨fun n ↦ {ω | ⊥ < ρ n ω ∧ τ ω ≤ ρ n ω},
    fun n ↦ (hρ.isStoppingTime n).measurableSet_leftMeasurableSpace_bot_lt_le τ, ?_, fun n ↦ ?_⟩
  · filter_upwards [hρ.tendsto_top] with ω hω hτω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτω
    filter_upwards [hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))] with n hn
    exact ⟨bot_le.trans_lt hn, ht ▸ hn.le⟩
  · have hG := hτ.leftMeasurableSpace_le_ambient _
      ((hρ.isStoppingTime n).measurableSet_leftMeasurableSpace_bot_lt_le τ)
    refine ⟨(aestronglyMeasurable_jumpAt hAm hAc hτ).indicator hG,
      (lintegral_mono fun ω ↦ ?_).trans_lt (h n).lintegral_eVariationOn_lt_top⟩
    rw [eNorm_indicator_eq_indicator_eNorm]
    refine indicator_apply_le' (fun hω ↦ ?_) fun _ ↦ zero_le
    -- On `G n` the jump of `A` is that of the stopped process, which has integrable variation.
    have heq : jumpAt A τ ω = jumpAt (stopIndicator (ρ n) A) τ ω :=
      jumpAt_congr fun s hs ↦ (stopIndicator_apply_of_le hω.1 (hs.trans hω.2)).symm
    exact heq ▸ eNorm_jumpAt_le_eVariationOn _ _ _

/-- **Local integrability of jumps.** Let `A` be a process of locally integrable variation with
almost everywhere strongly measurable values in a complete space, and `τ` a stopping time. There are
events `G n` of the strict past `𝓕_{τ−}`, which almost surely eventually contain every point of
`{τ < ∞}`, on which the jump `ΔA_τ` is integrable. -/
theorem exists_integrable_indicator_jumpAt [CompleteSpace E]
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P) (hAm : ∀ t, AEStronglyMeasurable (A t) P)
    (hτ : IsStoppingTime 𝓕 τ) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet[𝓕.leftMeasurableSpace τ] (G n)) ∧
      (∀ᵐ ω ∂P, τ ω ≠ ⊤ → ∀ᶠ n in atTop, ω ∈ G n) ∧
      ∀ n, Integrable ((G n).indicator (jumpAt A τ)) P :=
  hA_loc.exists_integrable_indicator_jumpAt_of_ae_isCadlag hAm hA_loc.ae_isCadlag hτ

end TauCeti.HasLocallyIntegrableVariation
