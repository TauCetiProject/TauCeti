/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LimitProcess
public import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppedValue

/-!
# Values of a process at a possibly infinite random time

Mathlib's `MeasureTheory.stoppedValue X τ` is the value of a process `X` at a random time
`τ : Ω → WithTop ι`, with an arbitrary value where `τ = ⊤`. For a process which converges almost
surely as time tends to infinity, such as a uniformly integrable right-continuous martingale, the
right value at `⊤` is the limit `X_∞`, Mathlib's `𝓕.limitProcess X P`. This file defines the value
`𝓕.stoppedValue' X τ P` of `X` at `τ` with this convention, so that `X_τ = X_∞` on `{τ = ⊤}`.

## Main declarations

* `MeasureTheory.Filtration.stoppedValue'`: the value of `X` at `τ`, with the limit of `X` as value
  at `⊤`.
* `MeasureTheory.IsStoppingTime.measurableSet_eq_top_inter_iff`: inside `{τ = ⊤}`, the past of the
  stopping time `τ` and the σ-algebra `⨆ t, 𝓕 t` have the same events.
* `MeasureTheory.IsStronglyProgressive.stronglyMeasurable_stoppedValue'`: for a strongly progressive
  process, `X_τ` is strongly measurable for the past of the stopping time `τ`.
* `MeasureTheory.Filtration.HasLimitProcess.ae_tendsto_stoppedProcess` and
  `MeasureTheory.Filtration.HasLimitProcess.limitProcess_stoppedProcess`: if `X` converges almost
  surely, then the stopped process `X^τ` converges almost surely to `X_τ`, and `X_τ` is its limit
  process.

## Provenance

The notion `stoppedValue'` and the names of its basic lemmas are those of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Etienne Marion: file
`BrownianMotion/Auxiliary/StoppedValue.lean`. The definition and the proofs are written anew.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι}

namespace Filtration

section Preorder

variable [Preorder ι] [TopologicalSpace E] [Zero E] {𝓕 : Filtration ι mΩ}

/-- The value of the process `X` at the random time `τ`, where the value at time `⊤` is the limit
`𝓕.limitProcess X P` of `X`. Where `τ` is finite this is `MeasureTheory.stoppedValue X τ`. -/
noncomputable def stoppedValue' (X : ι → Ω → E) (τ : Ω → WithTop ι) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (ω : Ω) : E :=
  (τ ω).recTopCoe (𝓕.limitProcess X P ω) (X · ω)

/-- Where `τ = ⊤`, the value of `X` at `τ` is the limit of `X`. -/
@[simp]
theorem stoppedValue'_of_eq_top (h : τ ω = ⊤) :
    𝓕.stoppedValue' X τ P ω = 𝓕.limitProcess X P ω := by
  rw [stoppedValue', h, WithTop.recTopCoe_top]

/-- Where `τ = t`, the value of `X` at `τ` is `X t`. -/
@[simp]
theorem stoppedValue'_of_eq_coe (h : τ ω = t) : 𝓕.stoppedValue' X τ P ω = X t ω := by
  rw [stoppedValue', h, WithTop.recTopCoe_coe]

/-- Where `τ` is finite, the value of `X` at `τ` is `X (τ ω)`. -/
theorem stoppedValue'_of_ne_top (h : τ ω ≠ ⊤) :
    𝓕.stoppedValue' X τ P ω = X ((τ ω).untop h) ω :=
  stoppedValue'_of_eq_coe (WithTop.coe_untop _ h).symm

/-- Where `τ` is finite, the value of `X` at `τ` is Mathlib's `MeasureTheory.stoppedValue`. -/
theorem stoppedValue'_eq_stoppedValue [Nonempty ι] (h : τ ω ≠ ⊤) :
    𝓕.stoppedValue' X τ P ω = stoppedValue X τ ω := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h
  rw [stoppedValue'_of_eq_coe hs.symm, stoppedValue_of_eq hs.symm]

/-- The value of `X` at the constant time `⊤` is its limit. -/
theorem stoppedValue'_const_top (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    𝓕.stoppedValue' X (fun _ ↦ ⊤) P = 𝓕.limitProcess X P :=
  funext fun _ ↦ stoppedValue'_of_eq_top rfl

/-- The value of `X` at the constant time `t` is `X t`. -/
theorem stoppedValue'_const (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (t : ι) :
    𝓕.stoppedValue' X (fun _ ↦ t) P = X t :=
  funext fun _ ↦ stoppedValue'_of_eq_coe rfl

end Preorder

section LinearOrder

variable [LinearOrder ι] [TopologicalSpace E] [Zero E] {𝓕 : Filtration ι mΩ}

/-- The value of `X` at the time `min t τ`, for a fixed time `t`, is the value at time `t` of the
stopped process `X^τ`. -/
theorem stoppedValue'_const_min [Nonempty ι] (X : ι → Ω → E) (τ : Ω → WithTop ι)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) (t : ι) :
    𝓕.stoppedValue' X (fun ω ↦ min (t : WithTop ι) (τ ω)) P = stoppedProcess X τ t := by
  ext ω
  rw [stoppedProcess_eq_stoppedValue,
    stoppedValue'_eq_stoppedValue (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))]

/-- Where `τ ≤ t`, the value of `X` at `τ` is the value at time `t` of the stopped process `X^τ`. -/
theorem stoppedValue'_eq_stoppedProcess [Nonempty ι] (h : τ ω ≤ t) :
    𝓕.stoppedValue' X τ P ω = stoppedProcess X τ t ω := by
  rw [stoppedProcess_eq_of_ge h,
    stoppedValue'_eq_stoppedValue (ne_top_of_le_ne_top WithTop.coe_ne_top h), stoppedValue]

/-- Indistinguishable processes have almost surely equal values at every random time. -/
@[gcongr]
theorem stoppedValue'_congr [T2Space E] (h : X ≡ᵐ[P] Y) :
    𝓕.stoppedValue' X τ P =ᵐ[P] 𝓕.stoppedValue' Y τ P := by
  filter_upwards [h, 𝓕.limitProcess_congr h] with ω hω hlim
  cases hτ : τ ω with
  | top => rw [stoppedValue'_of_eq_top hτ, stoppedValue'_of_eq_top hτ, hlim]
  | coe s => rw [stoppedValue'_of_eq_coe hτ, stoppedValue'_of_eq_coe hτ, hω s]

/-- If a process `X` converges almost surely, then almost surely the stopped process `X^τ` converges
to the value of `X` at `τ`, for every random time `τ`. -/
theorem HasLimitProcess.ae_tendsto_stoppedProcess [Nonempty ι] (hX : 𝓕.HasLimitProcess X P)
    (τ : Ω → WithTop ι) :
    ∀ᵐ ω ∂P, Tendsto (stoppedProcess X τ · ω) atTop (𝓝 (𝓕.stoppedValue' X τ P ω)) := by
  filter_upwards [hX.ae_tendsto_limitProcess] with ω hω
  cases hτ : τ ω with
  | top =>
    rw [stoppedValue'_of_eq_top hτ]
    exact hω.congr fun s ↦ (stoppedProcess_eq_of_le (hτ ▸ le_top)).symm
  | coe s =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop s] with r hr
    exact stoppedValue'_eq_stoppedProcess (hτ ▸ WithTop.coe_le_coe.2 hr)

end LinearOrder

end Filtration

section Measurability

/-- Inside the event `{τ = ⊤}`, the past of a stopping time `τ` has the same events as the σ-algebra
`⨆ t, 𝓕 t` generated by the whole filtration. -/
theorem IsStoppingTime.measurableSet_eq_top_inter_iff [Preorder ι] {𝓕 : Filtration ι mΩ}
    (hτ : IsStoppingTime 𝓕 τ) (s : Set Ω) :
    MeasurableSet[hτ.measurableSpace] ({ω | τ ω = ⊤} ∩ s) ↔
      MeasurableSet[⨆ t, 𝓕 t] ({ω | τ ω = ⊤} ∩ s) := by
  refine ⟨fun h ↦ hτ.measurableSpace_le' _ h, fun h ↦ (hτ.measurableSet _).2 ⟨h, fun t ↦ ?_⟩⟩
  -- a time which is at most `t` is not `⊤`
  have hempty : {ω | τ ω = ⊤} ∩ s ∩ {ω | τ ω ≤ t} = ∅ :=
    eq_empty_of_forall_notMem fun ω ⟨⟨(htop : τ ω = ⊤), _⟩, (hle : τ ω ≤ t)⟩ ↦
      WithTop.not_top_le_coe t (htop ▸ hle)
  exact hempty ▸ @MeasurableSet.empty Ω (𝓕 t)

variable [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {𝓕 : Filtration ι mΩ}
  [TopologicalSpace E] [Zero E]

/-- The value of a strongly progressive process at a stopping time `τ`, with its limit as value at
`⊤`, is strongly measurable for the past of `τ`. -/
theorem IsStronglyProgressive.stronglyMeasurable_stoppedValue'
    [TopologicalSpace.PseudoMetrizableSpace E] (hX : IsStronglyProgressive 𝓕 X)
    (hτ : IsStoppingTime 𝓕 τ) :
    StronglyMeasurable[hτ.measurableSpace] (𝓕.stoppedValue' X τ P) := by
  classical
  have hmeas := hτ.measurableSet_eq_top'
  have htop : MeasurableSet[hτ.measurableSpace] {ω | τ ω = ⊤} := by
    simpa only [inter_univ] using
      (hτ.measurableSet_eq_top_inter_iff univ).2 (by simpa only [inter_univ] using hmeas)
  have hlim : StronglyMeasurable[hτ.measurableSpace]
      ({ω | τ ω = ⊤}.indicator (𝓕.limitProcess X P)) :=
    (𝓕.stronglyMeasurable_limitProcess.indicator
      hmeas).stronglyMeasurable_of_measurableSpace_le_on hmeas
      (fun s hs ↦ (hτ.measurableSet_eq_top_inter_iff s).2 hs)
      fun ω hω ↦ indicator_of_notMem hω _
  have heq : 𝓕.stoppedValue' X τ P = {ω | τ ω = ⊤}.piecewise
      ({ω | τ ω = ⊤}.indicator (𝓕.limitProcess X P)) (stoppedValue X τ) := by
    ext ω
    by_cases h : τ ω = ⊤
    · simp [h]
    · simp [h, Filtration.stoppedValue'_eq_stoppedValue]
  exact heq ▸ hlim.piecewise htop (hX.stronglyMeasurable_stoppedValue hτ)

variable [TopologicalSpace.PseudoMetrizableSpace E]

/-- If a strongly progressive process converges almost surely, then so does the process stopped at
any stopping time. -/
protected theorem Filtration.HasLimitProcess.stoppedProcess (hlim : 𝓕.HasLimitProcess X P)
    (hX : IsStronglyProgressive 𝓕 X) (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.HasLimitProcess (stoppedProcess X τ) P :=
  ⟨𝓕.stoppedValue' X τ P, (hX.stronglyMeasurable_stoppedValue' hτ).mono hτ.measurableSpace_le',
    hlim.ae_tendsto_stoppedProcess τ⟩

/-- If a strongly progressive process `X` converges almost surely, then the limit of the process
stopped at a stopping time `τ` is the value of `X` at `τ`. -/
theorem Filtration.HasLimitProcess.limitProcess_stoppedProcess [T2Space E]
    (hlim : 𝓕.HasLimitProcess X P) (hX : IsStronglyProgressive 𝓕 X) (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.limitProcess (stoppedProcess X τ) P =ᵐ[P] 𝓕.stoppedValue' X τ P :=
  𝓕.limitProcess_ae_eq ((hX.stronglyMeasurable_stoppedValue' hτ).mono hτ.measurableSpace_le')
    (hlim.ae_tendsto_stoppedProcess τ)

end Measurability

end MeasureTheory
