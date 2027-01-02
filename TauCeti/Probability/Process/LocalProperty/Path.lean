/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Topology.Order.Cadlag

/-!
# Path properties holding locally

This file relates the local properties of processes (`ProbabilityTheory.Locally`) that are
properties of their paths to the almost sure ones.

A property of paths which holds for the zero path and is preserved when a path is stopped at a
deterministic positive time gives a stable class of processes, those whose every path has the
property (`ProbabilityTheory.isStable_forall_path`). Right continuity, the càdlàg property and
continuity are such properties (`MeasureTheory.Filtration.isStable_isRightContinuous`,
`MeasureTheory.Filtration.isStable_isCadlag`, `MeasureTheory.Filtration.isStable_continuous`).
The strongly predictable processes with càdlàg paths also form a stable class
(`MeasureTheory.Filtration.isStable_isStronglyPredictable_isCadlag`), and so do the processes
almost surely bounded by a given random variable
(`MeasureTheory.Filtration.isStable_ae_norm_le`) or by some constant
(`MeasureTheory.Filtration.isStable_exists_ae_norm_le`), and those whose jumps are almost surely
bounded by a given random variable (`MeasureTheory.Filtration.isStable_ae_norm_jump_le`).

On a complete filtration, random times almost surely equal to `⊤` form a localizing sequence
(`ProbabilityTheory.isLocalizingSequence_of_ae_eq_top`). Consequently a property of paths which
holds almost surely and for the zero path holds locally (`ProbabilityTheory.locally_of_ae`): stop at
`⊤` on the event where the path has the property and at `⊥` elsewhere. Conversely, a property of
the path at each time `i` which only depends on the path up to some time `k` holds almost surely as
soon as it holds locally (`ProbabilityTheory.Locally.ae`, `ProbabilityTheory.Locally.ae_of_ae`),
since the localizing times eventually exceed every time. So on a complete filtration such a
property, if it holds for the zero path, holds locally iff it holds almost surely
(`ProbabilityTheory.locally_iff_ae`), and this holds in particular for right continuity, càdlàg
paths and continuous paths (`ProbabilityTheory.locally_isRightContinuous_iff`,
`ProbabilityTheory.locally_isCadlag_iff`, `ProbabilityTheory.locally_continuous_iff`). For the
property holding almost surely in the localized form, no completeness is needed
(`ProbabilityTheory.locally_ae_iff_ae`). In particular, on a complete filtration, having càdlàg
paths locally and having almost surely càdlàg paths locally are equivalent
(`ProbabilityTheory.locally_isCadlag_iff_locally_ae`). Without completeness, almost every path of a
process which has locally càdlàg paths is càdlàg (`ProbabilityTheory.Locally.ae_isCadlag`), and
likewise for right-continuous paths (`ProbabilityTheory.Locally.ae_isRightContinuous`), and for
a process with càdlàg paths, adding the càdlàg property of all paths to a local property does not
change it (`ProbabilityTheory.locally_and_isCadlag_iff`).

On a complete filtration, if a local property implies adaptedness, then on some event of full
measure in the initial σ-algebra the restriction of the process is adapted, and its paths have any
given property which holds almost surely
(`ProbabilityTheory.Locally.exists_measurableSet_bot_stronglyAdapted_indicator`).

Monotonicity of the paths needs no topology: the processes with almost surely nondecreasing paths
form a stable class (`MeasureTheory.Filtration.isStable_ae_monotone`), and the paths are almost
surely nondecreasing locally iff they are (`ProbabilityTheory.locally_ae_monotone_iff`).

Finally, a process has locally a property together with an almost surely vanishing initial value
iff it has the property locally and its initial value vanishes almost surely
(`ProbabilityTheory.locally_ae_bot_eq_zero_and_iff`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII §1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, Chapter I, §1d.

## Provenance

The statements of `locally_of_ae`, `Locally.ae`, `Locally.ae_of_ae`, `locally_iff_ae`,
`locally_ae_bot_eq_zero_and_iff` and of the stability and locality of right-continuous, càdlàg and
continuous paths follow brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/Locally.lean`, by Rémy Degenne and Kexing Ying. Here the
stability of path properties is derived from a single criterion, `isStable_forall_path`, and the
locality condition is stated with `Set.EqOn`. The proofs were written for this file from the
mathematics.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} [Zero E]

section Locality

variable [TopologicalSpace ι] [OrderTopology ι] {X : ι → Ω → E}

/-- On a complete filtration, a property of paths which holds for almost every path of `X` and for
the zero path holds locally for `X`. -/
theorem locally_of_ae [𝓕.IsComplete P] {p : (ι → E) → Prop} (hX : ∀ᵐ ω ∂P, p (X · ω))
    (h0 : p 0) : Locally (fun Y ↦ ∀ ω, p (Y · ω)) 𝓕 X P := by
  classical
  -- Stop at `⊤` on the event where the path of `X` has the property, and at `⊥` elsewhere.
  let G : Set Ω := {ω | p (X · ω)}
  refine locally_iff_stopIndicator.2 ⟨fun _ ↦ G.piecewise (fun _ ↦ ⊤) (fun _ ↦ ⊥),
    isLocalizingSequence_of_ae_eq_top fun _ ↦ hX.mono fun ω hω ↦ by simp [G, hω], fun _ ω ↦ ?_⟩
  by_cases hω : p (X · ω)
  · convert hω using 1
    ext t
    exact stopIndicator_apply_of_lt (by simp [G, hω])
  · convert h0 using 1
    ext t
    exact stopIndicator_apply_of_eq_bot (by simp [G, hω])

/-- If a property `p f i` of a path `f` at a time `i` only depends on `f` up to some time `k`, and
if `X` has locally the property that almost every path has `p` at all times, then almost every
path of `X` has `p` at all times. -/
theorem Locally.ae_of_ae {p : (ι → E) → ι → Prop}
    (hp : ∀ i, ∃ k, ∀ f g, EqOn f g (Iic k) → p f i → p g i)
    (hX : Locally (fun Y ↦ ∀ᵐ ω ∂P, ∀ i, p (Y · ω) i) 𝓕 X P) :
    ∀ᵐ ω ∂P, ∀ i, p (X · ω) i := by
  obtain ⟨τ, hτ, hpτ⟩ := locally_iff_stopIndicator.1 hX
  filter_upwards [hτ.toIsPreLocalizingSequence.ae_eventually_eqOn_stopIndicator (X := X),
    ae_all_iff.2 hpτ] with ω hω hpω i
  obtain ⟨k, hk⟩ := hp i
  obtain ⟨n, hn⟩ := (hω k).exists
  exact hk _ _ hn (hpω n i)

/-- If a property `p f i` of a path `f` at a time `i` only depends on `f` up to some time `k`, and
if `X` has locally the property that every path has `p` at all times, then almost every path of
`X` has `p` at all times. -/
theorem Locally.ae {p : (ι → E) → ι → Prop}
    (hp : ∀ i, ∃ k, ∀ f g, EqOn f g (Iic k) → p f i → p g i)
    (hX : Locally (fun Y ↦ ∀ ω i, p (Y · ω) i) 𝓕 X P) :
    ∀ᵐ ω ∂P, ∀ i, p (X · ω) i :=
  (hX.mono fun _ hY ↦ ae_of_all _ hY).ae_of_ae hp

/-- A property `p f i` of a path `f` at a time `i` which only depends on `f` up to some time `k`
holds almost surely at all times iff it holds so locally. -/
theorem locally_ae_iff_ae {p : (ι → E) → ι → Prop}
    (hp : ∀ i, ∃ k, ∀ f g, EqOn f g (Iic k) → p f i → p g i) :
    Locally (fun Y ↦ ∀ᵐ ω ∂P, ∀ i, p (Y · ω) i) 𝓕 X P ↔ ∀ᵐ ω ∂P, ∀ i, p (X · ω) i :=
  ⟨Locally.ae_of_ae hp, fun h ↦ .of_prop h⟩

/-- On a complete filtration, a property `p f i` of a path `f` at a time `i`, which holds for the
zero path and only depends on `f` up to some time `k`, holds locally for every path at all
times iff it holds for almost every path at all times. -/
theorem locally_iff_ae [𝓕.IsComplete P] {p : (ι → E) → ι → Prop}
    (hp : ∀ i, ∃ k, ∀ f g, EqOn f g (Iic k) → p f i → p g i) (h0 : ∀ i, p 0 i) :
    Locally (fun Y ↦ ∀ ω i, p (Y · ω) i) 𝓕 X P ↔ ∀ᵐ ω ∂P, ∀ i, p (X · ω) i :=
  ⟨Locally.ae hp, fun h ↦ locally_of_ae (p := fun f ↦ ∀ i, p f i) h h0⟩

/-- A process has locally a property `p` together with an almost surely vanishing initial value
iff it has `p` locally and its initial value vanishes almost surely. -/
theorem locally_ae_bot_eq_zero_and_iff {p : (ι → Ω → E) → Prop} :
    Locally (fun Y ↦ p Y ∧ ∀ᵐ ω ∂P, Y ⊥ ω = 0) 𝓕 X P ↔
      Locally p 𝓕 X P ∧ ∀ᵐ ω ∂P, X ⊥ ω = 0 := by
  refine ⟨fun h ↦ ⟨h.left, ?_⟩, fun ⟨hp, h0⟩ ↦ ?_⟩
  · have h' := (h.right.mono fun Y hY ↦ hY.mono fun ω hω (_ : ι) ↦ hω).ae_of_ae
      (p := fun f _ ↦ f ⊥ = 0) fun _ ↦ ⟨⊥, fun f g hfg hf ↦ (hfg self_mem_Iic).symm.trans hf⟩
    filter_upwards [h'] with ω hω using hω ⊥
  · have hstable : IsStable 𝓕 fun Y : ι → Ω → E ↦ ∀ᵐ ω ∂P, Y ⊥ ω = 0 :=
      isStable_ae_path (p := fun f ↦ f ⊥ = 0) rfl fun f u _ hf ↦ by simpa using hf
    exact (hstable.locally_and_iff_of_prop h0).2 hp

/-- A process has locally almost surely nondecreasing paths iff almost all its paths are
nondecreasing. -/
theorem locally_ae_monotone_iff [Preorder E] :
    Locally (fun Y ↦ ∀ᵐ ω ∂P, Monotone (Y · ω)) 𝓕 X P ↔ ∀ᵐ ω ∂P, Monotone (X · ω) := by
  have h (f : ι → E) : Monotone f ↔ ∀ i, ∀ s ≤ i, f s ≤ f i := ⟨fun hf _ _ hs ↦ hf hs,
    fun hf _ _ hst ↦ hf _ _ hst⟩
  simp_rw [h]
  exact locally_ae_iff_ae (p := fun f i ↦ ∀ s ≤ i, f s ≤ f i) fun i ↦ ⟨i, fun f g hfg hf s hs ↦
    (hfg hs).symm.trans_le ((hf s hs).trans_eq (hfg self_mem_Iic))⟩

variable [TopologicalSpace E]

omit [OrderBot ι] [Zero E] in
/-- Right continuity of a path at a time `i` only depends on the path up to some time `k`. -/
private theorem exists_forall_eqOn_Iic_continuousWithinAt_Ioi (i : ι) :
    ∃ k, ∀ f g : ι → E, EqOn f g (Iic k) → ContinuousWithinAt f (Ioi i) i →
      ContinuousWithinAt g (Ioi i) i :=
  (isBounded_le_nhds i).imp fun _ hk _ _ hfg hf ↦
    have h := eventuallyEq_of_mem hk hfg.symm
    hf.congr_of_eventuallyEq (nhdsWithin_le_nhds h) h.eq_of_nhds

/-- Almost every path of a process which has locally right-continuous paths is right-continuous. -/
theorem Locally.ae_isRightContinuous (hX : Locally (fun Y ↦ ∀ ω, IsRightContinuous (Y · ω)) 𝓕 X P) :
    ∀ᵐ ω ∂P, IsRightContinuous (X · ω) :=
  hX.ae exists_forall_eqOn_Iic_continuousWithinAt_Ioi

/-- On a complete filtration, a process has locally right-continuous paths iff almost all its
paths are right-continuous. -/
theorem locally_isRightContinuous_iff [𝓕.IsComplete P] :
    Locally (fun Y ↦ ∀ ω, IsRightContinuous (Y · ω)) 𝓕 X P ↔
      ∀ᵐ ω ∂P, IsRightContinuous (X · ω) :=
  locally_iff_ae exists_forall_eqOn_Iic_continuousWithinAt_Ioi fun _ ↦ continuousWithinAt_const

/-- On a complete filtration, a process has locally continuous paths iff almost all its paths are
continuous. -/
theorem locally_continuous_iff [𝓕.IsComplete P] :
    Locally (fun Y ↦ ∀ ω, Continuous (Y · ω)) 𝓕 X P ↔ ∀ᵐ ω ∂P, Continuous (X · ω) := by
  simp_rw [continuous_iff_continuousAt]
  exact locally_iff_ae (p := fun f i ↦ ContinuousAt f i)
    (fun i ↦ (isBounded_le_nhds i).imp fun _ hk _ _ hfg hf ↦
      hf.congr (eventuallyEq_of_mem hk hfg))
    fun _ ↦ continuousAt_const

/-- Almost every path of a process which has locally càdlàg paths is càdlàg. -/
theorem Locally.ae_isCadlag (hX : Locally (fun Y ↦ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) := by
  simp_rw [TauCeti.isCadlag_iff_forall] at hX ⊢
  exact hX.ae TauCeti.exists_forall_eqOn_Iic_continuousWithinAt_and_tendsto_nhdsLT

/-- On a complete filtration, a process has locally càdlàg paths iff almost all its paths are
càdlàg. -/
theorem locally_isCadlag_iff [𝓕.IsComplete P] :
    Locally (fun Y ↦ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P ↔ ∀ᵐ ω ∂P, IsCadlag (X · ω) := by
  simp_rw [TauCeti.isCadlag_iff_forall]
  exact locally_iff_ae
    TauCeti.exists_forall_eqOn_Iic_continuousWithinAt_and_tendsto_nhdsLT
    fun _ ↦ ⟨continuousWithinAt_const, _, tendsto_const_nhds⟩

/-- On a complete filtration, a process has locally the property that all paths are càdlàg iff it
has locally the property that almost all paths are càdlàg. -/
theorem locally_isCadlag_iff_locally_ae [𝓕.IsComplete P] :
    Locally (fun Y ↦ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P ↔
      Locally (fun Y ↦ ∀ᵐ ω ∂P, IsCadlag (Y · ω)) 𝓕 X P := by
  rw [locally_isCadlag_iff]
  simp_rw [TauCeti.isCadlag_iff_forall]
  exact (locally_ae_iff_ae
    TauCeti.exists_forall_eqOn_Iic_continuousWithinAt_and_tendsto_nhdsLT).symm

/-- For a complete filtration, let `X` locally have a property which implies adaptedness, and let
almost every path of `X` have a property `q`. Then there is an event of full measure in `𝓕 ⊥` on
which the paths of `X` have `q` and to which the restriction of `X` is adapted. -/
theorem Locally.exists_measurableSet_bot_stronglyAdapted_indicator
    [TopologicalSpace.PseudoMetrizableSpace E] [𝓕.IsComplete P] {p : (ι → Ω → E) → Prop}
    {q : (ι → E) → Prop} (hX : Locally p 𝓕 X P) (hp : ∀ Y, p Y → StronglyAdapted 𝓕 Y)
    (hq : ∀ᵐ ω ∂P, q (X · ω)) :
    ∃ G : Set Ω, MeasurableSet[𝓕 ⊥] G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ (∀ ω ∈ G, q (X · ω)) ∧
      StronglyAdapted 𝓕 fun t ↦ G.indicator (X t) := by
  obtain ⟨Z, hZ, hZX⟩ := hX.exists_stronglyAdapted_ae_eq hp
  -- `X` has `q` and equals its adapted version `Z` on an event `G` of the initial σ-algebra.
  let G : Set Ω := {ω | q (X · ω) ∧ ∀ t, Z t ω = X t ω}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := hq.and hZX
  have hG : MeasurableSet[𝓕 ⊥] G :=
    Filtration.IsComplete.measurableSet_of_ae_eq MeasurableSet.univ (eventuallyEqSet_univ.2 hGae)
  refine ⟨G, hG, hGae, fun _ hω ↦ hω.1, fun t ↦ ?_⟩
  have hXZ : G.indicator (X t) = G.indicator (Z t) := indicator_congr fun ω hω ↦ (hω.2 t).symm
  simpa only [hXZ] using (hZ t).indicator (𝓕.mono bot_le _ hG)

end Locality

end ProbabilityTheory

namespace MeasureTheory.Filtration

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderClosedTopology ι]
  {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [Zero E]

/-- The processes whose every path is right-continuous form a stable class. -/
theorem isStable_isRightContinuous (𝓕 : Filtration ι mΩ) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ ω, _root_.IsRightContinuous (X · ω) :=
  isStable_iff_stopIndicator.2 fun _ hX _ _ ω ↦ (hX ω).stopIndicator

/-- The processes whose every path is càdlàg form a stable class. -/
theorem isStable_isCadlag (𝓕 : Filtration ι mΩ) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ ω, IsCadlag (X · ω) :=
  isStable_forall_path continuous_const.isCadlag fun _ u _ hf ↦ hf.comp_min_const u

/-- The processes whose every path is continuous form a stable class. -/
theorem isStable_continuous (𝓕 : Filtration ι mΩ) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ ω, Continuous (X · ω) :=
  isStable_forall_path continuous_const fun _ _ _ hf ↦
    hf.comp (continuous_id.min continuous_const)

omit [TopologicalSpace ι] [OrderClosedTopology ι] in
/-- The processes which are almost surely bounded in norm at all times by a random variable `ξ` form
a stable class. No measurability of `ξ` is needed. -/
theorem isStable_ae_norm_le {E : Type*} [SeminormedAddGroup E] (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (ξ : Ω → ℝ) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ ξ ω :=
  isStable_iff_stopIndicator.2 fun _ hX _ _ ↦ hX.mono fun ω hω t ↦ by
    rw [stopIndicator_apply]
    split_ifs
    · exact hω _
    · exact norm_zero.trans_le ((norm_nonneg _).trans (hω t))

omit [TopologicalSpace ι] [OrderClosedTopology ι] in
/-- The processes which are almost surely bounded in norm at all times by some constant form a
stable class. -/
theorem isStable_exists_ae_norm_le {E : Type*} [SeminormedAddGroup E] (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ C :=
  fun X ⟨C, hC⟩ τ hτ ↦ ⟨C, 𝓕.isStable_ae_norm_le P (fun _ ↦ C) X hC τ hτ⟩

omit [TopologicalSpace ι] [OrderClosedTopology ι] in
/-- The processes whose jumps are almost surely bounded in norm by a random variable `ξ` form a
stable class. The jump at a time `t` is measured from the value at the immediate predecessor of `t`
if there is one. Otherwise it is measured from the left limit of the path if this limit exists, and
it is zero if not. No measurability of `ξ` is needed. -/
theorem isStable_ae_norm_jump_le {E : Type*} [NormedAddGroup E] (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (ξ : Ω → ℝ) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ ξ ω :=
  isStable_iff_stopIndicator.2 fun _ hX _ _ ↦ hX.mono fun ω hω t ↦ by
    rw [stopIndicator_sub_leftLimProcess]
    split_ifs
    · exact hω t
    · exact norm_zero.trans_le ((norm_nonneg _).trans (hω t))

/-- The processes whose almost every path is nondecreasing form a stable class. -/
theorem isStable_ae_monotone {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
    [Preorder E] [Zero E] (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ᵐ ω ∂P, Monotone (X · ω) :=
  isStable_iff_stopIndicator.2 fun _ hX _ _ ↦ hX.mono fun _ hω ↦ hω.stopIndicator

/-- The strongly predictable processes whose every path is càdlàg form a stable class. -/
theorem isStable_isStronglyPredictable_isCadlag (𝓕 : Filtration ι mΩ) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ IsStronglyPredictable 𝓕 X ∧ ∀ ω, IsCadlag (X · ω) :=
  IsStable.and (isStable_iff_stopIndicator.2 fun X hX τ hτ ↦ by
    rw [stopIndicator_eq_indicator']
    exact (hX.stoppedProcess hτ).indicator_of_bot (hτ.measurableSet_gt ⊥)) 𝓕.isStable_isCadlag

end MeasureTheory.Filtration

namespace ProbabilityTheory

open MeasureTheory

/-- For a process with càdlàg paths, localizing a property is equivalent to localizing it together
with the càdlàg property of all paths. -/
theorem locally_and_isCadlag_iff {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
    [TopologicalSpace E] [Zero E] {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}
    (hX : ∀ ω, IsCadlag (X · ω)) :
    Locally (fun Y ↦ p Y ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P ↔ Locally p 𝓕 X P :=
  𝓕.isStable_isCadlag.locally_and_iff_of_prop hX

end ProbabilityTheory
