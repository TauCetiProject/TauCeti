/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Basic
public import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Data.Nat.Count

/-!
# Sampling a filtration

`MeasureTheory.Filtration.comp` composes a filtration with a monotone time map, preserving
sigma-finiteness relative to the filtration and completeness
(`MeasureTheory.Filtration.isComplete_comp`). Right continuity passes to the restriction to an
order-connected set of times (`MeasureTheory.Filtration.isRightContinuous_comp_subtypeVal`).
Sampling processes along the same map preserves adaptedness and strong adaptedness
(`MeasureTheory.Adapted.comp` and `MeasureTheory.StronglyAdapted.comp`).

This restricts filtrations and processes to deterministic grids or shifted indices, allowing
discrete-time martingale results to be applied to the sampled processes. Conversely, a stopping
time of the sampled filtration, read through the time map, is a stopping time of the original
filtration (`MeasureTheory.IsStoppingTime.map` for countable time sets,
`MeasureTheory.IsStoppingTime.map_of_secondCountableTopology` for linear orders with a
second-countable order topology), and stopping the sampled process at it gives the original process
stopped at the mapped time (`MeasureTheory.stoppedValue_comp_of_ne_top`).
In the other direction, the number of times of a finite grid which are strictly before a stopping
time is a stopping time of the sampled filtration (`MeasureTheory.IsStoppingTime.count_comp`).
Sampling at later times preserves stopping times (`MeasureTheory.IsStoppingTime.comp_of_le`).
For time `ℝ≥0`, sampling at the last time `⌊c t⌋₊ / c` of the grid of step `1 / c` gives a
filtration whose stopping times `τ` have their grid cell `⌊c τ⌋₊ = k` known at the start `k / c` of
the cell (`MeasureTheory.IsStoppingTime.measurableSet_natFloor_mul_eq`).
A filtration `F` indexed by `ℕ` read along `Int.toNat` is the filtration `F.compToNat` indexed
by `ℤ` (`MeasureTheory.Filtration.compToNat`); reading it back along the inclusion `ℕ → ℤ` recovers
`F` (`MeasureTheory.Filtration.compToNat_comp_natCast`) and its tail σ-algebra is `F 0`
(`MeasureTheory.Filtration.iInf_toNat`).
Sampling along a time map tending to infinity keeps the supremum of the filtration
(`MeasureTheory.Filtration.iSup_comp_of_tendsto_atTop`). When the trim is sigma-finite at one
time, sampling at or after that time gives a sigma-finite filtration
(`MeasureTheory.Filtration.sigmaFiniteFiltration_comp_of_le`). Scaling the measure by a finite
constant also preserves sigma-finiteness relative to a filtration.

## Provenance

`MeasureTheory.Filtration.isComplete_comp` and
`MeasureTheory.Filtration.isRightContinuous_comp_subtypeVal` are adapted from the two instances for
`Filtration.restrictIcc` in brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/DoobMeyerClassDL.lean` by Rémy Degenne.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.Filtration

variable {Ω ι κ : Type*} {m : MeasurableSpace Ω} [Preorder ι] [Preorder κ]

/-- Sample a filtration along a monotone time map. -/
def comp (ℱ : Filtration ι m) {τ : κ → ι} (hτ : Monotone τ) : Filtration κ m where
  seq n := ℱ (τ n)
  mono' _ _ h := ℱ.mono (hτ h)
  le' n := ℱ.le (τ n)

/-- The sampled filtration at an index is the original filtration at its sampling time. -/
@[simp]
theorem comp_apply (ℱ : Filtration ι m) {τ : κ → ι} (hτ : Monotone τ) (n : κ) :
    ℱ.comp hτ n = ℱ (τ n) := (rfl)

/-- Sampling preserves sigma-finiteness relative to a filtration. -/
instance {μ : Measure Ω} (ℱ : Filtration ι m) [SigmaFiniteFiltration μ ℱ]
    {τ : κ → ι} (hτ : Monotone τ) : SigmaFiniteFiltration μ (ℱ.comp hτ) where
  SigmaFinite n := by
    -- The trim depends on the inclusion proof; unfold sampling here rather than rewriting it.
    change SigmaFinite (μ.trim (ℱ.le (τ n)))
    infer_instance

/-- Scaling the measure by a finite constant preserves sigma-finiteness relative to a
filtration. -/
instance {μ : Measure Ω} (ℱ : Filtration ι m) [SigmaFiniteFiltration μ ℱ] (c : NNReal) :
    SigmaFiniteFiltration (c • μ) ℱ where
  SigmaFinite i := by
    rw [trim_smul]
    infer_instance

/-- If the trim at time `n` is sigma-finite, sampling at times at least `n` gives a sigma-finite
filtration. -/
theorem sigmaFiniteFiltration_comp_of_le {μ : Measure Ω} {ℱ : Filtration ι m}
    {g : κ → ι} (hg : Monotone g) {n : ι} (hn : ∀ i, n ≤ g i)
    [SigmaFinite (μ.trim (ℱ.le n))] : SigmaFiniteFiltration μ (ℱ.comp hg) where
  SigmaFinite i := by
    have hni : ℱ n ≤ ℱ.comp hg i := by
      simpa only [comp_apply] using ℱ.mono (hn i)
    exact sigmaFiniteTrim_mono ((ℱ.comp hg).le i) hni

/-- Sampling a filtration along a monotone time map that tends to infinity keeps its
supremum. -/
theorem iSup_comp_of_tendsto_atTop [(Filter.atTop : Filter κ).NeBot] (ℱ : Filtration ι m)
    {τ : κ → ι} (hτ : Monotone τ) (hτ_top : Filter.Tendsto τ Filter.atTop Filter.atTop) :
    ⨆ n, ℱ.comp hτ n = ⨆ i, ℱ i :=
  ℱ.mono'.iSup_comp_tendsto_atTop hτ_top

/-- Measurable events at a sampled index are those at its sampling time. -/
@[simp]
theorem measurableSet_comp_iff (ℱ : Filtration ι m) {τ : κ → ι} (hτ : Monotone τ)
    (n : κ) {s : Set Ω} : MeasurableSet[ℱ.comp hτ n] s ↔ MeasurableSet[ℱ (τ n)] s :=
  (Iff.rfl)

/-- Measurability at a sampled index is measurability at its sampling time. -/
@[simp]
theorem measurable_comp_iff {E : Type*} [MeasurableSpace E] (ℱ : Filtration ι m)
    {τ : κ → ι} (hτ : Monotone τ) (n : κ) {f : Ω → E} :
    Measurable[ℱ.comp hτ n] f ↔ Measurable[ℱ (τ n)] f := (Iff.rfl)

/-- Strong measurability at a sampled index is that at its sampling time. -/
@[simp]
theorem stronglyMeasurable_comp_iff {E : Type*} [TopologicalSpace E] (ℱ : Filtration ι m)
    {τ : κ → ι} (hτ : Monotone τ) (n : κ) {f : Ω → E} :
    StronglyMeasurable[ℱ.comp hτ n] f ↔ StronglyMeasurable[ℱ (τ n)] f := (Iff.rfl)

/-- Finite strong measurability for the restriction of a measure to the σ-algebra at a sampled index
is that for its restriction to the σ-algebra at the sampling time. -/
@[simp]
theorem finStronglyMeasurable_trim_comp_iff {E : Type*} [TopologicalSpace E] [Zero E]
    {μ : Measure Ω} (ℱ : Filtration ι m) {τ : κ → ι} (hτ : Monotone τ) (n : κ) {f : Ω → E} :
    FinStronglyMeasurable f (μ.trim ((ℱ.comp hτ).le n)) ↔
      FinStronglyMeasurable f (μ.trim (ℱ.le (τ n))) := (Iff.rfl)

/-- Sampling a complete filtration along a monotone time map gives a complete filtration. -/
instance isComplete_comp {μ : Measure Ω} (ℱ : Filtration ι m) [ℱ.IsComplete μ]
    {τ : κ → ι} (hτ : Monotone τ) : (ℱ.comp hτ).IsComplete μ :=
  ⟨fun _ hs k ↦ (measurableSet_comp_iff ℱ hτ k).2
    (IsComplete.measurableSet_of_null (𝓕 := ℱ) hs (τ k))⟩

/-- The restriction of a right-continuous filtration to an order-connected set of times is
right-continuous. -/
instance isRightContinuous_comp_subtypeVal {ι : Type*} [LinearOrder ι] (ℱ : Filtration ι m)
    [ℱ.IsRightContinuous] {s : Set ι} [s.OrdConnected] (hs : Monotone (Subtype.val : s → ι)) :
    (ℱ.comp hs).IsRightContinuous := by
  let := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  refine ⟨fun t ↦ ?_⟩
  by_cases hne : (𝓝[>] t).NeBot
  · -- some `u ∈ s` is after `t`, and `t` is not isolated on the right in `ι` either
    obtain ⟨u, hu⟩ : (Ioi t).Nonempty := hne.nonempty_of_mem self_mem_nhdsWithin
    have hne' : (𝓝[>] (t : ι)).NeBot :=
      (continuous_subtypeVal.continuousWithinAt.tendsto_nhdsWithin
        (s := Ioi t) (t := Ioi (t : ι)) fun _ h ↦ Subtype.coe_lt_coe.2 h).neBot
    have hrc : ℱ (t : ι) = ⨅ j > (t : ι), ℱ j :=
      (congrArg (· (t : ι)) (IsRightContinuous.eq (𝓕 := ℱ))).symm.trans
        (rightCont_eq_of_neBot_nhdsGT ℱ (t : ι))
    rw [rightCont_eq_of_neBot_nhdsGT, comp_apply, hrc]
    refine le_iInf₂ fun j hj ↦ ?_
    -- `min j u` is in `s`, after `t`
    have hmem : min j u ∈ s := Set.OrdConnected.out ‹_› t.property u.property
      ⟨le_min hj.le (Subtype.coe_le_coe.2 hu.le), min_le_right _ _⟩
    refine iInf₂_le_of_le ⟨min j u, hmem⟩ (Subtype.coe_lt_coe.1 (lt_min hj hu)) ?_
    exact (comp_apply ..).le.trans (ℱ.mono (min_le_left _ _))
  · rw [rightCont_eq_of_nhdsGT_eq_bot _ (not_neBot.1 hne)]

/-- Sampling at the identity leaves a filtration unchanged. -/
@[simp]
theorem comp_id (ℱ : Filtration ι m) : ℱ.comp (τ := id) monotone_id = ℱ := by
  ext n
  rfl

/-- Successive sampling is sampling along the composite time map. -/
@[simp]
theorem comp_comp {η : Type*} [Preorder η] (ℱ : Filtration ι m)
    {τ : κ → ι} (hτ : Monotone τ) {σ : η → κ} (hσ : Monotone σ) :
    (ℱ.comp hτ).comp hσ = ℱ.comp (hτ.comp hσ) := by
  ext n
  rfl

/-- Sampling preserves the order between filtrations. -/
theorem comp_mono {τ : κ → ι} (hτ : Monotone τ) :
    Monotone (fun ℱ : Filtration ι m ↦ ℱ.comp hτ) :=
  fun _ _ h n ↦ h (τ n)

/-- The filtration `j ↦ F j.toNat` indexed by `ℤ` read from a filtration `F` indexed by `ℕ`. It
is constant, equal to `F 0`, up to time `0`. -/
abbrev compToNat (F : Filtration ℕ m) : Filtration ℤ m :=
  F.comp fun _ _ h ↦ Int.toNat_le_toNat h

@[simp]
theorem compToNat_apply (F : Filtration ℕ m) (j : ℤ) : F.compToNat j = F j.toNat :=
  comp_apply _ _ _

/-- Reading `F.compToNat` back along the inclusion `ℕ → ℤ` recovers `F`. -/
@[simp]
theorem compToNat_comp_natCast (F : Filtration ℕ m) : F.compToNat.comp Nat.mono_cast = F := by
  refine Filtration.ext <| funext fun n ↦ ?_
  simp only [comp_apply, compToNat_apply, Int.toNat_natCast]

/-- The tail σ-algebra `⨅ j, F j.toNat` of `F.compToNat` is `F 0`. It is stated with the left-hand
side `⨅ j, F.compToNat j` already in simp normal form (`compToNat_apply`). -/
@[simp]
theorem iInf_toNat (F : Filtration ℕ m) : ⨅ j : ℤ, F j.toNat = F 0 :=
  le_antisymm (iInf_le_of_le 0 (by simp))
    (le_iInf fun j ↦ by simpa using F.mono (Nat.zero_le j.toNat))

/-- Reading a σ-finite filtration indexed by `ℕ` along `Int.toNat` keeps it σ-finite. -/
instance sigmaFiniteFiltration_compToNat {μ : Measure Ω} (F : Filtration ℕ m)
    [SigmaFiniteFiltration μ F] : SigmaFiniteFiltration μ F.compToNat :=
  instSigmaFiniteFiltrationComp F _

end MeasureTheory.Filtration

namespace MeasureTheory

variable {Ω ι κ : Type*} {m : MeasurableSpace Ω} [Preorder ι] [Preorder κ]
  {ℱ : Filtration ι m} {τ : κ → ι}

/-- Sampling an adapted process along a monotone map preserves adaptation. -/
theorem Adapted.comp {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {X : (i : ι) → Ω → E i} (hX : Adapted ℱ X) (hτ : Monotone τ) :
    Adapted (ℱ.comp hτ) (fun n ↦ X (τ n)) := by
  intro n
  simpa only [Filtration.measurable_comp_iff] using hX (τ n)

/-- Sampling a strongly adapted process preserves strong adaptation. -/
theorem StronglyAdapted.comp {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    {X : (i : ι) → Ω → E i} (hX : StronglyAdapted ℱ X) (hτ : Monotone τ) :
    StronglyAdapted (ℱ.comp hτ) (fun n ↦ X (τ n)) := by
  intro n
  simpa only [Filtration.stronglyMeasurable_comp_iff] using hX (τ n)

end MeasureTheory

open Set
open scoped NNReal

namespace MeasureTheory

variable {Ω ι κ : Type*} {m : MeasurableSpace Ω} [Preorder ι] [PartialOrder κ] [Countable κ]
  {ℱ : Filtration ι m} {τ : κ → ι}

omit [PartialOrder κ] [Countable κ] in
/-- A stopping time `σ` remains a stopping time when the filtration at each time `i` is
replaced by the filtration at a later time `g i`. -/
theorem IsStoppingTime.comp_of_le {g : ι → ι} {σ : Ω → WithTop ι}
    (hσ : IsStoppingTime ℱ σ) (hg : Monotone g) (hle : ∀ i, i ≤ g i) :
    IsStoppingTime (ℱ.comp hg) σ := fun i ↦
  (Filtration.measurableSet_comp_iff ℱ hg i).2 (ℱ.mono (hle i) _ (hσ i))

/-- A stopping time of a filtration sampled along a monotone map `τ` with countable domain,
read through `τ`, is a stopping time of the original filtration. -/
theorem IsStoppingTime.map (hτ : Monotone τ) {σ : Ω → WithTop κ}
    (hσ : IsStoppingTime (ℱ.comp hτ) σ) : IsStoppingTime ℱ (fun ω ↦ (σ ω).map τ) := by
  intro t
  have hset : {ω | (σ ω).map τ ≤ t} = ⋃ k ∈ {k : κ | τ k ≤ t}, {ω | σ ω = k} := by
    ext ω
    cases h : σ ω <;> simp [h]
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k hk ↦
    ℱ.mono hk _ (hσ.measurableSet_eq_of_countable k)

/-- A stopping time of a filtration sampled along a monotone map `τ` defined on a linear order with
a second-countable order topology, such as a real time axis, read through `τ`, is a stopping
time of the original filtration. For a countable domain see `IsStoppingTime.map`. -/
theorem IsStoppingTime.map_of_secondCountableTopology {κ : Type*} [LinearOrder κ]
    [TopologicalSpace κ] [OrderTopology κ] [SecondCountableTopology κ] {τ : κ → ι}
    (hτ : Monotone τ) {σ : Ω → WithTop κ}
    (hσ : IsStoppingTime (ℱ.comp hτ) σ) : IsStoppingTime ℱ (fun ω ↦ (σ ω).map τ) := by
  intro t
  -- The set of times `k` with `τ k ≤ t` has a countable cofinal subset `s`.
  obtain ⟨s, hst, hs, hcl⟩ := exists_countable_subset_mem_closure_inter_Ici {k | τ k ≤ t}
  have hset : {ω | (σ ω).map τ ≤ t} = ⋃ k ∈ s, {ω | σ ω ≤ k} := by
    ext ω
    cases h : σ ω with
    | top => simp [h]
    | coe k =>
      simp only [Set.mem_ofPred_eq, h, WithTop.map_coe, WithTop.coe_le_coe, Set.mem_iUnion,
        exists_prop]
      exact ⟨fun hk ↦ closure_nonempty_iff.1 ⟨_, hcl k hk⟩,
        fun ⟨k', hk', hle⟩ ↦ (hτ hle).trans (hst hk')⟩
  rw [hset]
  exact .biUnion hs fun k hk ↦ ℱ.mono (hst hk) _ (hσ k)

/-- For a monotone grid `g`, the number of indices `k < N` such that `g k` is strictly before a
stopping time `σ` is a stopping time of the filtration sampled along `g`. When `σ ≤ g N`, it is the
index of the first grid time at or after `σ`. -/
theorem IsStoppingTime.count_comp {ι : Type*} [LinearOrder ι] {ℱ : Filtration ι m} {g : ℕ → ι}
    (hg : Monotone g) {σ : Ω → WithTop ι} (hσ : IsStoppingTime ℱ σ) (N : ℕ) :
    IsStoppingTime (ℱ.comp hg)
      (fun ω ↦ (Nat.count (fun k ↦ (g k : WithTop ι) < σ ω) N : WithTop ℕ)) := by
  intro j
  have hiff (ω : Ω) : Nat.count (fun k ↦ (g k : WithTop ι) < σ ω) N ≤ j ↔
      (j < N → σ ω ≤ g j) := by
    have hp : Antitone fun k ↦ (g k : WithTop ι) < σ ω := fun _ _ hkl h ↦
      (WithTop.coe_le_coe.2 (hg hkl)).trans_lt h
    rw [← not_lt, Nat.lt_count_iff_of_antitone hp, not_and, not_lt]
  simp only [Nat.cast_withTop, WithTop.coe_le_coe, hiff, Filtration.measurableSet_comp_iff]
  by_cases hj : j < N
  · simpa [hj] using hσ (g j)
  · simp [hj]

omit [Preorder ι] [PartialOrder κ] [Countable κ] in
/-- Stopping a sampled process at a finite time is stopping the original process at the
mapped time. -/
theorem stoppedValue_comp_of_ne_top [Nonempty ι] [Nonempty κ] {β : Type*} {X : ι → Ω → β}
    {σ : Ω → WithTop κ} {ω : Ω} (hω : σ ω ≠ ⊤) :
    stoppedValue (fun k ↦ X (τ k)) σ ω = stoppedValue X (fun ω ↦ (σ ω).map τ) ω := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hω
  simp [stoppedValue, ← hk]

/-- **The grid cell of a stopping time.** For `c > 0`, let `τ` be a stopping time of the filtration
that at time `t` knows what `F` knows at the last time `⌊c t⌋₊ / c` of the grid of step `1 / c`.
Then the event that `τ` lies in the cell `[k / c, (k + 1) / c)` belongs to `F (k / c)`. For `c = 0`
this event is empty or the whole space. -/
theorem IsStoppingTime.measurableSet_natFloor_mul_eq {F : Filtration ℝ≥0 m} {c : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime (F.comp (TauCeti.monotone_natFloor_mul_div c))
      fun ω ↦ (τ ω : WithTop ℝ≥0)) (k : ℕ) :
    MeasurableSet[F (k / c)] {ω | ⌊c * τ ω⌋₊ = k} := by
  obtain rfl | hc := eq_zero_or_pos c
  · simp
  -- Before time `(j + 1) / c`, the sampled filtration only knows what `F` knows at time `j / c`.
  have hlt (j : ℕ) (hj : j ≤ k) : MeasurableSet[F (k / c)] {ω | c * τ ω < j + 1} := by
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have heq : {ω | c * τ ω < j + 1} = ⋃ s ∈ D ∩ {s | c * s < j + 1}, {ω | τ ω ≤ s} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
      constructor
      · intro h
        obtain ⟨s, hsD, hs⟩ := hD.exists_between ((lt_div_iff₀' hc).2 h)
        exact ⟨s, ⟨hsD, (lt_div_iff₀' hc).1 hs.2⟩, hs.1.le⟩
      · rintro ⟨s, ⟨-, hs⟩, hτs⟩
        exact (mul_le_mul_right hτs c).trans_lt hs
    rw [heq]
    refine MeasurableSet.biUnion (hDc.mono inter_subset_left) fun s hs ↦ ?_
    have hle : (⌊c * s⌋₊ : ℝ≥0) / c ≤ k / c := by
      have hsj : ⌊c * s⌋₊ < j + 1 := (Nat.floor_lt' j.succ_ne_zero).2 (by exact_mod_cast hs.2)
      gcongr
      exact (Nat.lt_succ_iff.1 hsj).trans hj
    simpa only [WithTop.coe_le_coe] using F.mono hle _ (hτ s)
  cases k with
  | zero => simpa [Nat.floor_eq_zero] using hlt 0 le_rfl
  | succ k =>
    convert! (hlt (k + 1) le_rfl).diff (hlt k k.le_succ) using 1
    ext ω
    simp [Nat.floor_eq_iff, and_comm]

end MeasureTheory
