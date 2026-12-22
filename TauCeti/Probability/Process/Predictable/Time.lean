/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.StrictPast
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Predictable times

A random time `τ : Ω → WithTop ι` is predictable (`MeasureTheory.IsPredictableTime`) if its
stochastic interval `[[τ, ∞[[ = {(t, ω) | τ ω ≤ t}` is a predictable set. The definition makes sense
on every linearly ordered time set with a least element and for every filtration, with no measure
and no regularity of the filtration. On `ℕ` it says that `{τ ≤ 0}` is known at time `0` and that
`{τ ≤ n + 1}` is known at time `n` (`MeasureTheory.isPredictableTime_nat_iff`).

Predictable times are stopping times. They contain the constants and are stable under finite minima
and maxima, countable suprema, and pasting along events known at the initial time. A predictable
time `τ` can also be restricted to any event of its strict past `𝓕_{τ−}`
(`MeasureTheory.IsPredictableTime.piecewise_top`). Comparisons with a predictable time are known
strictly earlier than for stopping times: if `σ` is predictable, then `{σ ≤ τ} ∈ 𝓕_{τ−}` for every
random time `τ`. Stochastic intervals which are closed on the left at a predictable time, or open on
the right at a predictable time, are predictable, and a stopping time is predictable if and only if
its graph is a predictable set (`MeasureTheory.isPredictableTime_iff_measurableSet_stochGraph`).

Predictable times are the random times at which the jumps of a martingale are centered given the
strict past, and they exhaust the jumps of predictable càdlàg processes.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982,
  Sections 4.10–4.12 and 5.1–5.5.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/LeftSigmaAlgebra.lean` by Rémy Degenne, for the comparison events, the
restrictions of a predictable time and the characterization by the graph. The definition of
`IsPredictableTime` follows file `BrownianMotion/StochasticIntegral/PredictableTime.lean` by Etienne
Marion; no code of that file was copied.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {ι Ω : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  {𝓕 : Filtration ι m} {σ τ : Ω → WithTop ι} {A : Set Ω}

/-- A random time `τ` is predictable if the stochastic interval `[[τ, ∞[[` is a predictable set. -/
def IsPredictableTime (𝓕 : Filtration ι m) (τ : Ω → WithTop ι) : Prop :=
  MeasurableSet[𝓕.predictable] (stochIco τ fun _ ↦ ⊤)

/-- A random time `τ` is predictable if and only if the set `{(t, ω) | τ ω ≤ t}` is predictable. -/
theorem isPredictableTime_iff :
    IsPredictableTime 𝓕 τ ↔ MeasurableSet[𝓕.predictable] {p : ι × Ω | τ p.2 ≤ p.1} := by
  rw [IsPredictableTime, stochIco_top_eq]

namespace IsPredictableTime

/-- The closed stochastic ray `{(t, ω) | τ ω ≤ t}` of a predictable time is predictable. -/
theorem measurableSet_predictable_le (hτ : IsPredictableTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ι × Ω | τ p.2 ≤ p.1} :=
  isPredictableTime_iff.1 hτ

/-- The strict lower ray `{(t, ω) | t < τ ω}` of a predictable time is predictable. -/
theorem measurableSet_predictable_gt (hτ : IsPredictableTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ι × Ω | (p.1 : WithTop ι) < τ p.2} := by
  simpa only [compl_ofPred, not_le] using hτ.measurableSet_predictable_le.compl

/-- A predictable time is a stopping time. -/
theorem isStoppingTime (hτ : IsPredictableTime 𝓕 τ) : IsStoppingTime 𝓕 τ :=
  fun t ↦ 𝓕.measurable_prodMk_predictable t hτ.measurableSet_predictable_le

/-! ### Operations on predictable times -/

/-- The constant least time is predictable. -/
@[simp]
theorem bot (𝓕 : Filtration ι m) : IsPredictableTime 𝓕 fun _ ↦ ⊥ := by
  simp [isPredictableTime_iff]

/-- The infinite time is predictable. -/
@[simp]
theorem top (𝓕 : Filtration ι m) : IsPredictableTime 𝓕 fun _ ↦ ⊤ := by
  simp [isPredictableTime_iff]

/-- Every constant time is predictable. -/
@[simp]
theorem const [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
    (𝓕 : Filtration ι m) (t : WithTop ι) : IsPredictableTime 𝓕 fun _ ↦ t := by
  cases t with
  | top => exact top 𝓕
  | coe t =>
    simp only [isPredictableTime_iff, WithTop.coe_le_coe]
    by_cases hbot : 𝓝[<] t = ⊥
    · rcases nhdsLT_eq_bot_iff.1 hbot with ht | ⟨s, hs⟩
      · simp [ht _]
      · -- If `t` covers `s`, then `[t, ∞) = (s, ∞)`.
        convert measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := s) .univ using 1
        ext p
        simpa using ⟨hs.lt.trans_le, hs.ge_of_gt⟩
    · -- Otherwise `[t, ∞)` is the intersection of the rays `(u n, ∞)` with `u n ↑ t`, `u n < t`.
      have : NeBot (𝓝[<] t) := ⟨hbot⟩
      obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[<] t)
      have he : {p : ι × Ω | t ≤ p.1} = ⋂ (n) (_ : u n < t), Ioi (u n) ×ˢ univ := by
        ext p
        simp only [mem_ofPred_eq, mem_iInter, mem_prod, mem_Ioi, mem_univ, and_true]
        refine ⟨fun h n hn ↦ hn.trans_le h, fun h ↦ le_of_not_gt fun hp ↦ ?_⟩
        obtain ⟨n, hn⟩ := (hu.eventually (Ioo_mem_nhdsLT hp)).exists
        exact (h n hn.2).not_gt hn.1
      rw [he]
      exact .iInter fun n ↦ .iInter fun _ ↦ measurableSet_predictable_Ioi_prod .univ

/-- The minimum of two predictable times is predictable. -/
theorem min (hσ : IsPredictableTime 𝓕 σ) (hτ : IsPredictableTime 𝓕 τ) :
    IsPredictableTime 𝓕 fun ω ↦ min (σ ω) (τ ω) := by
  simp only [isPredictableTime_iff, min_le_iff, ofPred_or]
  exact hσ.measurableSet_predictable_le.union hτ.measurableSet_predictable_le

/-- The maximum of two predictable times is predictable. -/
theorem max (hσ : IsPredictableTime 𝓕 σ) (hτ : IsPredictableTime 𝓕 τ) :
    IsPredictableTime 𝓕 fun ω ↦ max (σ ω) (τ ω) := by
  simp only [isPredictableTime_iff, max_le_iff, ofPred_and]
  exact hσ.measurableSet_predictable_le.inter hτ.measurableSet_predictable_le

/-- The infimum of a finite family of predictable times is predictable. -/
theorem finsetInf {κ : Type*} {s : Finset κ} {θ : κ → Ω → WithTop ι}
    (hθ : ∀ i ∈ s, IsPredictableTime 𝓕 (θ i)) :
    IsPredictableTime 𝓕 fun ω ↦ s.inf (θ · ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    simp only [Finset.inf_insert]
    exact (hθ i (Finset.mem_insert_self i s)).min
      (ih fun j hj ↦ hθ j (Finset.mem_insert_of_mem hj))

/-- The supremum of a finite family of predictable times is predictable. -/
theorem finsetSup {κ : Type*} {s : Finset κ} {θ : κ → Ω → WithTop ι}
    (hθ : ∀ i ∈ s, IsPredictableTime 𝓕 (θ i)) :
    IsPredictableTime 𝓕 fun ω ↦ s.sup (θ · ω) := by
  simp only [isPredictableTime_iff, Finset.sup_le_iff, ofPred_forall]
  exact .biInter s.countable_toSet fun i hi ↦ (hθ i hi).measurableSet_predictable_le

/-- The supremum of a countable family of predictable times is predictable. -/
theorem iSup {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] {𝓕 : Filtration ι m}
    {κ : Sort*} [Countable κ] {θ : κ → Ω → WithTop ι} (hθ : ∀ i, IsPredictableTime 𝓕 (θ i)) :
    IsPredictableTime 𝓕 fun ω ↦ ⨆ i, θ i ω := by
  simp only [isPredictableTime_iff, iSup_le_iff, ofPred_forall]
  exact .iInter fun i ↦ (hθ i).measurableSet_predictable_le

/-- Pasting two predictable times along an event known at the initial time gives a predictable
time. -/
theorem piecewise [DecidablePred (· ∈ A)] (hσ : IsPredictableTime 𝓕 σ)
    (hτ : IsPredictableTime 𝓕 τ) (hA : MeasurableSet[𝓕 ⊥] A) :
    IsPredictableTime 𝓕 (A.piecewise σ τ) := by
  rw [isPredictableTime_iff]
  convert (hσ.measurableSet_predictable_le.inter (measurableSet_predictable_univ_prod hA)).union
    (hτ.measurableSet_predictable_le.inter (measurableSet_predictable_univ_prod hA.compl)) using 1
  ext p
  by_cases hp : p.2 ∈ A <;> simp [hp]

/-- For an event `A` known at the initial time, the time equal to `⊥` on `A` and to `⊤` elsewhere
is predictable. -/
theorem bot_piecewise_top [DecidablePred (· ∈ A)] (hA : MeasurableSet[𝓕 ⊥] A) :
    IsPredictableTime 𝓕 (A.piecewise (fun _ ↦ ⊥) fun _ ↦ ⊤) :=
  (bot 𝓕).piecewise (top 𝓕) hA

/-! ### Restriction to events of the strict past -/

/-- For a predictable time `τ` and an event `A` of its strict past, the part of `[[τ, ∞[[` over `A`
is predictable. -/
theorem measurableSet_predictable_stochIco_inter (hτ : IsPredictableTime 𝓕 τ)
    (hA : MeasurableSet[𝓕.leftMeasurableSpace τ] A) :
    MeasurableSet[𝓕.predictable] (stochIco τ (fun _ ↦ ⊤) ∩ univ ×ˢ A) := by
  rw [stochIco_top_eq]
  let S : Set (ι × Ω) := {p | τ p.2 ≤ p.1}
  have hS : MeasurableSet[𝓕.predictable] S := hτ.measurableSet_predictable_le
  -- The events whose trace on `S` is predictable form a σ-algebra, which contains the generators
  -- of the strict past.
  have hle : 𝓕.leftMeasurableSpace τ ≤
      (𝓕.predictable.comap ((↑) : S → ι × Ω)).map (fun p ↦ p.val.2) := by
    refine Filtration.leftMeasurableSpace_le_iff.2
      ⟨fun B hB ↦ ⟨univ ×ˢ B, measurableSet_predictable_univ_prod hB, by ext; simp⟩,
        fun t B hB ↦ ⟨Ioi t ×ˢ (B ∩ {ω | t < τ ω}), measurableSet_predictable_Ioi_prod
          (hB.inter (hτ.isStoppingTime.measurableSet_gt t)), ?_⟩⟩
    ext ⟨p, hp⟩
    have h : (t : WithTop ι) < τ p.2 → t < p.1 := fun h ↦ WithTop.coe_lt_coe.1 (h.trans_le hp)
    simp only [mem_preimage, mem_prod, mem_Ioi, mem_inter_iff, mem_ofPred_eq]
    tauto
  obtain ⟨C, hC, hCA⟩ := hle A hA
  convert hS.inter hC using 1
  ext p
  refine and_congr_right fun hp ↦ ?_
  have h : (⟨p, hp⟩ : S) ∈ ((↑) : S → ι × Ω) ⁻¹' C ↔ p.2 ∈ A := by rw [hCA, mem_preimage]
  simpa using h.symm

/-- The restriction of a predictable time `τ` to an event `A` of its strict past, equal to `τ` on
`A` and to `⊤` elsewhere, is predictable. -/
theorem piecewise_top [DecidablePred (· ∈ A)] (hτ : IsPredictableTime 𝓕 τ)
    (hA : MeasurableSet[𝓕.leftMeasurableSpace τ] A) :
    IsPredictableTime 𝓕 (A.piecewise τ fun _ ↦ ⊤) := by
  rw [IsPredictableTime]
  convert hτ.measurableSet_predictable_stochIco_inter hA using 1
  ext p
  by_cases hp : p.2 ∈ A <;> simp [hp]

/-- For times `s < t` and an event `A` known at time `s`, the time equal to `t` on `A` and to `⊤`
elsewhere is predictable. -/
theorem const_piecewise_top [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
    [DecidablePred (· ∈ A)] {s : ι} {t : WithTop ι} (hst : s < t) (hA : MeasurableSet[𝓕 s] A) :
    IsPredictableTime 𝓕 (A.piecewise (fun _ ↦ t) fun _ ↦ ⊤) :=
  (const 𝓕 t).piecewise_top (Filtration.le_leftMeasurableSpace_const hst _ hA)

/-! ### Stochastic intervals and comparison events -/

/-- The stochastic interval `[[σ, τ[[` between two predictable times is predictable. -/
theorem measurableSet_predictable_stochIco (hσ : IsPredictableTime 𝓕 σ)
    (hτ : IsPredictableTime 𝓕 τ) : MeasurableSet[𝓕.predictable] (stochIco σ τ) := by
  rw [stochIco_eq_diff, stochIco_top_eq, stochIco_top_eq]
  exact hσ.measurableSet_predictable_le.diff hτ.measurableSet_predictable_le

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- The stochastic interval `[[σ, τ]]` from a predictable time to a stopping time is predictable. -/
theorem measurableSet_predictable_stochIcc (hσ : IsPredictableTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) : MeasurableSet[𝓕.predictable] (stochIcc σ τ) := by
  rw [stochIcc_eq_diff, stochIco_top_eq, stochIoo_top_eq]
  exact hσ.measurableSet_predictable_le.diff hτ.measurableSet_predictable_lt

/-- The graph of a predictable time is a predictable set. -/
theorem measurableSet_predictable_stochGraph (hτ : IsPredictableTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] (stochGraph τ) := by
  rw [stochGraph_eq_stochIcc]
  exact hτ.measurableSet_predictable_stochIcc hτ.isStoppingTime

/-- For a predictable time `σ` and any random time `τ`, the event `{σ ≤ τ}` belongs to the strict
past of `τ`. -/
theorem measurableSet_leftMeasurableSpace_le (hσ : IsPredictableTime 𝓕 σ) (τ : Ω → WithTop ι) :
    MeasurableSet[𝓕.leftMeasurableSpace τ] {ω | σ ω ≤ τ ω} := by
  have he : {ω | σ ω ≤ τ ω} =
      Prod.snd '' (stochGraph τ ∩ {p : ι × Ω | σ p.2 ≤ p.1}) ∪ τ ⁻¹' {⊤} := by
    rw [snd_image_stochGraph_inter]
    ext ω
    cases h : τ ω <;> simp [h]
  rw [he]
  exact (Filtration.measurableSet_leftMeasurableSpace_snd_image_stochGraph_inter
    hσ.measurableSet_predictable_le).union
      (𝓕.measurable_leftMeasurableSpace τ (measurableSet_singleton _))

/-- For a predictable time `σ` and any random time `τ`, the event `{σ = τ}` belongs to the strict
past of `τ`. -/
theorem measurableSet_leftMeasurableSpace_eq (hσ : IsPredictableTime 𝓕 σ) (τ : Ω → WithTop ι) :
    MeasurableSet[𝓕.leftMeasurableSpace τ] {ω | σ ω = τ ω} := by
  simp only [le_antisymm_iff, ofPred_and]
  exact (hσ.measurableSet_leftMeasurableSpace_le τ).inter
    (hσ.isStoppingTime.measurableSet_leftMeasurableSpace_ge τ)

/-- For a predictable time `τ` and any random time `σ`, the event `{σ < τ}` belongs to the strict
past of `σ`. -/
theorem measurableSet_leftMeasurableSpace_lt (hτ : IsPredictableTime 𝓕 τ) (σ : Ω → WithTop ι) :
    MeasurableSet[𝓕.leftMeasurableSpace σ] {ω | σ ω < τ ω} := by
  simpa only [compl_ofPred, not_le] using (hτ.measurableSet_leftMeasurableSpace_le σ).compl

/-- The restriction of a predictable time `σ` to the event `{σ < τ}`, for a predictable time `τ`,
is predictable. -/
theorem restrict_lt (hσ : IsPredictableTime 𝓕 σ) (hτ : IsPredictableTime 𝓕 τ) :
    IsPredictableTime 𝓕 fun ω ↦ if σ ω < τ ω then σ ω else ⊤ := by
  classical
  exact hσ.piecewise_top (hτ.measurableSet_leftMeasurableSpace_lt σ)

end IsPredictableTime

section SecondCountable

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- The stochastic interval `]]σ, τ[[` from a stopping time to a predictable time is predictable. -/
theorem IsStoppingTime.measurableSet_predictable_stochIoo (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsPredictableTime 𝓕 τ) : MeasurableSet[𝓕.predictable] (stochIoo σ τ) := by
  rw [stochIoo_eq_diff, stochIoo_top_eq, stochIco_top_eq]
  exact hσ.measurableSet_predictable_lt.diff hτ.measurableSet_predictable_le

/-- A stopping time is predictable if and only if its graph is a predictable set. -/
theorem isPredictableTime_iff_measurableSet_stochGraph (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableTime 𝓕 τ ↔ MeasurableSet[𝓕.predictable] (stochGraph τ) := by
  refine ⟨fun h ↦ h.measurableSet_predictable_stochGraph, fun h ↦ ?_⟩
  rw [isPredictableTime_iff]
  convert h.union hτ.measurableSet_predictable_lt using 1
  ext p
  simp [le_iff_eq_or_lt, eq_comm]

end SecondCountable

/-- On `ℕ`, a random time `τ` is predictable if and only if `{τ ≤ 0}` is known at time `0` and
`{τ ≤ n + 1}` is known at time `n` for every `n`. -/
theorem isPredictableTime_nat_iff {𝓕 : Filtration ℕ m} {τ : Ω → WithTop ℕ} :
    IsPredictableTime 𝓕 τ ↔
      MeasurableSet[𝓕 0] {ω | τ ω ≤ 0} ∧ ∀ n : ℕ, MeasurableSet[𝓕 n] {ω | τ ω ≤ n + 1} := by
  have hcast (n : ℕ) : (n + 1 : WithTop ℕ) = WithTop.some (n + 1) := by
    rw [← Nat.cast_withTop, Nat.cast_add_one]
  simp only [hcast, isPredictableTime_iff]
  refine ⟨fun h ↦ ⟨𝓕.measurable_prodMk_predictable 0 h, fun n ↦
    measurableSet_prodMk_add_one_of_predictable h n⟩, fun h ↦ ?_⟩
  have he : {p : ℕ × Ω | τ p.2 ≤ WithTop.some p.1} =
      {⊥} ×ˢ {ω | τ ω ≤ 0} ∪ ⋃ n : ℕ, {n + 1} ×ˢ {ω | τ ω ≤ WithTop.some (n + 1)} := by
    ext ⟨n, ω⟩
    cases n <;> simp
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod h.1).union
    (.iUnion fun n ↦ measurableSet_predictable_singleton_prod (h.2 n))

end MeasureTheory
