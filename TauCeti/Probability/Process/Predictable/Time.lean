/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Completion
public import TauCeti.Probability.Process.Predictable.StrictPast
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.OrderClosed

/-!
# Predictable times

A random time `τ : Ω → WithTop ι` is predictable (`MeasureTheory.IsPredictableTime`) if its
stochastic interval `[[τ, ∞[[ = {(t, ω) | τ ω ≤ t}` is a predictable set. The definition makes sense
on every preordered time set with a least element and for every filtration, with no measure and no
regularity of the filtration. On `ℕ` it says that `{τ ≤ 0}` is known at time `0` and that
`{τ ≤ n + 1}` is known at time `n` (`MeasureTheory.isPredictableTime_nat_iff`), so that the times
`min (τ - 1) n` are stopping times (`MeasureTheory.IsPredictableTime.isStoppingTime_min_sub_one`).

Predictable times are stopping times. They are stable under pasting along events known at the
initial time if the time set is partially ordered, under finite maxima if it is a join-semilattice,
and under finite minima if it is linearly ordered. On a linearly ordered time set, a predictable
time `τ` can also be restricted to any event of its strict past `𝓕_{τ−}`
(`MeasureTheory.IsPredictableTime.piecewise_top`). The other results need more of the time set:

* constants are predictable if the order topology is first countable. In a linear order without any
  topology, the constant time `t` is predictable if `t` covers some `s`;
* countable suprema of predictable times are predictable if the order is conditionally complete;
* if the time set is a directed partial order with a countable cofinal subset, comparisons with a
  predictable time are known strictly earlier than for stopping times: if `σ` is predictable, then
  `{σ ≤ τ} ∈ 𝓕_{τ−}` for every random time `τ`. On a linearly ordered time set whose order topology
  is second countable, `{σ = τ}` is also in `𝓕_{τ−}`;
* if the order topology is second countable, a stopping time is predictable if and only if its graph
  is a predictable set (`MeasureTheory.isPredictableTime_iff_measurableSet_stochGraph`).

Predictability of a time does not depend on the ambient σ-algebra of `Ω`
(`MeasureTheory.isPredictableTime_monoAmbient_iff`), and it is preserved when the filtration is
enlarged (`MeasureTheory.IsPredictableTime.mono_filtration`), in particular when the null sets are
adjoined to it (`MeasureTheory.IsPredictableTime.nullAugment`).

The following stochastic intervals are predictable: `[[σ, τ[[` for two predictable times and, if the
order topology is second countable, `[[σ, τ]]` for a predictable time `σ` and a stopping time `τ`,
and `]]σ, τ[[` for a stopping time `σ` and a predictable time `τ`. If time is a linear order with a
separable order-closed topology, for instance a second-countable order topology, the intervals
`[[σ, τ[[` between predictable times generate the predictable σ-algebra
(`MeasureTheory.Filtration.predictable_eq_generateFrom_stochIco`).

As an application, the jump of a càdlàg martingale at a predictable time is centered given the
strict past, under suitable boundedness or integrability assumptions. This is not proved here.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982,
  Sections 4.10–4.12 and 5.1–5.5.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/LeftSigmaAlgebra.lean` by Rémy Degenne, for the comparison events, the
restrictions of a predictable time and the characterization by the graph, and file
`BrownianMotion/GeneralTheory/SectionTheorem.lean` by Rémy Degenne, for the generation of the
predictable σ-algebra by stochastic intervals. The definition of
`IsPredictableTime` follows file `BrownianMotion/StochasticIntegral/PredictableTime.lean` by Etienne
Marion; no code of that file was copied.
-/

public section

open Filter Set TopologicalSpace

namespace MeasureTheory

variable {ι Ω : Type*} {m : MeasurableSpace Ω}

section Preorder

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}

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

/-- A random time which is predictable for a filtration is predictable for every larger
filtration. -/
theorem mono_filtration {𝓖 : Filtration ι m} (hτ : IsPredictableTime 𝓕 τ) (h : 𝓕 ≤ 𝓖) :
    IsPredictableTime 𝓖 τ :=
  Filtration.predictable_mono h _ hτ

/-- A predictable time is a stopping time. -/
theorem isStoppingTime (hτ : IsPredictableTime 𝓕 τ) : IsStoppingTime 𝓕 τ :=
  fun t ↦ 𝓕.measurable_prodMk_predictable t hτ.measurableSet_predictable_le

/-- The constant least time is predictable. -/
@[simp]
theorem bot (𝓕 : Filtration ι m) : IsPredictableTime 𝓕 fun _ ↦ ⊥ := by
  simp [isPredictableTime_iff]

/-- The infinite time is predictable. -/
@[simp]
theorem top (𝓕 : Filtration ι m) : IsPredictableTime 𝓕 fun _ ↦ ⊤ := by
  simp [isPredictableTime_iff]

end IsPredictableTime

/-- Enlarging the ambient measurable space does not change the predictable times. -/
@[simp]
theorem isPredictableTime_monoAmbient_iff {m' : MeasurableSpace Ω} (h : m ≤ m') :
    IsPredictableTime (𝓕.monoAmbient h) τ ↔ IsPredictableTime 𝓕 τ := by
  rw [isPredictableTime_iff, isPredictableTime_iff, Filtration.predictable_monoAmbient]

/-- A predictable time stays predictable when the null sets are adjoined to the filtration. -/
theorem IsPredictableTime.nullAugment (hτ : IsPredictableTime 𝓕 τ) (P : Measure Ω) :
    IsPredictableTime (𝓕.nullAugment P) τ :=
  ((isPredictableTime_monoAmbient_iff le_eventuallyMeasurableSpace).2 hτ).mono_filtration
    (𝓕.le_nullAugment P)

end Preorder

namespace IsPredictableTime

/-! ### Operations on predictable times -/

section PartialOrder

variable [PartialOrder ι] [OrderBot ι] {𝓕 : Filtration ι m} {σ τ : Ω → WithTop ι} {A : Set Ω}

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

/-- For a predictable time `σ` and any random time `τ`, the event `{σ ≤ τ}` belongs to the strict
past of `τ`. -/
theorem measurableSet_leftMeasurableSpace_le [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated] (hσ : IsPredictableTime 𝓕 σ) (τ : Ω → WithTop ι) :
    MeasurableSet[𝓕.leftMeasurableSpace τ] {ω | σ ω ≤ τ ω} := by
  have he : {ω | σ ω ≤ τ ω} =
      Prod.snd '' (stochGraph τ ∩ {p : ι × Ω | σ p.2 ≤ p.1}) ∪ {ω | τ ω = ⊤} := by
    rw [snd_image_stochGraph_inter]
    ext ω
    cases h : τ ω <;> simp [h]
  rw [he]
  exact (Filtration.measurableSet_leftMeasurableSpace_snd_image_stochGraph_inter
    hσ.measurableSet_predictable_le).union
      (𝓕.measurableSet_leftMeasurableSpace_eq_top τ)

end PartialOrder

section SemilatticeSup

variable [SemilatticeSup ι] [OrderBot ι] {𝓕 : Filtration ι m} {σ τ : Ω → WithTop ι}

/-- The maximum of two predictable times is predictable. -/
theorem max (hσ : IsPredictableTime 𝓕 σ) (hτ : IsPredictableTime 𝓕 τ) :
    IsPredictableTime 𝓕 fun ω ↦ σ ω ⊔ τ ω := by
  simp only [isPredictableTime_iff, sup_le_iff, ofPred_and]
  exact hσ.measurableSet_predictable_le.inter hτ.measurableSet_predictable_le

/-- The supremum of a finite family of predictable times is predictable. -/
theorem finsetSup {κ : Type*} {s : Finset κ} {θ : κ → Ω → WithTop ι}
    (hθ : ∀ i ∈ s, IsPredictableTime 𝓕 (θ i)) :
    IsPredictableTime 𝓕 fun ω ↦ s.sup (θ · ω) := by
  simp only [isPredictableTime_iff, Finset.sup_le_iff, ofPred_forall]
  exact .biInter s.countable_toSet fun i hi ↦ (hθ i hi).measurableSet_predictable_le

end SemilatticeSup

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι m} {σ τ : Ω → WithTop ι} {A : Set Ω}

/-- The strict lower ray `{(t, ω) | t < τ ω}` of a predictable time is predictable. -/
theorem measurableSet_predictable_gt (hτ : IsPredictableTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ι × Ω | (p.1 : WithTop ι) < τ p.2} := by
  simpa only [compl_ofPred, not_le] using hτ.measurableSet_predictable_le.compl

/-- If `t` covers `s`, the constant time `t` is predictable. No topology on the time set is
needed. -/
theorem const_of_covBy (𝓕 : Filtration ι m) {s t : ι} (hst : s ⋖ t) :
    IsPredictableTime 𝓕 fun _ ↦ (t : WithTop ι) := by
  rw [isPredictableTime_iff]
  convert measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := s) .univ using 1
  ext p
  simp [hst.Ioi_eq]

/-- If the order topology is first countable, every constant time is predictable. -/
@[simp]
theorem const [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
    (𝓕 : Filtration ι m) (t : WithTop ι) : IsPredictableTime 𝓕 fun _ ↦ t := by
  cases t with
  | top => exact top 𝓕
  | coe t =>
    rw [isPredictableTime_iff]
    -- The time coordinate is a stopping time for the constant filtration `𝓕.predictable`.
    have h : IsStoppingTime (Filtration.const ι 𝓕.predictable le_rfl)
        fun p : ι × Ω ↦ (p.1 : WithTop ι) := fun i ↦ by
      have he : {p : ι × Ω | (p.1 : WithTop ι) ≤ i} = Iic i ×ˢ univ := by ext; simp
      rw [he]
      exact measurableSet_predictable_Iic_prod i .univ
    exact h.measurableSet_ge t

/-- The minimum of two predictable times is predictable. -/
theorem min (hσ : IsPredictableTime 𝓕 σ) (hτ : IsPredictableTime 𝓕 τ) :
    IsPredictableTime 𝓕 fun ω ↦ min (σ ω) (τ ω) := by
  simp only [isPredictableTime_iff, min_le_iff, ofPred_or]
  exact hσ.measurableSet_predictable_le.union hτ.measurableSet_predictable_le

/-- The infimum of a finite family of predictable times is predictable. -/
theorem finsetInf {κ : Type*} {s : Finset κ} {θ : κ → Ω → WithTop ι}
    (hθ : ∀ i ∈ s, IsPredictableTime 𝓕 (θ i)) :
    IsPredictableTime 𝓕 fun ω ↦ s.inf (θ · ω) := by
  simpa only [← Finset.inf_apply] using
    Finset.inf_induction (top 𝓕) (fun _ h₁ _ h₂ ↦ h₁.min h₂) hθ

/-- The supremum of a countable family of predictable times is predictable. -/
theorem iSup {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] {𝓕 : Filtration ι m}
    {κ : Sort*} [Countable κ] {θ : κ → Ω → WithTop ι} (hθ : ∀ i, IsPredictableTime 𝓕 (θ i)) :
    IsPredictableTime 𝓕 fun ω ↦ ⨆ i, θ i ω := by
  simp only [isPredictableTime_iff, iSup_le_iff, ofPred_forall]
  exact .iInter fun i ↦ (hθ i).measurableSet_predictable_le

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
      (𝓕.predictable.comap ((↑) : S → ι × Ω)).map (Prod.snd ∘ ((↑) : S → ι × Ω)) := by
    refine Filtration.leftMeasurableSpace_le_iff.2 ⟨fun B hB ↦ ?_, fun t B hB ↦ ?_⟩
    · rw [MeasurableSpace.map_def, MeasurableSpace.measurableSet_comap]
      exact ⟨univ ×ˢ B, measurableSet_predictable_univ_prod hB, by ext; simp⟩
    · rw [MeasurableSpace.map_def, MeasurableSpace.measurableSet_comap]
      refine ⟨Ioi t ×ˢ (B ∩ {ω | t < τ ω}), measurableSet_predictable_Ioi_prod
        (hB.inter (hτ.isStoppingTime.measurableSet_gt t)), ?_⟩
      ext ⟨p, hp⟩
      have h : (t : WithTop ι) < τ p.2 → t < p.1 := fun h ↦ WithTop.coe_lt_coe.1 (h.trans_le hp)
      simp only [mem_preimage, mem_prod, mem_Ioi, mem_inter_iff, mem_ofPred_eq, Function.comp_apply]
      tauto
  have hA' := hle A hA
  rw [MeasurableSpace.map_def, preimage_comp] at hA'
  rw [univ_prod, ← Subtype.image_preimage_coe S]
  exact hS.subtype_image hA'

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

section CountableCofinality

variable [(atTop : Filter ι).IsCountablyGenerated]

/-- For a predictable time `τ` and any random time `σ`, the event `{σ < τ}` belongs to the strict
past of `σ`. -/
theorem measurableSet_leftMeasurableSpace_gt (hτ : IsPredictableTime 𝓕 τ) (σ : Ω → WithTop ι) :
    MeasurableSet[𝓕.leftMeasurableSpace σ] {ω | σ ω < τ ω} := by
  simpa only [compl_ofPred, not_le] using (hτ.measurableSet_leftMeasurableSpace_le σ).compl

/-- The restriction of a predictable time `σ` to the event `{σ < τ}`, for a predictable time `τ`,
is predictable. -/
theorem restrict_lt (hσ : IsPredictableTime 𝓕 σ) (hτ : IsPredictableTime 𝓕 τ) :
    IsPredictableTime 𝓕 fun ω ↦ if σ ω < τ ω then σ ω else ⊤ := by
  classical
  exact hσ.piecewise_top (hτ.measurableSet_leftMeasurableSpace_gt σ)

end CountableCofinality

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

/-- For a predictable time `σ` and any random time `τ`, the event `{σ = τ}` belongs to the strict
past of `τ`. -/
theorem measurableSet_leftMeasurableSpace_eq (hσ : IsPredictableTime 𝓕 σ) (τ : Ω → WithTop ι) :
    MeasurableSet[𝓕.leftMeasurableSpace τ] {ω | σ ω = τ ω} := by
  simp only [le_antisymm_iff, ofPred_and]
  exact (hσ.measurableSet_leftMeasurableSpace_le τ).inter
    (hσ.isStoppingTime.measurableSet_leftMeasurableSpace_ge τ)

/-- The strict pasts of two predictable times `σ` and `τ` have the same trace on the event
`{σ = τ}`. -/
theorem measurableSet_leftMeasurableSpace_inter_eq_iff (hσ : IsPredictableTime 𝓕 σ)
    (hτ : IsPredictableTime 𝓕 τ) (A : Set Ω) :
    MeasurableSet[𝓕.leftMeasurableSpace σ] (A ∩ {ω | σ ω = τ ω}) ↔
      MeasurableSet[𝓕.leftMeasurableSpace τ] (A ∩ {ω | σ ω = τ ω}) := by
  have h {σ τ : Ω → WithTop ι} (hσ : IsPredictableTime 𝓕 σ)
      (hA : MeasurableSet[𝓕.leftMeasurableSpace σ] (A ∩ {ω | σ ω = τ ω})) :
      MeasurableSet[𝓕.leftMeasurableSpace τ] (A ∩ {ω | σ ω = τ ω}) := by
    simpa only [inter_assoc, inter_self] using
      Filtration.measurableSet_leftMeasurableSpace_inter_eq hA
        (hσ.measurableSet_leftMeasurableSpace_eq τ)
  refine ⟨h hσ, fun hA ↦ ?_⟩
  simp only [eq_comm (a := σ _)] at hA ⊢
  exact h hτ hA

end IsPredictableTime

section SecondCountable

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι m} {σ τ : Ω → WithTop ι}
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

/-- If time is a linear order with a least element and a separable order-closed topology, the
predictable σ-algebra is generated by the stochastic intervals `[[σ, τ[[` between predictable
times. -/
theorem Filtration.predictable_eq_generateFrom_stochIco [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [SeparableSpace ι] (𝓕 : Filtration ι m) :
    𝓕.predictable = MeasurableSpace.generateFrom
      (image2 stochIco {σ | IsPredictableTime 𝓕 σ} {τ | IsPredictableTime 𝓕 τ}) := by
  classical
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  swap
  · rintro _ ⟨σ, hσ, τ, hτ, rfl⟩
    exact hσ.measurableSet_predictable_stochIco hτ
  let m' := MeasurableSpace.generateFrom
    (image2 stochIco {σ | IsPredictableTime 𝓕 σ} {τ | IsPredictableTime 𝓕 τ})
  have hray {τ : Ω → WithTop ι} (hτ : IsPredictableTime 𝓕 τ) :
      MeasurableSet[m'] (stochIco τ fun _ ↦ ⊤) :=
    MeasurableSpace.measurableSet_generateFrom (mem_image2_of_mem hτ (.top 𝓕))
  -- constant times are predictable: `(-∞, s)` is a countable union of rays `(-∞, b]`, `b < s`
  have hconst (s : ι) : IsPredictableTime 𝓕 fun _ ↦ (s : WithTop ι) := by
    obtain ⟨S, -, hSc, he⟩ :=
      TauCeti.exists_countable_Ioi_eq_biUnion_Ici (OrderDual.toDual s)
    rw [isPredictableTime_iff, ← MeasurableSet.compl_iff]
    convert MeasurableSet.biUnion hSc fun b _ ↦
      measurableSet_predictable_Iic_prod (ℱ := 𝓕) (A := univ) (OrderDual.ofDual b) .univ using 1
    ext p
    simpa [OrderDual.le_toDual] using Set.ext_iff.1 he (OrderDual.toDual p.1)
  -- the rays `(t, ∞) × A` with `A ∈ 𝓕 t` are countable unions of intervals `[[s_A, ∞[[`, `s > t`
  have hIoi (t : ι) (A : Set Ω) (hA : MeasurableSet[𝓕 t] A) : MeasurableSet[m'] (Ioi t ×ˢ A) := by
    obtain ⟨S, hSt, hSc, he⟩ := TauCeti.exists_countable_Ioi_eq_biUnion_Ici t
    simp_rw [he, iUnion_prod_const]
    refine MeasurableSet.biUnion hSc fun s hs ↦ ?_
    convert hray ((hconst s).piecewise_top
      (Filtration.le_leftMeasurableSpace_const (WithTop.coe_lt_coe.2 (hSt hs)) _ hA)) using 1
    ext p
    by_cases hp : p.2 ∈ A <;> simp [hp]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) hIoi
  have he : ({⊥} : Set ι) ×ˢ A =
      stochIco (A.piecewise (fun _ ↦ ⊥) fun _ ↦ ⊤) (fun _ ↦ ⊤) \ Ioi ⊥ ×ˢ univ := by
    ext p
    by_cases hp : p.2 ∈ A <;> simp [hp]
  rw [he]
  exact (hray (.bot_piecewise_top hA)).diff (hIoi ⊥ univ .univ)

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

/-- On `ℕ`, the times `min (τ - 1) n` are stopping times if `τ` is predictable. They announce `τ` by
`TauCeti.announces_min_sub_one`. -/
theorem IsPredictableTime.isStoppingTime_min_sub_one {𝓕 : Filtration ℕ m} {τ : Ω → WithTop ℕ}
    (hτ : IsPredictableTime 𝓕 τ) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ Min.min (τ ω - 1) (WithTop.some n) := fun i ↦ by
  rcases le_or_gt n i with hni | hin
  · simp [hni]
  · convert (isPredictableTime_nat_iff.1 hτ).2 i using 1
    ext ω
    cases h : τ ω with
    | top => simp [h, hin]
    | coe k => simp [h, hin.not_ge]

end MeasureTheory
