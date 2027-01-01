/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Filtration.Progressive
public import TauCeti.Probability.Process.StochasticInterval
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Data.Finset.Max
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.Grid

/-!
# Progressive measurability of stochastic processes

A strongly adapted process on a second-countable linearly ordered time index with the order
topology and measurable open sets, having everywhere right-continuous paths into a pseudometrizable
space, is strongly progressive on its original filtration. No completeness or right continuity of
the filtration is required, and no separability is required on the state space. In particular, the
result applies to adapted càdlàg processes and permits use of the progressive stopped-evaluation
API. Restricting a strongly progressive process to an event measurable at every time also preserves
strong progressivity, and so does taking the pointwise upper limit of a sequence. The extended norm
of a strongly progressive process is progressive.

On each fixed horizon `T`, the times are rounded up to the finite grids of `TauCeti.exists_grids`,
which approximate every point of `Set.Iic T` from the right. These approximations are
measurable for the horizon's product sigma algebra; they need not be adapted at earlier times.
Almost-sure path regularity alone does not give the literal conclusion for a raw version.

For progressive processes, pathwise time-a.e. agreement lifts to product-a.e. agreement
under arbitrary s-finite time and sample measures.

For a stopping time `τ` and a progressive set `B`, the event that `τ` is finite and
`(τ ω, ω) ∈ B` is known at `τ`
(`MeasureTheory.IsStoppingTime.measurableSet_snd_stochGraph_inter_of_progressive`).

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §1.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

/-- Restricting a progressive process to an event measurable at every time preserves
progressivity. No topology on the time or state space is needed. -/
theorem MeasureTheory.IsProgressive.indicator
    {ι Ω E : Type*} [Preorder ι] {m : MeasurableSpace Ω}
    [MeasurableSpace ι] [MeasurableSpace E] [Zero E]
    {ℱ : Filtration ι m} {X : ι → Ω → E} {A : Set Ω}
    (hX : IsProgressive ℱ X) (hA : ∀ t, MeasurableSet[ℱ t] A) :
    IsProgressive ℱ (fun t ↦ A.indicator (X t)) :=
  fun T ↦ (hX T).indicator ((hA T).preimage measurable_snd)

/-- Restricting a strongly progressive process to an event measurable at every time preserves
strong progressivity. No topology on the time index is needed. -/
theorem MeasureTheory.IsStronglyProgressive.indicator
    {ι Ω E : Type*} [Preorder ι] {m : MeasurableSpace Ω}
    [MeasurableSpace ι] [TopologicalSpace E] [Zero E]
    {ℱ : Filtration ι m} {X : ι → Ω → E} {A : Set Ω}
    (hX : IsStronglyProgressive ℱ X) (hA : ∀ t, MeasurableSet[ℱ t] A) :
    IsStronglyProgressive ℱ (fun t ↦ A.indicator (X t)) :=
  fun T ↦ (hX T).indicator ((hA T).preimage measurable_snd)

/-- The pointwise upper limit of a sequence of strongly progressive processes is strongly
progressive. No topology on the time index is needed. -/
theorem MeasureTheory.IsStronglyProgressive.limsup
    {ι Ω E : Type*} [Preorder ι] {m : MeasurableSpace Ω} [MeasurableSpace ι]
    [ConditionallyCompleteLinearOrder E] [TopologicalSpace E] [OrderTopology E]
    [SecondCountableTopology E] {ℱ : Filtration ι m} {X : ℕ → ι → Ω → E}
    (hX : ∀ n, IsStronglyProgressive ℱ (X n)) :
    IsStronglyProgressive ℱ (fun t ω ↦ Filter.limsup (fun n ↦ X n t ω) atTop) := by
  borelize E
  exact fun T ↦ (Measurable.limsup fun n ↦ (hX n T).measurable).stronglyMeasurable

/-- The extended norm of a strongly progressive process is progressive. No topology on the time
index is needed. -/
theorem MeasureTheory.IsStronglyProgressive.isProgressive_eNorm
    {ι Ω E : Type*} [Preorder ι] {m : MeasurableSpace Ω}
    [MeasurableSpace ι] [TopologicalSpace E] [ContinuousENorm E]
    {ℱ : Filtration ι m} {X : ι → Ω → E} (hX : IsStronglyProgressive ℱ X) :
    IsProgressive ℱ (fun t ω ↦ ‖X t ω‖ₑ) :=
  fun T ↦ (hX T).eNorm

/-- The set of the pairs `(t, ω)` at which the norm of a strongly progressive process exceeds a
constant is progressive. -/
theorem MeasureTheory.IsStronglyProgressive.measurableSet_progressive_lt_norm
    {ι Ω E : Type*} [Preorder ι] {m : MeasurableSpace Ω}
    [MeasurableSpace ι] [SeminormedAddCommGroup E]
    {ℱ : Filtration ι m} {X : ι → Ω → E} (hX : IsStronglyProgressive ℱ X) (c : ℝ) :
    MeasurableSet[ℱ.progressive] {p : ι × Ω | c < ‖X p.1 p.2‖} :=
  hX.norm.isProgressive.measurableSet_progressive_preimage (measurableSet_Ioi (a := c))

/-- A strongly adapted process on a second-countable order-topological time index with measurable
open sets and everywhere right-continuous paths into a pseudometrizable space is strongly
progressive on its original filtration. The state space need not be separable. -/
theorem MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    {m : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
    {ℱ : Filtration ι m} {u : ι → Ω → E} (hu : StronglyAdapted ℱ u)
    (hc : ∀ ω, IsRightContinuous (fun t => u t ω)) : IsStronglyProgressive ℱ u := by
  intro T
  -- Stage 1: take finite grids `F n ⊆ Iic T`, and round the times up to `F n` by `φ n`.
  obtain ⟨F, -, hFT, hTF, hF⟩ := TauCeti.exists_grids T
  choose φ hφ hφF using fun n ↦ TauCeti.exists_monotone_isLeast (hTF n)
  have hφF' (n : ℕ) (t : Iic T) : IsLeast (↑(F n) ∩ Ici (t : ι)) (φ n t) := by
    simpa only [min_eq_left t.property] using hφF n t
  -- Stage 2: prove joint strong measurability of each sampled approximation on `Iic T × Ω`.
  let : MeasurableSpace Ω := ℱ T
  have hm (n : ℕ) : StronglyMeasurable (fun p : Iic T × Ω => u (φ n p.1) p.2) := by
    let : MeasurableSpace (F n) := ⊤
    have hs : StronglyMeasurable (Function.uncurry fun x : F n => u x.val) :=
      stronglyMeasurable_uncurry_of_countable fun x =>
        (hu x.val).mono (ℱ.mono (hFT n x.val x.property))
    have hφm : Measurable fun t : ι => (⟨φ n t, (hφF n t).1.1⟩ : F n) :=
      measurable_to_countable' fun x => by
        simpa only [preimage, mem_singleton_iff, Subtype.ext_iff] using
          (ordConnected_singleton.preimage_mono (hφ n)).measurableSet
    exact hs.comp_measurable
      ((hφm.comp (measurable_subtypeVal.comp measurable_fst)).prodMk measurable_snd)
  -- Stage 3: pass to the pointwise limit using right continuity of every path.
  refine stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ => ?_)
  exact (continuousWithinAt_Ioi_iff_Ici.mp (hc ω t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨TauCeti.tendsto_of_forall_isLeast (hF t t.property) (hφF' · t),
      .of_forall fun n => (hφF' n t).1.2⟩)

/-- An adapted process on a second-countable order-topological time index with measurable open
sets and everywhere right-continuous paths in a second-countable pseudometrizable Borel state
space is progressive, without usual-filtration assumptions. -/
theorem MeasureTheory.Adapted.isProgressive_of_isRightContinuous
    {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    {m : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ι m} {u : ι → Ω → E} (hu : Adapted ℱ u)
    (hc : ∀ ω, IsRightContinuous (fun t => u t ω)) : IsProgressive ℱ u :=
  ((stronglyAdapted_iff_adapted.mpr hu).isStronglyProgressive_of_isRightContinuous hc).isProgressive

/-- Progressive processes that agree time-a.e. on almost every path agree product-a.e.
for s-finite time and sample measures. Neither completeness nor usual conditions on the
filtration are needed. -/
theorem MeasureTheory.IsProgressive.ae_eq_prod_of_ae_eq
    {ι Ω E : Type*} [Preorder ι] [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated]
    [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    {m : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableEq E]
    {ℱ : Filtration ι m} {H K : ι → Ω → E}
    (hH : IsProgressive ℱ H) (hK : IsProgressive ℱ K)
    {μ : Measure ι} {P : Measure Ω} [SFinite μ] [SFinite P]
    (heq : ∀ᵐ ω ∂P, (fun t ↦ H t ω) =ᵐ[μ] (fun t ↦ K t ω)) :
    Function.uncurry H =ᵐ[μ.prod P] Function.uncurry K := by
  have hm := measurableSet_eq_fun hH.measurable hK.measurable
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr heq)

/-- For a progressive set `B` and a stopping time `τ`, the projection on `Ω` of the part of the
graph of `τ` in `B`, that is the event that `τ` is finite and `(τ ω, ω) ∈ B`, is known at `τ`. -/
theorem MeasureTheory.IsStoppingTime.measurableSet_snd_stochGraph_inter_of_progressive
    {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {m : MeasurableSpace Ω}
    {F : Filtration ι m} {τ : Ω → WithTop ι} (hτ : IsStoppingTime F τ) {B : Set (ι × Ω)}
    (hB : MeasurableSet[F.progressive] B) :
    MeasurableSet[hτ.measurableSpace] (Prod.snd '' (stochGraph τ ∩ B)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [B.eq_empty_of_isEmpty, inter_empty, image_empty]
    exact @MeasurableSet.empty _ hτ.measurableSpace
  | inr _ =>
    -- the event is where `τ` is finite and the stopped value of the indicator of `B` equals `1`
    have hX : IsStronglyProgressive F (Function.curry (B.indicator fun _ ↦ (1 : ℝ))) :=
      (F.measurable_progressive_iff.1 (measurable_const.indicator hB)).isStronglyProgressive
    have he : Prod.snd '' (stochGraph τ ∩ B) = {ω | τ ω < ⊤} ∩
        stoppedValue (Function.curry (B.indicator fun _ ↦ (1 : ℝ))) τ ⁻¹' {1} := by
      rw [snd_image_stochGraph_inter]
      ext ω
      cases h : τ ω with
      | top => simp [h]
      | coe t => simp [h, stoppedValue]
    rw [he]
    exact (hτ.measurable measurableSet_Iio).inter
      (measurable_stoppedValue hX hτ (measurableSet_singleton 1))

/-- A progressive subset of the graph of a stopping time is itself a stopping-time graph. -/
theorem MeasureTheory.IsStoppingTime.exists_stochGraph_eq_of_subset
    {ι Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace ι] [LinearOrder ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    {F : Filtration ι m} {A : Set (ι × Ω)} {τ : Ω → WithTop ι} (hτ : IsStoppingTime F τ)
    (hA : MeasurableSet[F.progressive] A) (hsub : A ⊆ stochGraph τ) :
    ∃ σ, IsStoppingTime F σ ∧ stochGraph σ = A := by
  classical
  have h := hτ.measurableSet_snd_stochGraph_inter_of_progressive hA
  refine ⟨_, hτ.piecewise_top h, ?_⟩
  rw [stochGraph_piecewise_top_snd_image_inter, inter_eq_self_of_subset_right hsub]
