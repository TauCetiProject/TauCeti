/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Probability.Process.Debut
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.Order.Cadlag.ClosedRelation

/-!
# Indistinguishability of stochastic processes

Two stochastic processes on a separable topological index space taking values in a Hausdorff space
that are modifications of each other and have almost surely continuous sample paths are
indistinguishable. Neither finiteness of the measure nor measurability of the processes is needed.
The same holds for almost surely right-continuous paths on a second-countable linear order, which
may have gaps. Indistinguishable processes agree almost everywhere as functions of time and outcome,
for any measure on the time axis. A process whose paths almost surely have a given property, such as
continuity, is indistinguishable from a process all of whose paths have it.

Without continuity, let the filtration be right-continuous and let the trims of the s-finite measure
to its σ-algebras be complete. Then two progressive processes that agree almost surely at every
bounded stopping time are shown to be indistinguishable when one is trapped between values of the
other: almost surely `A s ≤ L t ≤ A t` for `s < t`. Along such a path, the times at which `A`
exceeds `L` by more than `ε > 0` have a least element if there are any, so the début of
`{A - L > ε}` is attained. It is a stopping time by the début theorem, which needs these conditions
on the filtration.

## Main results

* `TauCeti.indist_of_ae_continuous`: almost surely continuous modifications on a separable index
  space into a `T₂` space are indistinguishable.
* `TauCeti.indist_of_ae_isRightContinuous`: almost surely right-continuous modifications on a
  second-countable linear order into a `T₂` space are indistinguishable.
* `ProbabilityTheory.indist_iff_measure_snd_image_eq_zero`: two processes are indistinguishable if
  and only if the projection on the sample space of the set where they differ is a null set.
* `ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod`: indistinguishable processes agree
  `(μ × P)`-almost everywhere.
* `MeasureTheory.IsStronglyProgressive.indist_of_stoppedValue_ae_eq_of_mem_Icc`: for a
  right-continuous filtration with complete trims of an s-finite measure, progressive
  processes with `A s ≤ L t ≤ A t` for `s < t` which agree at bounded stopping times are
  indistinguishable.
* `TauCeti.exists_indist_forall_of_ae`: a process whose paths almost surely satisfy a property which
  is satisfied by some path is indistinguishable from a process all of whose paths satisfy it.

## Provenance

The strategy of `MeasureTheory.IsStronglyProgressive.indist_of_stoppedValue_ae_eq_of_mem_Icc` is
adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyer.lean` by Rémy Degenne, with code by Yongxi Lin,
Francesco Chotuck and Raphael Coelho, declaration
`limsup_predictableConvexStep_eq_predictablePartLim`.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace TauCeti

/-- Two modifications on a separable index space with almost surely continuous paths into a `T₂`
space are indistinguishable. Neither finiteness of `P` nor measurability of the processes is
needed. -/
theorem indist_of_ae_continuous {ι Ω E : Type*} [TopologicalSpace ι] [SeparableSpace ι]
    [TopologicalSpace E] [T2Space E] {_ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : ι → Ω → E} (hX : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hY : ∀ᵐ ω ∂P, Continuous (Y · ω)) (hXY : ∀ t, X t =ᵐ[P] Y t) :
    X ≡ᵐ[P] Y := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense ι
  have hD : ∀ᵐ ω ∂P, ∀ t ∈ D, X t ω = Y t ω := (ae_ball_iff hDc).2 fun t _ ↦ hXY t
  filter_upwards [hX, hY, hD] with ω hXω hYω hDω
  exact fun t ↦ congr_fun (Continuous.ext_on hDd hXω hYω hDω) t

/-- Two modifications with almost surely right-continuous paths into a `T₂` space, on a linear order
with a second-countable order topology, are indistinguishable. The index may have gaps or a last
element, and neither finiteness of `P` nor measurability of the processes is needed. -/
theorem indist_of_ae_isRightContinuous {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace E] [T2Space E]
    {_ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hY : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
    (hXY : ∀ t, X t =ᵐ[P] Y t) : X ≡ᵐ[P] Y := by
  -- Every time is a limit from the right, in the wide sense, of times in the countable set `D`.
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set ι)
  filter_upwards [hX, hY, (ae_ball_iff hDc).2 fun t _ ↦ hXY t] with ω hXω hYω hDω t
  -- The equality of the two paths is a closed relation, so it extends from `D` to all times.
  exact IsRightContinuous.mk_mem_of_isClosed (f := fun t ↦ (X t ω, Y t ω))
    (fun t ↦ (hXω t).prodMk (hYω t)) (fun t ↦ hD t (mem_univ t)) (R := {p | p.1.1 = p.1.2})
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun s hs _ _ _ ↦ hDω s hs) (le_refl t)

/-- If some path satisfies `p`, for instance a constant path when `p` is the continuity, then a
process whose paths almost surely satisfy `p` is indistinguishable from a process all of whose
paths satisfy `p`. -/
theorem exists_indist_forall_of_ae {ι Ω E : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {p : (ι → E) → Prop} (hp : ∃ f, p f) {X : ι → Ω → E} (hX : ∀ᵐ ω ∂P, p (X · ω)) :
    ∃ Y : ι → Ω → E, X ≡ᵐ[P] Y ∧ ∀ ω, p (Y · ω) := by
  classical
  obtain ⟨f, hf⟩ := hp
  refine ⟨fun t ω ↦ if p (X · ω) then X t ω else f t, ?_, fun ω ↦ ?_⟩
  · filter_upwards [hX] with ω hω t
    simp only [hω, ite_true]
  · by_cases hω : p (X · ω)
    · simp only [hω, ite_true]
    · simpa only [hω, ite_false] using hf

end TauCeti

/-- Two processes are indistinguishable if and only if the set of times and outcomes at which they
differ is evanescent: its projection on the sample space is a null set. -/
theorem ProbabilityTheory.indist_iff_measure_snd_image_eq_zero {ι Ω E : Type*}
    {_ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E} :
    X ≡ᵐ[P] Y ↔ P (Prod.snd '' {p : ι × Ω | X p.1 p.2 ≠ Y p.1 p.2}) = 0 := by
  have heq : Prod.snd '' {p : ι × Ω | X p.1 p.2 ≠ Y p.1 p.2} = {ω | ¬ ∀ t, X t ω = Y t ω} := by
    ext ω
    simp
  rw [heq]
  exact ae_iff

/-- Indistinguishable processes agree almost everywhere as functions of time and outcome, for any
measure on the time axis. -/
theorem ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod {ι Ω E : Type*}
    [MeasurableSpace ι] {_ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}
    (h : X ≡ᵐ[P] Y) (μ : Measure ι) :
    Function.uncurry X =ᵐ[μ.prod P] Function.uncurry Y :=
  (Measure.quasiMeasurePreserving_snd.ae h).mono fun p hp ↦ hp p.1

open Filter Set TauCeti in
/-- For a right-continuous filtration with complete trims, let `L` and `A` be progressive processes
such that almost surely `A s ≤ L t ≤ A t` whenever `s < t`. If `L` and `A` agree almost surely at
every bounded stopping time, then they are indistinguishable. In particular, `ℱ.IsComplete P`
supplies the required trim completeness. -/
theorem MeasureTheory.IsStronglyProgressive.indist_of_stoppedValue_ae_eq_of_mem_Icc {ι Ω : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] [(atTop : Filter ι).IsCountablyGenerated] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] [StandardBorelSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SFinite P] {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    {L A : ι → Ω → ℝ} (hL : IsStronglyProgressive ℱ L) (hA : IsStronglyProgressive ℱ A)
    (hLA : ∀ᵐ ω ∂P, ∀ s t, s < t → L t ω ∈ Icc (A s ω) (A t ω))
    (heq : ∀ (T : ι) (τ : Ω → WithTop ι), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ T) →
      stoppedValue L τ =ᵐ[P] stoppedValue A τ) : L ≡ᵐ[P] A := by
  -- The sets where `A` exceeds `L` by a fixed amount have débuts which are stopping times.
  let J (k : ℕ) : Set (ι × Ω) := {p | L p.1 p.2 + 1 / ((k : ℝ) + 1) < A p.1 p.2}
  have hJ (k : ℕ) : IsStoppingTime ℱ (debut (J k)) := by
    have hmeas {X : ι → Ω → ℝ} (hX : IsStronglyProgressive ℱ X) :
        Measurable[ℱ.progressive] (Function.uncurry X) :=
      ℱ.measurable_progressive_iff.2 hX.isProgressive
    exact (measurableSet_lt ((hmeas hL).add_const _) (hmeas hA)).isStoppingTime_debut P
  obtain ⟨T, -, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [hLA, heq ⊥ _ (isStoppingTime_const ℱ ⊥) fun _ ↦ le_rfl,
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun m ↦
      heq (T m) _ ((hJ k).min_const (T m)) fun _ ↦ min_le_right _ _] with ω hω hbot hstop t
  rcases eq_bot_or_bot_lt t with rfl | ht
  · simpa only [stoppedValue_const] using hbot
  refine le_antisymm (hω ⊥ t ht).2 (le_of_not_gt fun hlt ↦ ?_)
  -- Otherwise the section of some `J k` is nonempty. Its least element is the début, where `L = A`.
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  have hmono : Monotone (A · ω) :=
    monotone_iff_forall_lt.2 fun s t hst ↦ (hω s t hst).1.trans (hω s t hst).2
  have hne : {s | (s, ω) ∈ J k}.Nonempty := ⟨t, (lt_sub_iff_add_lt'.1 hk :)⟩
  obtain ⟨a, ha, hmin⟩ := hne.exists_isLeast_of_add_le
    (hmono.map_bddBelow (OrderBot.bddBelow _)) Nat.one_div_pos_of_nat
    fun s _ t ht hst ↦ (add_le_add_left (hω s t hst).1 _).trans (le_of_lt ht)
  have hdebut : debut (J k) ω = a := debut_eq_of_isLeast ⟨ha, hmin⟩
  obtain ⟨m, hm⟩ := (hT.eventually_ge_atTop a).exists
  have hmin' : min (debut (J k) ω) (T m) = a := by
    rw [hdebut, min_eq_left (WithTop.coe_le_coe.2 hm)]
  have hLa : L a ω = A a ω := by
    simpa only [stoppedValue_of_eq (τ := fun ω ↦ min (debut (J k) ω) (T m)) hmin'] using hstop k m
  have hJa : L a ω + 1 / ((k : ℝ) + 1) < A a ω := ha
  exact (lt_add_of_pos_right (A a ω) Nat.one_div_pos_of_nat).not_gt (hLa ▸ hJa)
