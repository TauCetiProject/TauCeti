/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.ConditionallyIID.StrongLaw
-- Non-public: the π-system criterion for weak convergence and the strong law of large numbers are
-- used only inside proofs.
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const

/-!
# The empirical measures of a conditionally i.i.d. process converge weakly

The conditional strong law gives, for each *fixed* measurable set, almost-sure convergence of the
empirical frequencies of a conditionally i.i.d. process to the mass the directing measure gives
that set. This file makes the limit a statement about the empirical measures themselves: almost
surely, `empiricalMeasure (X · ω) n → ν ω` in the topology of convergence in distribution on
`ProbabilityMeasure α`.

Weak convergence tests against all bounded continuous functions at once, so the null set has to be
chosen before the test function is seen, and the fixed-set statement cannot simply be quantified
afterwards — outside a countable family of sets that interchange is false (see
`ConditionallyIID/StrongLaw.lean`). What makes the upgrade go through is that a second-countable
topology has a countable test class: the finite intersections of a countable basis, on which
`ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae_forall` provides a single null set, and
from which `IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem` recovers weak convergence —
they form a π-system containing arbitrarily small neighbourhoods of every point.

The hypotheses on the state space are topological, not standard Borel: a second-countable
topology whose open sets are measurable is all the argument uses. In particular a Polish space
with its Borel σ-algebra qualifies.

For an i.i.d. sample the convergence *in probability* needs no countability. A neighbourhood of `μ`
in the weak topology restricts finitely many integrals of bounded continuous functions only, and
for each of them the law of large numbers applies.

## Main results

* `ConditionallyIIDWith.tendsto_empiricalMeasure_ae` — almost surely, the empirical measures
  converge weakly to the directing measure.
* `Filter.EventuallyEq.ae_empiricalMeasureOfFintype` — functions that agree `μ`-almost everywhere
  agree almost everywhere for the empirical measure of almost every sample from `μ`.
* `MeasureTheory.Integrable.tendsto_pi_norm_integral_empiricalMeasureOfFintype_sub` — the law of
  large numbers in probability for the integral of a function against the empirical measure.
* `tendsto_pi_empiricalMeasureOfFintype_preimage_nhds` — the i.i.d. case in probability: under
  the product law of `n + 1` copies of `μ`, the empirical measure lies in a given neighbourhood of
  `μ` with probability tending to one.

The de Finetti endpoint, where the directing measure of an *exchangeable* process has to be
produced first, is `deFinetti_empiricalMeasure` in `DeFinetti/EmpiricalMeasure.lean`.

## References

* O. Kallenberg, *Probabilistic Symmetries and Invariance Principles* (Springer, 2005), §1.1.

No material is adapted from `cameronfreer/exchangeability`, which does not treat empirical measures.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace

open scoped Topology

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [TopologicalSpace α]
  [SecondCountableTopology α] [OpensMeasurableSpace α]
  {μ : Measure Ω} {X : ℕ → Ω → α} {ν : Ω → ProbabilityMeasure α}

/-- **The empirical measures of a conditionally i.i.d. process converge weakly to its directing
measure, almost surely.** The convergence is in the topology of convergence in distribution on
`ProbabilityMeasure α`, and the null set is one and the same for every test function.

This is the measure-valued form of `ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae`, which
gives the same limit one measurable set at a time. It does not follow by interchanging the
quantifiers there, since no null set serves every measurable set at once; second countability is
what makes countably many instances suffice, through
`ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae_forall`. -/
theorem ConditionallyIIDWith.tendsto_empiricalMeasure_ae [IsFiniteMeasure μ]
    (h : ConditionallyIIDWith μ X ν) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => empiricalMeasure (fun i => X i ω) n) atTop (𝓝 (ν ω)) := by
  obtain ⟨B, hB⟩ := exists_seq_basis α
  set T : Finset ℕ → Set α := fun s => ⋂ i ∈ s, B i with hT
  have hBopen : ∀ i, IsOpen (B i) := fun i => hB.isOpen (Set.mem_range_self i)
  have hTmeas : ∀ s, MeasurableSet (T s) := fun s =>
    s.measurableSet_biInter fun i _ => (hBopen i).measurableSet
  -- The finite intersections of the basis sets are a countable π-system of measurable sets
  -- containing arbitrarily small neighbourhoods of every point.
  have hpi : IsPiSystem (Set.range T) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    exact ⟨s ∪ t, by
      simp only [hT, ← Finset.set_biInter_coe, Finset.coe_union, Set.biInter_union]⟩
  filter_upwards [h.tendsto_empiricalMeasure_apply_ae_forall (B := T) hTmeas] with ω hω
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ (fun u hu x hxu => ?_) ?_
  · rintro _ ⟨s, rfl⟩
    exact hTmeas s
  · obtain ⟨-, ⟨i, rfl⟩, hxi, hiu⟩ := hB.exists_subset_of_mem_open hxu hu
    exact ⟨T {i}, Set.mem_range_self _, by simpa [hT] using (hBopen i).mem_nhds hxi,
      by simpa [hT] using hiu⟩
  · rintro _ ⟨s, rfl⟩
    exact NNReal.tendsto_coe.1 <| by
      simpa only [← ProbabilityMeasure.measureReal_eq_coe_coeFn, measureReal_def] using hω s

omit [TopologicalSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α] in
/-- If two functions agree `μ`-almost everywhere, then they agree almost everywhere with respect to
the empirical measure of almost every sample `x`, provided that no coordinate of the sample charges
`μ`-null sets. This holds in particular for independent observations with law `μ`. -/
theorem _root_.Filter.EventuallyEq.ae_empiricalMeasureOfFintype {β κ : Type*} [Fintype κ]
    [Nonempty κ] {μ : Measure α} {f g : α → β} (h : f =ᵐ[μ] g) {P : Measure (κ → α)}
    (hP : ∀ i, Tendsto (fun x : κ → α => x i) (ae P) (ae μ)) :
    ∀ᵐ x ∂P, f =ᵐ[(empiricalMeasureOfFintype x : Measure α)] g := by
  have hdirac : ∀ᵐ y ∂μ, f =ᵐ[Measure.dirac y] g :=
    Measure.ae_ae_of_ae_bind Measure.measurable_dirac.aemeasurable (by rwa [Measure.bind_dirac])
  filter_upwards [ae_all_iff.2 fun i => (hP i).eventually hdirac] with x hx
  rw [empiricalMeasureOfFintype_toMeasure]
  exact ae_finsetSum_measure_iff.2 fun i _ => Measure.ae_smul_measure (hx i) _

omit [TopologicalSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α] in
/-- **Law of large numbers for integrals against empirical measures, in probability.** Under the
product law of `n + 1` independent copies of a probability measure `μ`, the integral of a
`μ`-integrable function `f` against the empirical measure of the sample differs from `∫ f dμ` by at
least `ε > 0` with probability tending to zero. -/
theorem _root_.MeasureTheory.Integrable.tendsto_pi_norm_integral_empiricalMeasureOfFintype_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → E} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin (n + 1) => μ)
      {x | ε ≤ ‖∫ y, f y ∂(empiricalMeasureOfFintype x : Measure α) - ∫ y, f y ∂μ‖})
      atTop (𝓝 0) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE, hε.not_ge]
  borelize E
  obtain ⟨g, hg, hfg⟩ := hf.1
  -- The means of `g` over the first `n + 1` coordinates of an infinite sample.
  set S : (n : ℕ) → (Fin (n + 1) → α) → E := fun n x => ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, g (x i)
  have hS (n : ℕ) : StronglyMeasurable (S n) := (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    hg.comp_measurable (measurable_pi_apply i)).const_smul _
  set P : Measure (ℕ → α) := Measure.infinitePi fun _ => μ
  have hmp (i : ℕ) : MeasurePreserving (fun ω : ℕ → α => ω i) P μ :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval _ i⟩
  have hres (n : ℕ) : MeasurePreserving (fun (ω : ℕ → α) (i : Fin (n + 1)) => ω i) P
      (Measure.pi fun _ => μ) := ⟨.of_eval fun i => measurable_pi_apply _, by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]⟩
  have hindep : ProbabilityTheory.iIndepFun (fun i (ω : ℕ → α) => g (ω i)) P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ => g) fun _ => hg.measurable
  have hmap (i : ℕ) : P.map (fun ω => g (ω i)) = μ.map g := by
    rw [← (hmp i).map_eq, Measure.map_map hg.measurable (hmp i).measurable, Function.comp_def]
  have hlln := ProbabilityTheory.strong_law_ae (fun i (ω : ℕ → α) => g (ω i))
    ((hmp 0).integrable_comp_of_integrable (hf.congr hfg)) (fun i j hij => hindep.indepFun hij)
    fun i => ⟨(hg.measurable.comp (hmp i).measurable).aemeasurable,
      (hg.measurable.comp (hmp 0).measurable).aemeasurable, by rw [hmap, hmap]⟩
  have hint : ∫ ω, g (ω 0) ∂P = ∫ y, f y ∂μ := by
    rw [integral_congr_ae hfg, ← (hmp 0).map_eq,
      integral_map (hmp 0).measurable.aemeasurable hg.aestronglyMeasurable]
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => S n fun i => ω i) atTop (𝓝 (∫ y, f y ∂μ)) := by
    filter_upwards [hlln] with ω hω
    rw [hint] at hω
    refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [S, Function.comp_apply, Fin.sum_univ_eq_sum_range fun i => g (ω i)]
  have hconv := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae (fun n =>
    ((hS n).comp_measurable (hres n).measurable).aestronglyMeasurable) hae) ε hε
  refine hconv.congr fun n => ?_
  -- Transfer to the finite product, and from `g` back to `f`.
  have hset : MeasurableSet {x | ε ≤ ‖S n x - ∫ y, f y ∂μ‖} :=
    measurableSet_le measurable_const ((hS n).sub stronglyMeasurable_const).norm.measurable
  refine ((hres n).measure_preimage hset.nullMeasurableSet).trans (measure_congr ?_)
  filter_upwards [hfg.ae_empiricalMeasureOfFintype fun i =>
    Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 1) => μ) (i := i)] with x hx
  rw [integral_congr_ae hx, integral_empiricalMeasureOfFintype hg, Fintype.card_fin]

omit [SecondCountableTopology α] in
/-- **Empirical measures of i.i.d. samples concentrate.** Under the product law of `n + 1`
independent copies of a probability measure `μ`, the empirical measure of the sample lies in a
given neighbourhood `U` of `μ` (for the topology of convergence in distribution) with probability
tending to one. No countability is needed, in contrast to the almost sure statement
`ConditionallyIIDWith.tendsto_empiricalMeasure_ae`. -/
theorem tendsto_pi_empiricalMeasureOfFintype_preimage_nhds (μ : ProbabilityMeasure α)
    {U : Set (ProbabilityMeasure α)} (hU : U ∈ 𝓝 μ) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin (n + 1) => (μ : Measure α))
      (empiricalMeasureOfFintype ⁻¹' U)) atTop (𝓝 1) := by
  let P : (n : ℕ) → Measure (Fin (n + 1) → α) := fun n => Measure.pi fun _ => (μ : Measure α)
  -- The sets of laws that the empirical measures avoid with probability tending to `0` have
  -- complements that form a filter; it converges to `μ` if all integrals of bounded continuous
  -- functions converge along it, and for one function this is the law of large numbers.
  let F : Filter (ProbabilityMeasure α) :=
    { sets := {V | Tendsto (fun n => P n (empiricalMeasureOfFintype ⁻¹' Vᶜ)) atTop (𝓝 0)}
      univ_sets := by simp
      sets_of_superset := fun hV hVW => tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hV (fun _ => zero_le) fun n => measure_mono
          (Set.preimage_mono (Set.compl_subset_compl.2 hVW))
      inter_sets := fun {V W} hV hW => by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hV.add hW) (fun _ => zero_le) fun n => ?_
        rw [Set.compl_inter, Set.preimage_union]
        exact measure_union_le _ _ }
  have hmem {V : Set (ProbabilityMeasure α)} :
      V ∈ F ↔ Tendsto (fun n => P n (empiricalMeasureOfFintype ⁻¹' Vᶜ)) atTop (𝓝 0) := Iff.rfl
  have hF : Tendsto id F (𝓝 μ) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f =>
    Metric.tendsto_nhds.2 fun ε hε => hmem.2 <| by
      simpa only [Set.compl_ofPred, not_lt, Set.preimage_ofPred_eq, id_eq, dist_eq_norm] using
        (f.integrable (μ : Measure α)).tendsto_pi_norm_integral_empiricalMeasureOfFintype_sub hε
  have hV := hmem.1 (hF hU)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ENNReal.Tendsto.sub tendsto_const_nhds hV (.inl ENNReal.one_ne_top))
    tendsto_const_nhds (fun n => ?_) fun n => prob_le_one
  rw [tsub_le_iff_right, ← measure_univ (μ := P n), ← Set.preimage_compl]
  exact measure_univ_le_add_compl _

end Probability

end TauCeti
