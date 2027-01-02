/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.MeasurableSpace.Option
-- Non-public: measurability of the sections `ν.map (Prod.mk a)`, Weierstrass approximation,
-- integrability of continuous maps on compact spaces and integration against a kernel are used
-- inside proofs only.
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Count.Enumeration
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Measurability of measure-valued maps

This file supplies general-purpose measurability results for maps into the Giry measurable space
of measures, and for families of measures whose values on measurable sets are only almost everywhere
measurable.

## Main results

* `MeasureTheory.Measure.measurable_sum` — countable superposition is measurable for the
  evaluation sigma-algebra on measures.
* `MeasureTheory.Measure.measurable_restrict` — restricting a measure to a fixed measurable set is
  measurable for the evaluation sigma-algebra.
* `MeasureTheory.Measure.measurable_withDensity_left` — weighting a measure by a fixed measurable
  density is measurable in the measure.
* `MeasureTheory.Measure.measurable_comap` — pulling a measure back along a fixed measurable
  embedding is measurable in the measure.
* `MeasureTheory.Measure.measurableSet_setOf_forall_ne_top` — the measures finite on each set of
  a countable family of measurable sets form a measurable set.
* `MeasureTheory.Measure.exists_countable_ext_of_cover` and
  `MeasureTheory.Measure.measurableSet_eq_of_cover` — countably many evaluations determine
  measures finite on a countable cover and give a measurable equality event for measurable covers.
* `Measurable.measure_of_isPiSystem_of_iUnion` — measurability on a generating π-system
  suffices for measures finite on each set of a fixed countable cover by π-system sets,
  without finite total mass.
* `Measurable.measure_biUnion_of_countable` — the measure of the union of a random subfamily of a
  countable family of measurable sets is measurable, for measures which need not be s-finite.
* `MeasurableSet.aemeasurable_measure_prodMk_left` — for a family of measures `μ a` whose value on
  each measurable set is almost everywhere measurable and whose masses are almost everywhere finite,
  the measures of the sections `μ a (Prod.mk a ⁻¹' t)` of a measurable set `t` are almost everywhere
  measurable.
* `MeasureTheory.Measure.measurable_restrict_preimage_Iio` — restriction to a strict sublevel
  set of a measurable function is jointly measurable in the level and the measure.
* `TauCeti.MeasureTheory.measurable_sum_smul_dirac` — a countable mixture of Dirac measures at
  fixed atoms is measurable when each weight is measurable.
* `TauCeti.MeasureTheory.measurable_sum_dirac` — the counting measure of a countable tuple is
  measurable in the tuple, with repeated entries counted separately.
* `TauCeti.MeasureTheory.measurable_sum_elim_dirac` — the counting measure of the present entries
  of a countable optional tuple is measurable in the tuple.
* `TauCeti.MeasureTheory.measurable_probabilityMeasure_map` — pushing forward along a fixed
  measurable map is measurable on `ProbabilityMeasure`.
* `TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry` — pushing a fixed s-finite measure
  forward along a jointly measurable family of maps is measurable in the parameter.
* `TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry` — jointly varying a
  finite measure and the map that pushes it forward is measurable, with a probability-measure
  specialization.
* `MeasureTheory.StronglyMeasurable.integral_measure` — integrating a fixed strongly measurable
  function is strongly measurable in the measure, with the probability-measure specialization
  `MeasureTheory.StronglyMeasurable.integral_probabilityMeasure`.
* `TauCeti.MeasureTheory.measurable_integral_mul_eval` — the array of the second moments
  `∫ x, x i * x j ∂P` depends measurably on the law `P` of a random family;
* `MeasureTheory.StronglyMeasurable.setIntegral_measure` — integrating a fixed strongly
  measurable function over a fixed measurable set is strongly measurable along a measurable family
  of measures.
* `MeasureTheory.measurableSet_isLocallyFiniteMeasure` and
  `MeasureTheory.measurableSet_isFiniteMeasureOnCompacts` — local finiteness is a measurable
  condition on measures on a weakly locally compact, σ-compact space.
* `MeasureTheory.measurable_integral_continuousMap_Icc_of_measurable_integral_pow` — if the
  moments of a family of finite measures on `[l, u]` are measurable, so are all integrals of
  continuous functions (Weierstrass approximation).
* `MeasureTheory.measurable_measure_of_measurable_integral_boundedContinuousFunction` — a family
  of finite measures is Giry-measurable once the integrals of bounded continuous functions are
  measurable.
-/

public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace MeasureTheory.Measure

/-- Countable superposition is measurable for the evaluation sigma-algebra on measures. -/
@[fun_prop] theorem measurable_sum {ι X : Type*} [Countable ι] [MeasurableSpace X] :
    Measurable (Measure.sum : (ι → Measure X) → Measure X) := by
  refine measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.sum_apply _ hs]
  exact Measurable.tsum fun i => (measurable_coe hs).comp (measurable_pi_apply i)

/-- Restricting a measure to a fixed measurable set is measurable for the evaluation
sigma-algebra on measures. -/
@[fun_prop]
theorem measurable_restrict {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) :
    Measurable (fun μ : Measure X ↦ μ.restrict s) := by
  refine measurable_of_measurable_coe _ fun A hA ↦ ?_
  simpa only [restrict_apply hA] using measurable_coe (hA.inter hs)

/-- Weighting a measure by a fixed measurable density is measurable in the measure. This complements
`MeasureTheory.measurable_withDensity`, where the measure is fixed and the density varies. -/
@[fun_prop]
theorem measurable_withDensity_left {X : Type*} [MeasurableSpace X] {f : X → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun μ : Measure X ↦ μ.withDensity f := by
  refine measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  exact measurable_lintegral (hf.indicator hA)

/-- Pulling a measure back along a fixed measurable embedding is measurable in the measure. -/
@[fun_prop]
theorem measurable_comap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : MeasurableEmbedding f) : Measurable fun μ : Measure Y ↦ μ.comap f := by
  refine measurable_of_measurable_coe _ fun A hA ↦ ?_
  simpa only [hf.comap_apply] using measurable_coe (hf.measurableSet_image.2 hA)

/-- The measures of total mass `r` form a measurable set. -/
theorem measurableSet_mass_eq {X : Type*} [MeasurableSpace X] (r : ℝ≥0∞) :
    MeasurableSet {μ : Measure X | μ Set.univ = r} :=
  measurable_coe .univ (measurableSet_singleton _)

/-- The measures that are finite on each set of a countable family of measurable sets form a
measurable set of the Giry space `Measure X`. -/
theorem measurableSet_setOf_forall_ne_top {X : Type*} [MeasurableSpace X] {C : ℕ → Set X}
    (hC : ∀ n, MeasurableSet (C n)) : MeasurableSet {μ : Measure X | ∀ n, μ (C n) ≠ ∞} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun n ↦ measurable_coe (hC n) (measurableSet_singleton ∞).compl

open Set in
/-- On a countably generated space, testing a countable family of sets on each piece of a
countable cover determines any measure finite on those pieces. -/
theorem exists_countable_ext_of_cover {X ι : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [Countable ι] {s : ι → Set X}
    (hcover : ⋃ i, s i = univ) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ A ∈ C, MeasurableSet A) ∧
      ∀ μ ν : Measure X, (∀ i, μ (s i) ≠ ∞) →
        (∀ i, ∀ A ∈ C, μ (A ∩ s i) = ν (A ∩ s i)) → μ = ν := by
  obtain ⟨C, hcount, hpi, huniv, hgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have hC : ∀ A ∈ C, MeasurableSet A :=
    fun A hA ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  refine ⟨C, hcount, hC, fun μ ν hfin heq ↦ ?_⟩
  exact ext_of_generateFrom_of_cover hgen (countable_range s) hpi ((sUnion_range s).trans hcover)
    (forall_mem_range.2 hfin) (forall_mem_range.2 heq)
    (forall_mem_range.2 fun i ↦ by simpa using heq i univ huniv)

open Set in
/-- On a countably generated measurable space, the parameters at which two measurable families of
measures agree form a measurable set, if one of the families is finite on each piece of a countable
measurable cover. -/
theorem measurableSet_eq_of_cover {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [Countable ι] {M₁ M₂ : Ω → Measure X}
    (hM₁ : Measurable M₁) (hM₂ : Measurable M₂) {s : ι → Set X} (hs : ∀ i, MeasurableSet (s i))
    (hcover : ⋃ i, s i = univ) (hfin : ∀ ω i, M₁ ω (s i) ≠ ∞) :
    MeasurableSet {ω | M₁ ω = M₂ ω} := by
  obtain ⟨C, hcount, hC, hext⟩ := exists_countable_ext_of_cover hcover
  have heq : {ω | M₁ ω = M₂ ω} = ⋂ i, ⋂ A ∈ C, {ω | M₁ ω (A ∩ s i) = M₂ ω (A ∩ s i)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h i A _ ↦ by rw [h], hext _ _ (hfin ω)⟩
  rw [heq]
  exact .iInter fun i ↦ .biInter hcount fun A hA ↦ measurableSet_eq_fun
    ((measurable_coe ((hC A hA).inter (hs i))).comp hM₁)
    ((measurable_coe ((hC A hA).inter (hs i))).comp hM₂)

end MeasureTheory.Measure

namespace TauCeti

namespace MeasureTheory

/-- The vector of singleton masses is measurable in the measure. -/
theorem measurable_singleton_evals {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] :
    Measurable fun ξ : Measure ι => fun i => ξ {i} :=
  measurable_pi_iff.2 fun i => Measure.measurable_coe (measurableSet_singleton i)

/-- A countable mixture of Dirac measures at fixed atoms `g i` is measurable in the weights.

Evaluating on a measurable set turns the measure into the sum
`∑' i, f b i * 1_{g i ∈ s}`, and a `tsum` of measurable functions is measurable. The atoms are
indexed by a countable type of their own, so the ambient space `α` may be uncountable. -/
theorem measurable_sum_smul_dirac {β ι α : Type*} [MeasurableSpace β] [MeasurableSpace α]
    [Countable ι] {f : β → ι → ℝ≥0∞} {g : ι → α}
    (hf : ∀ i, Measurable fun b => f b i) :
    Measurable fun b => Measure.sum fun i => f b i • Measure.dirac (g i) := by
  refine Measure.measurable_measure.2 fun s hs => ?_
  simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  exact Measurable.tsum fun i => (hf i).mul_const _

/-- The counting measure of the present entries of a countable optional tuple is measurable in the
tuple; an absent entry `none` contributes the zero measure. -/
@[fun_prop]
theorem measurable_sum_elim_dirac {ι α : Type*} [Countable ι] [MeasurableSpace α] :
    Measurable fun x : ι → Option α => Measure.sum fun i => (x i).elim 0 Measure.dirac :=
  Measure.measurable_sum.comp <| Measurable.of_eval fun i =>
    (Option.measurable_elim _ Measure.measurable_dirac).comp (measurable_pi_apply i)

/-- The counting measure of a countable tuple is measurable in the tuple. Repeated entries
contribute separate Dirac occurrences. -/
@[fun_prop]
theorem measurable_sum_dirac {ι α : Type*} [Countable ι] [MeasurableSpace α] :
    Measurable fun x : ι → α => Measure.sum fun i => Measure.dirac (x i) :=
  Measure.measurable_sum.comp
    (Measurable.of_eval fun i => Measure.measurable_dirac.comp (measurable_pi_apply i))

section Enumeration

open Set

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {κ : Ω → ℕ∞} {X : Ω → ℕ → E}

/-- A measurable enumeration with measurable count defines a random counting measure. -/
@[fun_prop]
theorem measurable_sum_ite_dirac (hκ : Measurable κ) (hX : ∀ n, Measurable fun ω ↦ X ω n) :
    Measurable fun ω ↦
      Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0 := by
  refine Measure.measurable_sum.comp (Measurable.of_eval fun n ↦ ?_)
  exact Measurable.ite (hκ (MeasurableSet.of_discrete (s := Ioi (n : ℕ∞))))
    (Measure.measurable_dirac.comp (hX n)) measurable_const

/-- The count of an enumeration is measurable when the sum of the Dirac measures at the enumerated
points is a random measure, since the count is the total mass of that sum. -/
theorem measurable_count_of_measurable_sum_ite_dirac (h : Measurable fun ω ↦
    Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0) :
    Measurable κ := by
  have hκ : Measurable fun ω ↦ (κ ω : ℝ≥0∞) := by
    simpa only [Function.comp_def, TauCeti.sum_ite_dirac_apply_univ] using
      (Measure.measurable_coe .univ).comp h
  refine measurable_to_countable' fun k ↦ ?_
  simpa [preimage, ENat.toENNReal_inj] using hκ (measurableSet_singleton (k : ℝ≥0∞))

end Enumeration

/-- Pushing a probability measure forward along a fixed measurable map is measurable for the Giry
structure that `ProbabilityMeasure` inherits as a subtype of `Measure`. -/
theorem measurable_probabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) :
    Measurable fun P : ProbabilityMeasure α => P.map f :=
  ((Measure.measurable_map f hf).comp measurable_subtypeVal).subtype_mk

/-- Pushing a fixed s-finite measure forward along a jointly measurable family of maps `f a` is
measurable in the parameter `a`. -/
theorem measurable_map_of_measurable_uncurry {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {ν : Measure β} [SFinite ν] {f : α → β → γ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => ν.map (f a) := by
  -- `ν.map (f a)` is the pushforward along `uncurry f` of the section `ν.map (Prod.mk a)`.
  have hsec : (fun a => ν.map (f a)) = fun a => (ν.map (Prod.mk a)).map (Function.uncurry f) :=
    funext fun a => (Measure.map_map hf measurable_prodMk_left).symm
  rw [hsec]
  exact (Measure.measurable_map _ hf).comp Measurable.map_prodMk_left

/-- Pushing a finite measure forward along a jointly measurable family of maps is jointly
measurable in the measure and the parameter.

This complements `Measure.measurable_map`, where the map is fixed, and
`measurable_map_of_measurable_uncurry`, where the measure is fixed. -/
theorem measurable_map_finiteMeasure_of_measurable_uncurry
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : γ → α → β} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : FiniteMeasure α × γ => (p.1 : Measure α).map (f p.2) := by
  let diracFinite (c : γ) : FiniteMeasure γ := ⟨Measure.dirac c, inferInstance⟩
  have hdirac : Measurable diracFinite := Measure.measurable_dirac.subtype_mk
  have hprod : Measurable fun p : FiniteMeasure α × γ =>
      (Measure.dirac p.2).prod (p.1 : Measure α) :=
    FiniteMeasure.measurable_fun_prod.comp ((hdirac.comp measurable_snd).prodMk measurable_fst)
  -- `(δ_c ⊗ μ).map (uncurry f) = μ.map (f c)`.
  convert (Measure.measurable_map _ hf).comp hprod using 2 with p
  simp [Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left, Function.comp_def]

/-- The probability-measure specialization of
`measurable_map_finiteMeasure_of_measurable_uncurry`. -/
theorem measurable_probabilityMeasure_map_of_measurable_uncurry
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : γ → α → β} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ProbabilityMeasure α × γ => p.1.map (f p.2) := by
  have htoFinite : Measurable fun μ : ProbabilityMeasure α => μ.toFiniteMeasure :=
    measurable_subtypeVal.subtype_mk
  exact ((measurable_map_finiteMeasure_of_measurable_uncurry hf).comp
    (htoFinite.comp measurable_fst |>.prodMk measurable_snd)).subtype_mk

end MeasureTheory

end TauCeti

/-- Integrating a fixed strongly measurable function is strongly measurable in the measure, for
the evaluation sigma-algebra on measures. Where the function is not integrable the integral is
`0`, as in Mathlib. -/
@[fun_prop]
theorem MeasureTheory.StronglyMeasurable.integral_measure {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun μ : Measure α ↦ ∫ x, f x ∂μ :=
  hf.integral_kernel (κ := (⟨id, measurable_id⟩ : ProbabilityTheory.Kernel (Measure α) α))

/-- Integrating a fixed strongly measurable function is strongly measurable in the probability
measure. -/
@[fun_prop]
theorem MeasureTheory.StronglyMeasurable.integral_probabilityMeasure {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun P : ProbabilityMeasure α ↦ ∫ x, f x ∂(P : Measure α) :=
  hf.integral_measure.comp_measurable measurable_subtypeVal

/-- The array of the second moments `∫ x, x i * x j ∂P` of a law `P` on `ι → 𝕜` is a measurable
function of `P`. The index type `ι` is arbitrary. -/
theorem TauCeti.MeasureTheory.measurable_integral_mul_eval {ι 𝕜 : Type*} [RCLike 𝕜] :
    Measurable fun (P : ProbabilityMeasure (ι → 𝕜)) (p : ι × ι) ↦
      ∫ x, x p.1 * x p.2 ∂(P : Measure (ι → 𝕜)) :=
  Measurable.of_eval fun p ↦ (StronglyMeasurable.integral_probabilityMeasure
    (by fun_prop : Measurable fun x : ι → 𝕜 ↦ x p.1 * x p.2).stronglyMeasurable).measurable

/-- Integrating a fixed strongly measurable function over a fixed measurable set is strongly
measurable along a measurable family of measures, such as a random measure. -/
@[fun_prop]
theorem MeasureTheory.StronglyMeasurable.setIntegral_measure {Ω α E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}
    (hf : StronglyMeasurable f) {N : Ω → Measure α} (hN : Measurable N) {A : Set α}
    (hA : MeasurableSet A) :
    StronglyMeasurable fun ω ↦ ∫ x in A, f x ∂N ω :=
  hf.integral_measure.comp_measurable ((Measure.measurable_restrict hA).comp hN)

open Set

/-- For a measurable family of measures `μ a` and a random subset `s a` of a countable index type,
the `μ a`-measure of the union of the sets `B i` over `i ∈ s a` is measurable in `a`. The measures
need not be s-finite. -/
theorem Measurable.measure_biUnion_of_countable {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable ι] {μ : α → Measure β} (hμ : Measurable μ) {B : ι → Set β}
    (hB : ∀ i, MeasurableSet (B i)) {s : α → Set ι} (hs : ∀ i, MeasurableSet {a | i ∈ s a}) :
    Measurable fun a ↦ μ a (⋃ i ∈ s a, B i) := by
  classical
  -- The union is the directed union of its finite subunions, over finsets contained in `s a`.
  have heq a : μ a (⋃ i ∈ s a, B i) =
      ⨆ F : Finset ι, if ↑F ⊆ s a then μ a (⋃ i ∈ F, B i) else 0 := by
    have hU : ⋃ i ∈ s a, B i = ⋃ F ∈ {F : Finset ι | ↑F ⊆ s a}, ⋃ i ∈ F, B i := by
      refine subset_antisymm (iUnion₂_subset fun i hi ↦ ?_)
        (iUnion₂_subset fun F hF ↦ biUnion_subset_biUnion_left hF)
      exact subset_iUnion₂_of_subset {i} (by simpa using hi) (by simp)
    rw [hU, measure_biUnion_eq_iSup (to_countable _) fun F hF G hG ↦
      ⟨F ∪ G, by simpa using ⟨hF, hG⟩, biUnion_subset_biUnion_left (by simp),
        biUnion_subset_biUnion_left (by simp)⟩]
    simp only [mem_ofPred_eq, iSup_eq_if, bot_eq_zero]
  simp_rw [heq]
  refine .iSup fun F ↦ .ite ?_ ?_ measurable_const
  · simp only [subset_def, Finset.mem_coe, ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ hs i
  · exact (Measure.measurable_coe (F.measurableSet_biUnion fun i _ ↦ hB i)).comp hμ

/-- For a family of measures `μ` with `ν`-almost everywhere measurable values on measurable sets and
`ν`-almost everywhere finite total mass, the section measures `a ↦ μ a (Prod.mk a ⁻¹' t)` of a
measurable set `t ⊆ α × β` are `ν`-almost everywhere measurable. The proof adapts Mathlib's
`ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite`, the analogous result for a
measurable kernel all of whose slices are finite. -/
theorem MeasurableSet.aemeasurable_measure_prodMk_left {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : α → Measure β} {ν : Measure α} {t : Set (α × β)}
    (ht : MeasurableSet t)
    (hμ : ∀ s, MeasurableSet s → AEMeasurable (fun a ↦ μ a s) ν)
    (hμfin : ∀ᵐ a ∂ν, μ a univ ≠ ∞) :
    AEMeasurable (fun a ↦ μ a (Prod.mk a ⁻¹' t)) ν := by
  induction t, ht
    using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp [aemeasurable_const]
  | basic t ht =>
    simp only [mem_image2, mem_ofPred_eq] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    have heq : (fun a ↦ μ a (Prod.mk a ⁻¹' (t₁ ×ˢ t₂))) = t₁.indicator fun a ↦ μ a t₂ := by
      ext a
      by_cases ha : a ∈ t₁ <;> simp [ha]
    rw [heq]
    exact (hμ t₂ ht₂).indicator ht₁
  | compl t htm iht =>
    refine ((hμ univ .univ).sub iht).congr ?_
    filter_upwards [hμfin] with a ha
    rw [Pi.sub_apply, preimage_compl,
      measure_compl (measurable_prodMk_left htm) (measure_ne_top_of_subset (subset_univ _) ha)]
  | iUnion f hdisj hf_meas ih =>
    have heq (a : α) : μ a (Prod.mk a ⁻¹' ⋃ i, f i) = ∑' i, μ a (Prod.mk a ⁻¹' f i) := by
      rw [preimage_iUnion, measure_iUnion (hdisj.mono fun _ _ ↦ .preimage _)
        fun i ↦ measurable_prodMk_left (hf_meas i)]
    simp_rw [heq]
    exact AEMeasurable.tsum ih

namespace MeasureTheory.Measure

open TopologicalSpace

/-- For a measurable map `g : X → T`, the restriction of a measure `μ` to the strict sublevel
set `g ⁻¹' Iio t` is jointly measurable in `(t, μ)`, for the evaluation σ-algebra on measures.
The measures need not be s-finite. -/
theorem measurable_restrict_preimage_Iio {X : Type*} [MeasurableSpace X]
    {T : Type*} [TopologicalSpace T] [LinearOrder T] [OrderClosedTopology T] [DenselyOrdered T]
    [SeparableSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] {g : X → T}
    (hg : Measurable g) :
    Measurable fun p : T × Measure X ↦ p.2.restrict (g ⁻¹' Iio p.1) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense T
  have : Countable D := hDc.to_subtype
  refine measurable_of_measurable_coe _ fun S hS ↦ ?_
  -- The strict sublevel set at `t` is the union of those at the levels `q ∈ D` below `t`.
  have hU (t : T) : S ∩ g ⁻¹' Iio t = ⋃ q ∈ {q : D | (q : T) < t}, S ∩ g ⁻¹' Iio (q : T) := by
    rw [hD.Iio_eq_biUnion t, ← Subtype.image_preimage_val D (Iio t), Set.biUnion_image,
      Set.preimage_iUnion₂, Set.inter_iUnion₂]
    rfl
  have heq : (fun p : T × Measure X ↦ p.2.restrict (g ⁻¹' Iio p.1) S) =
      fun p ↦ p.2 (⋃ q ∈ {q : D | (q : T) < p.1}, S ∩ g ⁻¹' Iio (q : T)) :=
    funext fun p ↦ by rw [restrict_apply hS, hU]
  rw [heq]
  exact measurable_snd.measure_biUnion_of_countable (fun _ ↦ hS.inter (hg measurableSet_Iio))
    fun _ ↦ measurable_fst measurableSet_Ioi

end MeasureTheory.Measure

/-- Measurability on a generating π-system suffices for a family of measures finite on each set
of a fixed countable cover by sets of that π-system. The measures need not have finite total
mass. This extends `Measurable.measure_of_isPiSystem` by restricting to each covering set. -/
theorem Measurable.measure_of_isPiSystem_of_iUnion
    {α β : Type*} [MeasurableSpace α] [mβ : MeasurableSpace β]
    {μ : α → Measure β} {C : Set (Set β)} {B : ℕ → Set β}
    (hgen : mβ = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (hB : ∀ n, B n ∈ C) (hcover : ⋃ n, B n = univ)
    (hfinite : ∀ a n, μ a (B n) ≠ ∞)
    (hbasic : ∀ s ∈ C, Measurable fun a ↦ μ a s) : Measurable μ := by
  have hmeas (s : Set β) (hs : s ∈ C) : MeasurableSet s :=
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hrestrict (n : ℕ) : Measurable fun a ↦ (μ a).restrict (B n) := by
    have (a : α) : IsFiniteMeasure ((μ a).restrict (B n)) :=
      isFiniteMeasure_restrict.mpr (hfinite a n)
    refine Measurable.measure_of_isPiSystem hgen hpi (fun s hs ↦ ?_) ?_
    · simp_rw [Measure.restrict_apply (hmeas s hs)]
      rcases (s ∩ B n).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact hbasic _ (hpi s hs (B n) (hB n) h)
    · simpa using hbasic _ (hB n)
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  -- Split `s` along the disjointed cover, whose `n`-th piece lies in `B n`.
  have hd : ∀ n, MeasurableSet (disjointed B n) := .disjointed fun n ↦ hmeas _ (hB n)
  have heq (a : α) : μ a s = ∑' n, (μ a).restrict (B n) (disjointed B n ∩ s) := by
    calc μ a s = μ a (⋃ n, disjointed B n ∩ s) := by
          rw [← iUnion_inter, iUnion_disjointed, hcover, univ_inter]
      _ = ∑' n, μ a (disjointed B n ∩ s) :=
          measure_iUnion (fun _ _ h ↦ (disjoint_disjointed B h).mono inter_subset_left
            inter_subset_left) fun n ↦ (hd n).inter hs
      _ = _ := tsum_congr fun n ↦
          (Measure.restrict_eq_self _ (inter_subset_left.trans (disjointed_subset B n))).symm
  simp_rw [heq]
  exact Measurable.tsum fun n ↦ (Measure.measurable_coe ((hd n).inter hs)).comp (hrestrict n)

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]

/-- Local finiteness is a measurable condition in the evaluation sigma-algebra on measures. -/
theorem measurableSet_isLocallyFiniteMeasure :
    MeasurableSet {μ : Measure X | IsLocallyFiniteMeasure μ} := by
  let K := CompactExhaustion.choice X
  -- The compact sets of an exhaustion need not be measurable, but their interiors are.
  have h : {μ : Measure X | IsLocallyFiniteMeasure μ} = ⋂ n, {μ | μ (interior (K n)) < ∞} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun _ n ↦ (measure_mono interior_subset).trans_lt (K.isCompact n).measure_lt_top,
      fun h ↦ ⟨fun x ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    exact ⟨interior (K n), interior_mem_nhds.2 hn, h n⟩
  rw [h]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_lt (Measure.measurable_coe isOpen_interior.measurableSet) measurable_const

/-- Finiteness on compact sets is measurable in the evaluation sigma-algebra on measures. -/
theorem measurableSet_isFiniteMeasureOnCompacts :
    MeasurableSet {μ : Measure X | IsFiniteMeasureOnCompacts μ} := by
  -- In a weakly locally compact space, finiteness on compact sets is local finiteness.
  have h : {μ : Measure X | IsFiniteMeasureOnCompacts μ} = {μ | IsLocallyFiniteMeasure μ} :=
    Set.ext fun μ ↦ by
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  rw [h]
  exact measurableSet_isLocallyFiniteMeasure

end MeasureTheory

section Giry

open Filter
open scoped BoundedContinuousFunction NNReal

namespace MeasureTheory

/-- If the moments `a ↦ ∫ x, x ^ n ∂ν a` of a family of finite measures on `[l, u]` are
measurable, then so is `a ↦ ∫ x, g x ∂ν a` for every continuous `g`. -/
theorem measurable_integral_continuousMap_Icc_of_measurable_integral_pow {α : Type*} {l u : ℝ}
    [MeasurableSpace α] {ν : α → Measure ↥(Set.Icc l u)} [∀ a, IsFiniteMeasure (ν a)]
    (hmom : ∀ n : ℕ, Measurable fun a => ∫ x, ((x : ℝ)) ^ n ∂(ν a))
    (g : C(↥(Set.Icc l u), ℝ)) : Measurable fun a => ∫ x, g x ∂(ν a) := by
  have hpoly : ∀ p : Polynomial ℝ, Measurable fun a => ∫ x, p.eval ((x : ℝ)) ∂(ν a) := by
    intro p
    have hrw : (fun a => ∫ x, p.eval ((x : ℝ)) ∂(ν a))
        = fun a => ∑ i ∈ Finset.range (p.natDegree + 1),
            p.coeff i * ∫ x, ((x : ℝ)) ^ i ∂(ν a) := by
      funext a
      simp_rw [Polynomial.eval_eq_sum_range]
      rw [integral_finsetSum _ fun i _ =>
        Continuous.integrable_of_compactSpace
          (f := fun x : ↥(Set.Icc l u) => p.coeff i * ((x : ℝ)) ^ i) (by fun_prop)]
      simp_rw [integral_const_mul]
    rw [hrw]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hmom i)
  have happrox : ∀ n : ℕ, ∃ p : Polynomial ℝ,
      ‖p.toContinuousMapOn (Set.Icc l u) - g‖ < 1 / (n + 1) := fun n =>
    exists_polynomial_near_continuousMap l u g (1 / (n + 1)) (by positivity)
  choose q hq using happrox
  refine measurable_of_tendsto_metrizable
    (f := fun n a => ∫ x, (q n).eval ((x : ℝ)) ∂(ν a)) (fun n => hpoly (q n)) ?_
  rw [tendsto_pi_nhds]
  intro a
  have hconv : Tendsto (fun n => (q n).toContinuousMapOn (Set.Icc l u)) atTop (nhds g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hq n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ((TauCeti.continuous_integral_continuousMap (μ := ν a)).tendsto g).comp hconv

/-- A family of finite measures on a Borel space in which closed sets are approximated from above
by bounded continuous functions is measurable for the Giry σ-algebra as soon as
`a ↦ ∫ x, g x ∂ν a` is measurable for every bounded continuous `g`. -/
theorem measurable_measure_of_measurable_integral_boundedContinuousFunction {α X : Type*}
    [MeasurableSpace α] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {ν : α → Measure X} [∀ a, IsFiniteMeasure (ν a)]
    (hcont : ∀ g : X →ᵇ ℝ, Measurable fun a => ∫ x, g x ∂(ν a)) :
    Measurable ν := by
  -- Non-negative bounded continuous test functions, in `ℝ≥0∞` form.
  have hlint : ∀ g : X →ᵇ ℝ≥0, Measurable fun a => ∫⁻ x, (g x : ℝ≥0∞) ∂(ν a) := by
    intro g
    have hrw : (fun a => ∫⁻ x, (g x : ℝ≥0∞) ∂(ν a))
        = fun a => ENNReal.ofReal (∫ x, ((g x : ℝ)) ∂(ν a)) := by
      funext a
      rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral g (ν a),
        ENNReal.ofReal_toReal (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (ν a) g).ne]
    rw [hrw]
    exact ENNReal.measurable_ofReal.comp (hcont
      ⟨⟨fun x => (g x : ℝ), NNReal.continuous_coe.comp g.continuous⟩,
        g.map_bounded'.imp fun _ hC x y => by simpa [Real.dist_eq, NNReal.dist_eq] using hC x y⟩)
  -- Outer approximation of closed sets transfers measurability to closed sets.
  have hclosed : ∀ F : Set X, IsClosed F → Measurable fun a => ν a F := by
    intro F hF
    have hrw : (fun a => ν a F)
        = fun a => liminf (fun n => ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂(ν a)) atTop := by
      funext a
      exact (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (ν a)).liminf_eq.symm
    rw [hrw]
    exact Measurable.liminf fun n => hlint (hF.apprSeq n)
  -- The closed sets are a π-system generating the Borel σ-algebra.
  refine Measurable.measure_of_isPiSystem ?_ isPiSystem_isClosed
    (fun F hF => hclosed F hF) (hclosed _ isClosed_univ)
  rw [BorelSpace.measurable_eq (X := X), borel_eq_generateFrom_isClosed]

end MeasureTheory

end Giry
