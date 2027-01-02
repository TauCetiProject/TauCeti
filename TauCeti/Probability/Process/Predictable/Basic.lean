/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Order.Interval.Set.Prod
public import TauCeti.Order.LeftStep
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Algebra.Notation.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# Elementary predictable sets and predictability of strongly adapted processes

Strongly predictable processes are stable under the pointwise algebraic operations, under
continuous maps, under pointwise upper limits of sequences, and under multiplication by the
indicator of a predictable set, in particular of an event known at the initial time. A continuous
function vanishing at `0`, applied to the increments of a strongly predictable process from a time
`a` on and restricted to `(a, b]`, gives a strongly predictable process
(`MeasureTheory.IsStronglyPredictable.indicator_Ioc_comp_sub`). Moreover, processes constant in time
with a value known at the initial time are strongly predictable, and the value of a strongly
predictable process at a time `t` is known at time `t`. On a complete filtration, a strongly
predictable process whose paths almost surely have a property is
indistinguishable from a strongly predictable process all of whose paths have it, provided that some
path with the property is predictable as a deterministic process
(`MeasureTheory.IsStronglyPredictable.exists_indist_forall_of_ae`). The
sample coordinate is measurable from the predictable sigma-algebra to the initial one, and the
section of a predictable set at a time `t` is known at time `t`. Truncating
a strongly predictable process where its norm exceeds a level gives strongly predictable processes
that are bounded and converge pointwise to it, as needed to reduce statements to bounded
integrands.

The generators of the predictable sigma-algebra form a pi-system on any linearly ordered index
with a bottom element. Initial slices and bounded predictable rectangles form a semiring of sets,
the setting in which countably additive contents extend to measures, and they generate the
predictable sigma-algebra when the time index has a countable cofinal sequence.

Sampling a strongly adapted process at the left steps `Finset.leftStep s t` of a finite set of times
`s` gives a strongly predictable process. The sample at time `t ≠ ⊥` is taken at the last point of
`insert ⊥ s` strictly before `t`, and the sample at `⊥` is the value at `⊥`. If the paths of the
process are bounded on every `[⊥, t]`, then countably many such step processes are dominated by one
strongly predictable process with the same property. On any
second-countable linearly ordered time index with a bottom element, these step processes
approximate a strongly adapted process whose paths are left-continuous and take the same value at
`s` and `t` whenever `t` covers `s`, so that such a process is strongly predictable if its values
are in a pseudometrizable space. The condition on covering times is void on a densely ordered index
such as `ℝ≥0`, where left-continuous strongly adapted processes, and in particular continuous ones,
are strongly predictable. This supplies predictability of continuous asset processes and hence of
Borel functions of time and those assets.

If the filtration carries almost surely no information before a random time `τ`, a predictable set
coincides almost surely, on the event `{⊥ < τ}`, with a deterministic set of times up to and
including `τ` (`MeasureTheory.Filtration.exists_ae_prodMk_mem_iff_of_measurableSet_predictable`).

Predictable sets are measurable in the ambient time-product sigma-algebra. A sample-space
map measurable at each time induces a measurable map of predictable sigma-algebras.

A strongly adapted process with values in a completely metrizable space, whose paths satisfy these
conditions almost surely, has a predictable indistinguishable version, even when the filtration is
neither complete nor right-continuous. More generally, a modification of a strongly adapted process
which need not be adapted itself, but whose paths satisfy these conditions almost surely, is
indistinguishable from a predictable process
(`MeasureTheory.StronglyAdapted.exists_isStronglyPredictable_indist_of_forall_ae_eq_of_covBy`).
This does not assert literal predictability of the original
process or everywhere left continuity of the selected version.

The time projection is measurable for the predictable sigma-algebra, so deterministic Borel
time dependence can be combined with predictable processes. A predictably measurable function
remains strongly predictable when extended by zero outside a measurable set of times. The map
`((t, ω), s) ↦ (min s t, ω)` is measurable for the predictable sigma-algebras, so a predictable
process can be stopped at a second time variable.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Chapter 1, for predictable versions of adapted continuous processes.

## Provenance

`MeasureTheory.StronglyAdapted.isStronglyPredictable_comp_leftStep`, with its induction on the
largest sampling time, and the approximation by left steps in
`MeasureTheory.StronglyAdapted.isStronglyPredictable_of_isLeftContinuous_of_covBy` are adapted from
`StronglyAdapted.isStronglyPredictable_comp_leftStep` and
`StronglyAdapted.isStronglyPredictable_of_leftContinuous` in the file
`BrownianMotion/StochasticIntegral/Predictable.lean` of the
[brownian-motion](https://github.com/RemyDegenne/brownian-motion) project, by Kexing Ying,
Greg Neustroev and Shehzad Hathi, at commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`.

The statement of `MeasureTheory.StronglyAdapted.exists_isStronglyPredictable_norm_comp_leftStep_le`
is that of the declaration of the same name in the file `BrownianMotion/Ito/RiemannSum.lean` of the
same project, by Rémy Degenne, at the same commit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TopologicalSpace
open scoped Topology

/-- A height strongly measurable for the filtration at the left endpoint `s`, extended by zero
outside `(s, t]`, is strongly predictable. -/
theorem MeasureTheory.Filtration.stronglyMeasurable_indicator_Ioc_predictable
    {ι Ω E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace E] [Zero E] (ℱ : Filtration ι m) (s t : ι) {a : Ω → E}
    (ha : StronglyMeasurable[ℱ s] a) :
    StronglyMeasurable[ℱ.predictable]
      (fun p : ι × Ω ↦ (Ioc s t).indicator (fun _ ↦ a p.2) p.1) :=
  ha.indicator_prod (fun _ hA ↦ measurableSet_predictable_Ioc_prod s t hA)

/-- A height strongly measurable for the filtration at `s`, extended by zero outside `(s, ∞)`, is
strongly predictable. -/
theorem MeasureTheory.Filtration.stronglyMeasurable_indicator_Ioi_predictable
    {ι Ω E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace E] [Zero E] (ℱ : Filtration ι m) (s : ι) {a : Ω → E}
    (ha : StronglyMeasurable[ℱ s] a) :
    StronglyMeasurable[ℱ.predictable]
      (fun p : ι × Ω ↦ (Ioi s).indicator (fun _ ↦ a p.2) p.1) :=
  ha.indicator_prod (fun _ hA ↦ measurableSet_predictable_Ioi_prod hA)

/-- The process `1_(s, t](r) a(ω)` is strongly predictable when `a` is strongly measurable for the
filtration at the left endpoint `s`. -/
theorem MeasureTheory.isStronglyPredictable_indicator_Ioc_mul
    {ι Ω E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace E] [MulZeroOneClass E] {ℱ : Filtration ι m} {s : ι} {a : Ω → E}
    (ha : StronglyMeasurable[ℱ s] a) (t : ι) :
    IsStronglyPredictable ℱ fun r ω ↦ (Ioc s t).indicator 1 r * a ω := by
  rw [IsStronglyPredictable]
  convert ℱ.stronglyMeasurable_indicator_Ioc_predictable s t ha using 1
  ext ⟨r, ω⟩
  by_cases hr : r ∈ Ioc s t <;> simp [hr]

section Arithmetic

variable {ι Ω E : Type*} {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι]
  [TopologicalSpace E] {ℱ : Filtration ι m} {H K : ι → Ω → E}

/-- The sum of two strongly predictable processes is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.add [Add E] [ContinuousAdd E]
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω + K t ω) := by
  -- Uncurrying respects pointwise addition; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact hH.add hK

/-- The product of two strongly predictable processes is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.mul [Mul E] [ContinuousMul E]
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω * K t ω) := by
  -- Uncurrying respects pointwise multiplication; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact hH.mul hK

/-- Multiplying a strongly predictable process after `u` by an `ℱ u`-strongly measurable random
variable and extending by zero up to `u` yields a strongly predictable process. -/
theorem MeasureTheory.IsStronglyPredictable.indicator_Ioi_mul
    {ι : Type*} [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} {H : ι → Ω → E}
    [MulZeroClass E] [ContinuousMul E] (hH : IsStronglyPredictable ℱ H)
    {u : ι} {ξ : Ω → E} (hξ : StronglyMeasurable[ℱ u] ξ) :
    IsStronglyPredictable ℱ (fun t ω ↦ (Ioi u).indicator (fun s ↦ ξ ω * H s ω) t) := by
  have hξ_pred : IsStronglyPredictable ℱ (fun t ω ↦ (Ioi u).indicator (fun _ ↦ ξ ω) t) :=
    ℱ.stronglyMeasurable_indicator_Ioi_predictable u hξ
  convert hξ_pred.mul hH using 1
  ext t ω
  by_cases ht : u < t <;> simp [ht]

/-- Inversion, with zero sent to zero, preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.inv₀ [GroupWithZero E] [ContinuousInv₀ E]
    [MetrizableSpace E] (h : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ (H t ω)⁻¹) := by
  -- Uncurrying respects pointwise inversion; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact h.inv₀

/-- Multiplication by a constant preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.const_mul [Mul E] [ContinuousMul E]
    (h : IsStronglyPredictable ℱ H) (c : E) :
    IsStronglyPredictable ℱ (fun t ω ↦ c * H t ω) := by
  -- Uncurrying respects pointwise multiplication; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact h.const_mul c

/-- The pointwise upper limit of a sequence of strongly predictable processes is strongly
predictable. -/
theorem MeasureTheory.IsStronglyPredictable.limsup [ConditionallyCompleteLinearOrder E]
    [OrderTopology E] [SecondCountableTopology E] {H : ℕ → ι → Ω → E}
    (hH : ∀ n, IsStronglyPredictable ℱ (H n)) :
    IsStronglyPredictable ℱ (fun t ω ↦ Filter.limsup (fun n ↦ H n t ω) Filter.atTop) := by
  borelize E
  exact (Measurable.limsup fun n ↦ (hH n).measurable).stronglyMeasurable

/-- A process constant in time and in the sample point is strongly predictable. -/
theorem MeasureTheory.isStronglyPredictable_const (ℱ : Filtration ι m) (c : E) :
    IsStronglyPredictable ℱ (fun _ _ ↦ c : ι → Ω → E) :=
  stronglyMeasurable_const

/-- A finite sum of strongly predictable processes is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.finsetSum [AddCommMonoid E] [ContinuousAdd E]
    {κ : Type*} {s : Finset κ} {X : κ → ι → Ω → E} (hX : ∀ k ∈ s, IsStronglyPredictable ℱ (X k)) :
    IsStronglyPredictable ℱ (∑ k ∈ s, X k) :=
  Finset.sum_induction _ (IsStronglyPredictable ℱ) (fun _ _ ↦ .add)
    (isStronglyPredictable_const ℱ 0) hX

/-- The pointwise inverse of a strongly predictable process is strongly predictable. -/
@[to_additive /-- The pointwise negation of a strongly predictable process is strongly
predictable. -/]
theorem MeasureTheory.IsStronglyPredictable.inv [Inv E] [ContinuousInv E]
    (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ (H t ω)⁻¹) := by
  -- Uncurrying respects pointwise inversion; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact hH.inv

/-- The pointwise quotient of two strongly predictable processes is strongly predictable. -/
@[to_additive sub /-- The pointwise difference of two strongly predictable processes is strongly
predictable. -/]
theorem MeasureTheory.IsStronglyPredictable.div' [Div E] [ContinuousDiv E]
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω / K t ω) := by
  -- Uncurrying respects pointwise division; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact hH.div' hK

/-- Scalar multiplication by a constant preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.const_smul {𝕜 : Type*} [SMul 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (hH : IsStronglyPredictable ℱ H) (c : 𝕜) :
    IsStronglyPredictable ℱ (fun t ω ↦ c • H t ω) := by
  -- Uncurrying respects pointwise scalar multiplication.
  unfold IsStronglyPredictable at *
  exact hH.const_smul c

/-- The pointwise product of a strongly predictable scalar process and a strongly predictable
process is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.smul {𝕜 : Type*} [TopologicalSpace 𝕜] [SMul 𝕜 E]
    [ContinuousSMul 𝕜 E] {c : ι → Ω → 𝕜} (hc : IsStronglyPredictable ℱ c)
    (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ c t ω • H t ω) := by
  -- Uncurrying respects pointwise scalar multiplication.
  unfold IsStronglyPredictable at *
  exact hc.smul hH

/-- The image of a strongly predictable process by a continuous map is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.continuous_comp {F : Type*} [TopologicalSpace F]
    (hH : IsStronglyPredictable ℱ H) {g : E → F} (hg : Continuous g) :
    IsStronglyPredictable ℱ (fun t ω ↦ g (H t ω)) := by
  -- Uncurrying commutes with postcomposition by `g`.
  unfold IsStronglyPredictable at *
  exact hg.comp_stronglyMeasurable hH

/-- The image of two strongly predictable processes by a jointly continuous map is strongly
predictable. -/
theorem MeasureTheory.IsStronglyPredictable.continuous_comp₂ {F G : Type*} [TopologicalSpace F]
    [TopologicalSpace G] {K : ι → Ω → F} (hH : IsStronglyPredictable ℱ H)
    (hK : IsStronglyPredictable ℱ K) {g : E → F → G} (hg : Continuous (Function.uncurry g)) :
    IsStronglyPredictable ℱ (fun t ω ↦ g (H t ω) (K t ω)) := by
  -- Uncurrying commutes with postcomposition by `g`.
  unfold IsStronglyPredictable at *
  exact hg.comp_stronglyMeasurable (hH.prodMk hK)

/-- The norm of a strongly predictable process is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.norm {E : Type*} [SeminormedAddGroup E]
    {H : ι → Ω → E} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ ‖H t ω‖) :=
  hH.continuous_comp continuous_norm

/-- A strongly predictable process, extended by zero outside a predictable set of pairs `(t, ω)`, is
strongly predictable. -/
protected theorem MeasureTheory.IsStronglyPredictable.indicator [Zero E]
    (hH : IsStronglyPredictable ℱ H) {S : Set (ι × Ω)} (hS : MeasurableSet[ℱ.predictable] S) :
    IsStronglyPredictable ℱ (Function.curry (S.indicator (Function.uncurry H))) := by
  -- Uncurrying a curried function gives it back; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact StronglyMeasurable.indicator hH hS

/-- If `X` is strongly predictable and `g` is continuous with `g 0 = 0`, then the process equal to
`g (X t - X a)` for `t ∈ (a, b]` and to `0` elsewhere is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.indicator_Ioc_comp_sub {ι F : Type*} [LinearOrder ι]
    [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {ℱ : Filtration ι m} [AddGroup E]
    [ContinuousSub E] [TopologicalSpace F] [Zero F] {X : ι → Ω → E}
    (hX : IsStronglyPredictable ℱ X) {g : E → F} (hg : Continuous g) (hg_zero : g 0 = 0)
    (a b : ι) :
    IsStronglyPredictable ℱ fun t ω ↦ (Ioc a b).indicator (fun s ↦ g (X s ω - X a ω)) t := by
  borelize ι
  have hXa : IsStronglyPredictable ℱ fun t ω ↦ (Ioc a b).indicator (fun _ ↦ X a ω) t :=
    ℱ.stronglyMeasurable_indicator_Ioc_predictable a b (hX.stronglyAdapted a)
  convert ((hX.indicator (measurableSet_predictable_Ioc_prod a b .univ)).sub hXa).continuous_comp hg
    using 3 with t ω
  by_cases ht : t ∈ Ioc a b <;> simp [ht, hg_zero, Function.curry]

end Arithmetic

section Initial

variable {ι Ω E : Type*} {m : MeasurableSpace Ω} [PartialOrder ι] [OrderBot ι]
  {ℱ : Filtration ι m}

/-- The sample coordinate is measurable from the predictable sigma-algebra to the initial
sigma-algebra `ℱ ⊥`: an event known at the initial time gives the predictable set `univ ×ˢ A`. -/
theorem MeasureTheory.Filtration.measurable_snd_predictable (ℱ : Filtration ι m) :
    Measurable[ℱ.predictable, ℱ ⊥] (Prod.snd : ι × Ω → Ω) := by
  intro A hA
  have he : (Prod.snd ⁻¹' A : Set (ι × Ω)) = {⊥} ×ˢ A ∪ Ioi ⊥ ×ˢ A := by
    rw [← union_prod, singleton_union, insert_Ioi, Ici_bot, univ_prod]
  rw [he]
  exact (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A, hA, rfl⟩)).union
    (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨⊥, A, hA, rfl⟩))

/-- For an event `A` known at the initial time, the set `univ ×ˢ A` is predictable. -/
theorem MeasureTheory.measurableSet_predictable_univ_prod {A : Set Ω}
    (hA : MeasurableSet[ℱ ⊥] A) : MeasurableSet[ℱ.predictable] (univ ×ˢ A : Set (ι × Ω)) := by
  rw [univ_prod]
  exact ℱ.measurable_snd_predictable hA

/-- A process constant in time, whose value is strongly measurable for the initial
sigma-algebra `ℱ ⊥`, is strongly predictable. -/
theorem MeasureTheory.isStronglyPredictable_const_bot [TopologicalSpace E] {ξ : Ω → E}
    (hξ : StronglyMeasurable[ℱ ⊥] ξ) : IsStronglyPredictable ℱ (fun (_ : ι) ω ↦ ξ ω) :=
  hξ.comp_measurable ℱ.measurable_snd_predictable

/-- Multiplying a strongly predictable process by the indicator of an event known at the
initial time preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.indicator_of_bot [TopologicalSpace E] [Zero E]
    {H : ι → Ω → E} (hH : IsStronglyPredictable ℱ H) {A : Set Ω}
    (hA : MeasurableSet[ℱ ⊥] A) : IsStronglyPredictable ℱ (fun t ↦ A.indicator (H t)) := by
  unfold IsStronglyPredictable at *
  rw [uncurry_indicator]
  exact hH.indicator (ℱ.measurable_snd_predictable hA)

/-- On a complete filtration, a predictable process whose paths almost surely have a property `p`,
such as being càdlàg or nondecreasing, is indistinguishable from a predictable process all of whose
paths have the property `p`, provided that some path `f` with this property, for instance a constant
one, is predictable as a deterministic process. -/
theorem MeasureTheory.IsStronglyPredictable.exists_indist_forall_of_ae [TopologicalSpace E]
    {P : Measure Ω} [ℱ.IsComplete P] {p : (ι → E) → Prop} {X : ι → Ω → E}
    (hX : IsStronglyPredictable ℱ X)
    (hp : ∃ f : ι → E, IsStronglyPredictable ℱ (fun t _ ↦ f t) ∧ p f)
    (h : ∀ᵐ ω ∂P, p (X · ω)) :
    ∃ Y : ι → Ω → E, IsStronglyPredictable ℱ Y ∧ (∀ ω, p (Y · ω)) ∧ X ≡ᵐ[P] Y := by
  classical
  obtain ⟨f, hf, hpf⟩ := hp
  have hG : MeasurableSet[ℱ ⊥] {ω | p (X · ω)} :=
    Filtration.IsComplete.measurableSet_of_ae_eq .univ (eventuallyEqSet_univ.2 h)
  refine ⟨fun t ω ↦ if p (X · ω) then X t ω else f t,
    StronglyMeasurable.ite (ℱ.measurable_snd_predictable hG) hX hf, fun ω ↦ ?_, ?_⟩
  · by_cases hω : p (X · ω) <;> simp [hω, hpf]
  · filter_upwards [h] with ω hω t
    simp [hω]

end Initial

/-- The section map `ω ↦ (t, ω)` at a fixed time `t` is measurable from `ℱ t` to the predictable
sigma-algebra: the section of a predictable set at time `t` is known at time `t`. -/
theorem MeasureTheory.Filtration.measurable_prodMk_predictable {ι Ω : Type*}
    {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] (ℱ : Filtration ι m) (t : ι) :
    Measurable[ℱ t, ℱ.predictable] (Prod.mk t : Ω → ι × Ω) := by
  classical
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun i A hA ↦ ?_)
  · rw [MeasurableSpace.map_def, mk_preimage_prod_right_eq_if]
    split_ifs
    exacts [ℱ.mono bot_le _ hA, @MeasurableSet.empty _ (ℱ t)]
  · rw [MeasurableSpace.map_def, mk_preimage_prod_right_eq_if]
    split_ifs with hi
    exacts [ℱ.mono (le_of_lt hi) _ hA, @MeasurableSet.empty _ (ℱ t)]

/-- Suppose that before the random time `τ` occurs, the filtration carries almost surely no
information: every event known at time `s` almost surely contains `{s < τ}` or is almost surely
disjoint from it. Then a predictable set coincides almost surely with a deterministic set of times
`T`, up to and including the time `τ`, on the event `{⊥ < τ}`. -/
theorem MeasureTheory.Filtration.exists_ae_prodMk_mem_iff_of_measurableSet_predictable
    {ι Ω : Type*} {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] {ℱ : Filtration ι m}
    {τ : Ω → WithTop ι} {P : Measure Ω}
    (hℱ : ∀ (s : ι) (A : Set Ω), MeasurableSet[ℱ s] A →
      {ω | s < τ ω} ≤ᵐ[P] A ∨ AEDisjoint P A {ω | s < τ ω})
    {B : Set (ι × Ω)} (hB : MeasurableSet[ℱ.predictable] B) :
    ∃ T : Set ι, ∀ᵐ ω ∂P, (⊥ : ι) < τ ω → ∀ t : ι, t ≤ τ ω → ((t, ω) ∈ B ↔ t ∈ T) := by
  -- An event known at time `s` is almost surely constant on `{s < τ}`.
  have key {s : ι} {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
      ∃ p : Prop, ∀ᵐ ω ∂P, s < τ ω → (ω ∈ A ↔ p) := by
    obtain h | h := hℱ s A hA
    · exact ⟨True, h.mono fun ω hω hs ↦ iff_true_intro (hω hs)⟩
    · exact ⟨False, (measure_eq_zero_iff_ae_notMem.1 h).mono fun ω hω hs ↦
        iff_false_intro fun hωA ↦ hω ⟨hωA, hs⟩⟩
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC _ hs _ =>
    obtain ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩ := hs
    · obtain ⟨p, hp⟩ := key hA
      refine ⟨{t | t = ⊥ ∧ p}, hp.mono fun ω hω hbot t _ ↦ ?_⟩
      simp [hω hbot]
    · obtain ⟨p, hp⟩ := key hA
      refine ⟨{t | i < t ∧ p}, hp.mono fun ω hω _ t ht ↦ ?_⟩
      exact and_congr_right fun hit ↦ hω ((WithTop.coe_lt_coe.2 hit).trans_le ht)
  | empty => exact ⟨∅, by simp⟩
  | compl _ _ ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨Tᶜ, hT.mono fun ω hω hbot t ht ↦ not_congr (hω hbot t ht)⟩
  | iUnion _ _ ih =>
    choose T hT using ih
    refine ⟨⋃ n, T n, (ae_all_iff.2 hT).mono fun ω hω hbot t ht ↦ ?_⟩
    simp only [mem_iUnion, hω _ hbot t ht]

/-- The value of a strongly predictable process at a time `t` is strongly measurable for `ℱ t`.
Unlike `MeasureTheory.IsStronglyPredictable.stronglyAdapted`, this needs no topology on the time
index, which can be any preorder with a least element. -/
theorem MeasureTheory.IsStronglyPredictable.stronglyMeasurable_apply {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] {ℱ : Filtration ι m} [TopologicalSpace E]
    {H : ι → Ω → E} (hH : IsStronglyPredictable ℱ H) (t : ι) : StronglyMeasurable[ℱ t] (H t) := by
  have hH' : StronglyMeasurable[ℱ.predictable] (Function.uncurry H) := hH
  exact hH'.comp_measurable (ℱ.measurable_prodMk_predictable t)

/-- For an event `A` known at the initial time, the set `Iic i ×ˢ A` is predictable. -/
theorem MeasureTheory.measurableSet_predictable_Iic_prod {ι Ω : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} (i : ι) {A : Set Ω}
    (hA : MeasurableSet[ℱ ⊥] A) : MeasurableSet[ℱ.predictable] (Iic i ×ˢ A) := by
  have he : Iic i ×ˢ A = univ ×ˢ A \ Ioi i ×ˢ A := by
    rw [prod_sdiff_prod, Set.sdiff_self, prod_empty, empty_union, ← compl_eq_univ_sdiff,
      compl_Ioi]
  rw [he]
  exact (measurableSet_predictable_univ_prod hA).diff
    (measurableSet_predictable_Ioi_prod (ℱ.mono bot_le _ hA))

section Truncation

variable {ι Ω E : Type*} {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι]
  [SeminormedAddGroup E] {ℱ : Filtration ι m} {V : ι → Ω → E}

/-- Truncating a strongly predictable process to the points where its norm is at most `c`,
and setting it to zero elsewhere, preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.ite_norm_le (hV : IsStronglyPredictable ℱ V)
    (c : ℝ) : IsStronglyPredictable ℱ (fun t ω ↦ if ‖V t ω‖ ≤ c then V t ω else 0) := by
  unfold IsStronglyPredictable at *
  exact hV.ite_norm_le c

/-- Truncating a real strongly predictable process to the points where its absolute value is at
most `c`, and setting it to zero elsewhere, preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.ite_abs_le {V : ι → Ω → ℝ}
    (hV : IsStronglyPredictable ℱ V) (c : ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ if |V t ω| ≤ c then V t ω else 0) := by
  simpa only [Real.norm_eq_abs] using hV.ite_norm_le c

/-- A strongly predictable process is the pointwise limit of strongly predictable processes
`W n`, each equal at every point to the process or to zero, and bounded in norm by `n` and by
the norm of the process. -/
theorem MeasureTheory.IsStronglyPredictable.exists_seq_tendsto_norm_le
    (hV : IsStronglyPredictable ℱ V) :
    ∃ W : ℕ → ι → Ω → E, (∀ n, IsStronglyPredictable ℱ (W n)) ∧
      (∀ n t ω, W n t ω = V t ω ∨ W n t ω = 0) ∧ (∀ n t ω, ‖W n t ω‖ ≤ n) ∧
      (∀ n t ω, ‖W n t ω‖ ≤ ‖V t ω‖) ∧
      ∀ t ω, Tendsto (fun n ↦ W n t ω) atTop (𝓝 (V t ω)) := by
  unfold IsStronglyPredictable at *
  obtain ⟨W, hW, hWV, hWn, hWle, hlim⟩ := hV.exists_seq_tendsto_norm_le
  exact ⟨fun n ↦ Function.curry (W n), hW, fun n t ω ↦ hWV n (t, ω), fun n t ω ↦ hWn n (t, ω),
    fun n t ω ↦ hWle n (t, ω), fun t ω ↦ hlim (t, ω)⟩

end Truncation

namespace MeasureTheory.Filtration

/-- Enlarging a filtration enlarges its predictable sigma-algebra. -/
theorem predictable_mono {ι Ω : Type*} [Preorder ι] [OrderBot ι]
    {m : MeasurableSpace Ω} {ℱ 𝒢 : Filtration ι m} (h : ℱ ≤ 𝒢) :
    ℱ.predictable ≤ 𝒢.predictable := by
  apply MeasurableSpace.generateFrom_mono
  rintro s (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact Or.inl ⟨A, h _ _ hA, rfl⟩
  · exact Or.inr ⟨t, A, h _ _ hA, rfl⟩

/-- A process which is predictable for a filtration is predictable for every larger filtration. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.mono_filtration {ι Ω E : Type*} [Preorder ι]
    [OrderBot ι] [TopologicalSpace E] {m : MeasurableSpace Ω} {ℱ 𝒢 : Filtration ι m}
    {V : ι → Ω → E} (hV : IsStronglyPredictable ℱ V) (h : ℱ ≤ 𝒢) : IsStronglyPredictable 𝒢 V :=
  StronglyMeasurable.mono hV (predictable_mono h)

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {m : MeasurableSpace Ω}
    (ℱ : Filtration ι m)

/-- Elementary predictable sets are initial slices `{⊥} ×ˢ A` with `A ∈ ℱ ⊥`, and
bounded rectangles `Ioc s t ×ˢ A` with `A ∈ ℱ s`. If `t ≤ s`, the rectangle is empty. -/
def elementarySets : Set (Set (ι × Ω)) :=
  {u | ∃ A, MeasurableSet[ℱ ⊥] A ∧ u = {⊥} ×ˢ A} ∪
    {u | ∃ s t A, MeasurableSet[ℱ s] A ∧ u = Ioc s t ×ˢ A}

/-- Membership in the elementary predictable rectangles, including the initial slice. -/
@[simp]
theorem mem_elementarySets_iff {u : Set (ι × Ω)} :
    u ∈ ℱ.elementarySets ↔
      (∃ A, MeasurableSet[ℱ ⊥] A ∧ u = {⊥} ×ˢ A) ∨
        ∃ s t A, MeasurableSet[ℱ s] A ∧ u = Ioc s t ×ˢ A := Iff.rfl

/-- An initial slice measurable at the bottom time is elementary predictable. -/
theorem singleton_bot_prod_mem_elementarySets {A : Set Ω}
    (hA : MeasurableSet[ℱ ⊥] A) : {⊥} ×ˢ A ∈ ℱ.elementarySets :=
  (mem_elementarySets_iff ℱ).mpr (Or.inl ⟨A, hA, rfl⟩)

/-- A bounded rectangle with its spatial set measurable at the left endpoint is
elementary predictable. -/
theorem Ioc_prod_mem_elementarySets (s t : ι) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) : Ioc s t ×ˢ A ∈ ℱ.elementarySets :=
  (mem_elementarySets_iff ℱ).mpr (Or.inr ⟨s, t, A, hA, rfl⟩)

/-- Every elementary set is predictable. -/
theorem measurableSet_predictable_of_mem_elementarySets {u : Set (ι × Ω)}
    (hu : u ∈ ℱ.elementarySets) : MeasurableSet[ℱ.predictable] u := by
  rcases hu with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
  · exact measurableSet_predictable_singleton_bot_prod hA
  · exact measurableSet_predictable_Ioc_prod s t hA

/-- The generators of the predictable sigma-algebra, the sets `{⊥} ×ˢ A` with `A ∈ ℱ ⊥` and
`Ioi i ×ˢ A` with `A ∈ ℱ i`, form a pi-system. -/
theorem isPiSystem_predictable_generators :
    IsPiSystem ({s | ∃ A, MeasurableSet[ℱ ⊥] A ∧ s = {⊥} ×ˢ A} ∪
      {s | ∃ i A, MeasurableSet[ℱ i] A ∧ s = Ioi i ×ˢ A}) := by
  rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩) - (⟨B, hB, rfl⟩ | ⟨j, B, hB, rfl⟩) hne
  · exact Or.inl ⟨A ∩ B, hA.inter hB, by rw [prod_inter_prod, inter_self]⟩
  · obtain ⟨p, ⟨hp, -⟩, hpj, -⟩ := hne
    exact absurd (mem_singleton_iff.mp hp ▸ hpj) not_lt_bot
  · obtain ⟨p, ⟨hpi, -⟩, hp, -⟩ := hne
    exact absurd (mem_singleton_iff.mp hp ▸ hpi) not_lt_bot
  · refine Or.inr ⟨max i j, A ∩ B,
      (ℱ.mono (le_max_left i j) _ hA).inter (ℱ.mono (le_max_right i j) _ hB), ?_⟩
    rw [prod_inter_prod, Ioi_inter_Ioi]

/-- The part up to time `T` of a generator of the predictable sigma-algebra, `{⊥} ×ˢ A` with
`A ∈ ℱ ⊥` or `Ioi i ×ˢ A` with `A ∈ ℱ i`, is an elementary predictable set. -/
theorem inter_Iic_prod_univ_mem_elementarySets {u : Set (ι × Ω)}
    (hu : u ∈ {s | ∃ A, MeasurableSet[ℱ ⊥] A ∧ s = {⊥} ×ˢ A} ∪
      {s | ∃ i A, MeasurableSet[ℱ i] A ∧ s = Ioi i ×ˢ A}) (T : ι) :
    u ∩ Iic T ×ˢ univ ∈ ℱ.elementarySets := by
  rcases hu with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
  · rw [prod_inter_prod, inter_univ, inter_eq_left.2 (singleton_subset_iff.2 (mem_Iic.2 bot_le))]
    exact ℱ.singleton_bot_prod_mem_elementarySets hA
  · rw [prod_inter_prod, inter_univ, Ioi_inter_Iic]
    exact ℱ.Ioc_prod_mem_elementarySets i T hA

-- High priority, so that `simp` tries this before unfolding with `mem_elementarySets_iff`.
/-- The empty set is an elementary predictable set. -/
@[simp high]
theorem empty_mem_elementarySets : (∅ : Set (ι × Ω)) ∈ ℱ.elementarySets :=
  Or.inl ⟨∅, @MeasurableSet.empty _ (ℱ ⊥), prod_empty.symm⟩

/-- The intersection of two elementary predictable sets is elementary predictable. -/
theorem inter_mem_elementarySets {u v : Set (ι × Ω)} (hu : u ∈ ℱ.elementarySets)
    (hv : v ∈ ℱ.elementarySets) : u ∩ v ∈ ℱ.elementarySets := by
  rcases hu with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩ <;>
    rcases hv with ⟨B, hB, rfl⟩ | ⟨s', t', B, hB, rfl⟩
  · exact Or.inl ⟨A ∩ B, hA.inter hB, by rw [prod_inter_prod, inter_self]⟩
  · rw [prod_inter_prod, show ({⊥} : Set ι) ∩ Ioc s' t' = ∅ by simp, empty_prod]
    exact ℱ.empty_mem_elementarySets
  · rw [prod_inter_prod, show Ioc s t ∩ ({⊥} : Set ι) = ∅ by simp, empty_prod]
    exact ℱ.empty_mem_elementarySets
  · refine Or.inr ⟨max s s', min t t', A ∩ B,
      (ℱ.mono (le_max_left s s') _ hA).inter (ℱ.mono (le_max_right s s') _ hB), ?_⟩
    rw [prod_inter_prod, Ioc_inter_Ioc]

/-- The elementary predictable sets form a semiring of sets: they contain the empty set, are
stable under intersection, and the difference of two of them is a finite disjoint union of
elementary predictable sets. -/
theorem isSetSemiring_elementarySets : IsSetSemiring ℱ.elementarySets where
  empty_mem := ℱ.empty_mem_elementarySets
  inter_mem _ hu _ hv := ℱ.inter_mem_elementarySets hu hv
  sdiff_eq_sUnion' := by
    classical
    rintro - (⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩) - (⟨B, hB, rfl⟩ | ⟨s', t', B, hB, rfl⟩)
    · refine ⟨{{⊥} ×ˢ (A \ B)}, by simpa using Or.inl ⟨A \ B, hA.diff hB, rfl⟩, by simp, ?_⟩
      rw [Finset.coe_singleton, sUnion_singleton, prod_sdiff_prod, Set.sdiff_self, empty_prod,
        union_empty]
    · refine ⟨{{⊥} ×ˢ A}, by simpa using ℱ.singleton_bot_prod_mem_elementarySets hA, by simp, ?_⟩
      rw [Finset.coe_singleton, sUnion_singleton, sdiff_eq_left]
      exact disjoint_prod.mpr (Or.inl (disjoint_iff_inter_eq_empty.mpr (by simp)))
    · refine ⟨{Ioc s t ×ˢ A}, by simpa using ℱ.Ioc_prod_mem_elementarySets s t hA, by simp, ?_⟩
      rw [Finset.coe_singleton, sUnion_singleton, sdiff_eq_left]
      exact disjoint_prod.mpr (Or.inl (disjoint_iff_inter_eq_empty.mpr (by simp)))
    · -- Cut `Ioc s t` at `u = max s s'` and `w = max u v`, where `Ioc u v` is its intersection
      -- with `Ioc s' t'`: the middle piece keeps `A \ B`, the outer pieces keep `A`.
      set u := max s s'
      set v := min t t'
      set w := max u v
      refine ⟨{Ioc s (min t u) ×ˢ A, Ioc u v ×ˢ (A \ B), Ioc w t ×ˢ A}, ?_, ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff,
          singleton_subset_iff]
        exact ⟨ℱ.Ioc_prod_mem_elementarySets s _ hA, ℱ.Ioc_prod_mem_elementarySets u v
          ((ℱ.mono (le_max_left s s') _ hA).diff (ℱ.mono (le_max_right s s') _ hB)),
          ℱ.Ioc_prod_mem_elementarySets w t
            (ℱ.mono ((le_max_left s s').trans (le_max_left u v)) _ hA)⟩
      · have h₁ : Disjoint (Ioc s (min t u) ×ˢ A) (Ioc u v ×ˢ (A \ B)) :=
          disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le (min_le_right t u)))
        have h₂ : Disjoint (Ioc s (min t u) ×ˢ A) (Ioc w t ×ˢ A) :=
          disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le
            ((min_le_right t u).trans (le_max_left u v))))
        have h₃ : Disjoint (Ioc u v ×ˢ (A \ B)) (Ioc w t ×ˢ A) :=
          disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le (le_max_right u v)))
        simp only [Finset.coe_insert, Finset.coe_singleton]
        refine pairwiseDisjoint_insert.mpr
          ⟨pairwiseDisjoint_insert.mpr ⟨pairwiseDisjoint_singleton _ _, ?_⟩, ?_⟩
        · rintro j hj -
          rw [mem_singleton_iff.mp hj]
          exact h₃
        · rintro j (rfl | rfl) -
          exacts [h₁, h₂]
      · ext ⟨r, ω⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton,
          Set.mem_sdiff, mem_union, mem_prod, mem_Ioc, u, v, w]
        grind

/-- Elementary predictable sets form a pi-system. -/
theorem isPiSystem_elementarySets : IsPiSystem ℱ.elementarySets :=
  ℱ.isSetSemiring_elementarySets.isPiSystem

/-- If a predictable measure has a null initial slice, every subset slice is null. -/
theorem measure_singleton_bot_prod_eq_zero
    (μ : @Measure (ι × Ω) ℱ.predictable)
    (hzero : μ ({⊥} ×ˢ (univ : Set Ω)) = 0) (A : Set Ω) :
    μ ({⊥} ×ˢ A) = 0 :=
  measure_mono_null (prod_mono_right (subset_univ A)) hzero

variable [(atTop : Filter ι).IsCountablyGenerated]

/-- A countable subfamily of the elementary predictable sets covers the whole space. -/
theorem isCountablySpanning_elementarySets : IsCountablySpanning ℱ.elementarySets := by
  obtain ⟨u, _, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  let v : ℕ → Set (ι × Ω)
    | 0 => {⊥} ×ˢ univ
    | n + 1 => Ioc ⊥ (u n) ×ˢ univ
  refine ⟨v, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact ℱ.singleton_bot_prod_mem_elementarySets MeasurableSet.univ
    | succ n => exact ℱ.Ioc_prod_mem_elementarySets ⊥ (u n) MeasurableSet.univ
  · rw [← union_iUnion_nat_succ]
    simp only [v]
    rw [iUnion_Ioc_prod_eq_Ioi_prod hu]
    ext p
    simp only [mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true,
      mem_Ioi, bot_lt_iff_ne_bot, iff_true]
    exact Classical.em _

/-- Bounded elementary rectangles and the initial slices generate the predictable sigma-algebra. -/
theorem predictable_eq_generateFrom_elementarySets :
    ℱ.predictable = MeasurableSpace.generateFrom ℱ.elementarySets := by
  obtain ⟨u, _, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  apply le_antisymm
  · apply measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom (ℱ.singleton_bot_prod_mem_elementarySets hA)
    · intro s A hA
      rw [← iUnion_Ioc_prod_eq_Ioi_prod hu s A]
      exact MeasurableSet.iUnion fun n =>
        MeasurableSpace.measurableSet_generateFrom (ℱ.Ioc_prod_mem_elementarySets s (u n) hA)
  · exact MeasurableSpace.generateFrom_le fun _ hu =>
      ℱ.measurableSet_predictable_of_mem_elementarySets hu

end MeasureTheory.Filtration

namespace MeasureTheory.StronglyAdapted

variable {ι Ω E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace E]
  {ℱ : Filtration ι m} {u : ι → Ω → E}

/-- Sampling a strongly adapted process along the left steps of a finite set of times `s` gives a
strongly predictable process. At a time `t ≠ ⊥` its value is that of the process at the last point
of `insert ⊥ s` strictly before `t`; at `⊥` it is `u ⊥`. -/
theorem isStronglyPredictable_comp_leftStep (hu : StronglyAdapted ℱ u) (s : Finset ι) :
    IsStronglyPredictable ℱ (fun t ↦ u (s.leftStep t)) := by
  classical
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e⟩⟩
  · exact .of_subsingleton_cod
  let : Zero E := ⟨e⟩
  induction s using Finset.induction_on_max with
  | empty => simpa only [Finset.leftStep_empty] using isStronglyPredictable_const_bot (hu ⊥)
  | insert a s has ih =>
    -- Inserting a last time `a` only changes the process on `(a, ∞) × Ω`, where it is `u a`.
    have h : StronglyMeasurable[ℱ.predictable] ((Ioi a ×ˢ univ).piecewise
        (fun p : ι × Ω ↦ (Ioi a).indicator (fun _ ↦ u a p.2) p.1)
        (Function.uncurry fun t ↦ u (s.leftStep t))) :=
      .piecewise (measurableSet_predictable_Ioi_prod .univ)
        (ℱ.stronglyMeasurable_indicator_Ioi_predictable a (hu a)) ih
    rw [IsStronglyPredictable]
    convert h using 1
    ext ⟨t, ω⟩
    rcases le_or_gt t a with hta | hat
    · simp [Set.piecewise, hta, hta.not_gt]
    · simp [Set.piecewise, Finset.leftStep_insert_of_forall_lt has hat, hat]

/-- The step processes of an adapted process with locally bounded paths, along countably many finite
sets, are dominated by one predictable process with locally bounded paths. -/
theorem exists_isStronglyPredictable_norm_comp_leftStep_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : ι → Ω → E} (hY : StronglyAdapted ℱ Y)
    (hYb : ∀ ω t, BddAbove ((fun s ↦ ‖Y s ω‖) '' Iic t))
    {κ : Type*} [Countable κ] (D : κ → Finset ι) :
    ∃ Φ : ι → Ω → E, IsStronglyPredictable ℱ Φ ∧
      (∀ ω t, BddAbove ((fun s ↦ ‖Φ s ω‖) '' Iic t)) ∧
      ∀ n t ω, ‖Y ((D n).leftStep t) ω‖ ≤ ‖Φ t ω‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, stronglyMeasurable_const, fun ω t ↦ ⟨0, by simp⟩, fun n t ω ↦ ?_⟩
    rw [Subsingleton.elim (Y ((D n).leftStep t) ω) 0, norm_zero]
    exact norm_nonneg _
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hb {ω : Ω} {t : ι} {C : ℝ} (hC : C ∈ upperBounds ((fun s ↦ ‖Y s ω‖) '' Iic t)) {s : ι}
      (hs : s ≤ t) (n : κ) : ‖Y ((D n).leftStep s) ω‖ ≤ C :=
    hC ⟨_, ((D n).leftStep_le s).trans hs, rfl⟩
  have hbdd (t : ι) (ω : Ω) : BddAbove (range fun n ↦ ‖Y ((D n).leftStep t) ω‖) := by
    obtain ⟨C, hC⟩ := hYb ω t
    exact ⟨C, forall_mem_range.2 (hb hC le_rfl)⟩
  have hnorm (t : ι) (ω : Ω) :
      ‖(⨆ n, ‖Y ((D n).leftStep t) ω‖) • e‖ = ⨆ n, ‖Y ((D n).leftStep t) ω‖ := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
  refine ⟨fun t ω ↦ (⨆ n, ‖Y ((D n).leftStep t) ω‖) • e, ?_, fun ω t ↦ ?_, fun n t ω ↦ ?_⟩
  · refine IsStronglyPredictable.smul ?_ (isStronglyPredictable_const ℱ e)
    exact (Measurable.iSup fun n ↦ StronglyMeasurable.measurable
      (hY.isStronglyPredictable_comp_leftStep (D n)).norm).stronglyMeasurable
  · obtain ⟨C, hC⟩ := hYb ω t
    refine ⟨C, forall_mem_image.2 fun s hs ↦ ?_⟩
    simp only [hnorm]
    exact Real.iSup_le (hb hC hs) ((norm_nonneg _).trans (hC ⟨⊥, bot_le, rfl⟩))
  · rw [hnorm]
    exact le_ciSup (hbdd t ω) n

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- A strongly adapted process whose sample paths are left-continuous and do not jump at the times
that cover another time is predictable. The second condition is needed since left continuity says
nothing at a time `t` covering `s`; it is void on a densely ordered index
(`MeasureTheory.StronglyAdapted.isStronglyPredictable_of_isLeftContinuous`), whereas for `ι = ℕ` it
says that the paths are constant. -/
theorem isStronglyPredictable_of_isLeftContinuous_of_covBy [PseudoMetrizableSpace E]
    (hu : StronglyAdapted ℱ u) (hc : ∀ ω, IsLeftContinuous (fun t ↦ u t ω))
    (hcov : ∀ ω s t, s ⋖ t → u t ω = u s ω) : IsStronglyPredictable ℱ u := by
  obtain ⟨s, -, hs, hs'⟩ := exists_seq_finset_tendsto_leftStep ι
  exact stronglyMeasurable_of_tendsto atTop (fun n ↦ hu.isStronglyPredictable_comp_leftStep (s n))
    (tendsto_pi_nhds.2 fun p ↦ (hc p.2 p.1).tendsto_comp_leftStep
      (fun q ↦ hcov p.2 q p.1) (fun q ↦ hs q p.1) (hs' p.1))

/-- Let `u` be a strongly adapted process and `Y` a modification of `u`, not assumed adapted, whose
sample paths are almost surely left-continuous without jumps at the times that cover another time.
Then `Y` is indistinguishable from a predictable process on the same raw filtration. -/
theorem exists_isStronglyPredictable_indist_of_forall_ae_eq_of_covBy
    [IsCompletelyMetrizableSpace E] {P : Measure Ω} {Y : ι → Ω → E}
    (hu : StronglyAdapted ℱ u) (hY : ∀ t, u t =ᵐ[P] Y t)
    (hc : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ Y t ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → Y t ω = Y s ω) :
    ∃ v : ι → Ω → E, IsStronglyPredictable ℱ v ∧ v ≡ᵐ[P] Y := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨Y, .of_subsingleton_cod, .rfl⟩
  obtain ⟨s, -, hs, hs'⟩ := exists_seq_finset_tendsto_leftStep ι
  refine ⟨fun t ω ↦ limUnder atTop (fun n ↦ u ((s n).leftStep t) ω), ?_, ?_⟩
  · let : MeasurableSpace (ι × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun n ↦ hu.isStronglyPredictable_comp_leftStep (s n)
  · have hD : (⋃ n, (↑(insert ⊥ (s n)) : Set ι)).Countable :=
      countable_iUnion fun n ↦ (insert ⊥ (s n)).countable_toSet
    filter_upwards [hc, hcov, (ae_ball_iff hD).2 fun t _ ↦ hY t] with ω hω hcovω huω t
    have h := (hω t).tendsto_comp_leftStep (fun p ↦ hcovω p t) (fun p ↦ hs p t) (hs' t)
    refine (h.congr fun n ↦ (huω _ (mem_iUnion.2 ⟨n, ?_⟩)).symm).limUnder_eq
    exact Finset.mem_coe.2 (Finset.leftStep_mem_insert_bot _ _)

/-- A strongly adapted process whose sample paths are almost surely left-continuous without jumps at
the times that cover another time has a predictable indistinguishable version on the same raw
filtration. No completeness or right continuity of the filtration is required. The selected version
need not have these path properties on exceptional paths. -/
theorem exists_isStronglyPredictable_indist_of_ae_isLeftContinuous_of_covBy
    [IsCompletelyMetrizableSpace E] {P : Measure Ω}
    (hu : StronglyAdapted ℱ u) (hc : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ u t ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → u t ω = u s ω) :
    ∃ v : ι → Ω → E, IsStronglyPredictable ℱ v ∧ v ≡ᵐ[P] u :=
  hu.exists_isStronglyPredictable_indist_of_forall_ae_eq_of_covBy (fun _ ↦ .rfl) hc hcov

variable [DenselyOrdered ι]

/-- A strongly adapted process with left-continuous sample paths, on a densely ordered time index,
is predictable. -/
theorem isStronglyPredictable_of_isLeftContinuous [PseudoMetrizableSpace E]
    (hu : StronglyAdapted ℱ u) (hc : ∀ ω, IsLeftContinuous (fun t ↦ u t ω)) :
    IsStronglyPredictable ℱ u :=
  hu.isStronglyPredictable_of_isLeftContinuous_of_covBy hc
    fun _ _ _ h ↦ (not_covBy_of_denselyOrdered h).elim

/-- A strongly adapted process with continuous sample paths, on a densely ordered time index, is
predictable. -/
theorem isStronglyPredictable_of_continuous [PseudoMetrizableSpace E]
    (hu : StronglyAdapted ℱ u) (hc : ∀ ω, Continuous (fun t ↦ u t ω)) :
    IsStronglyPredictable ℱ u :=
  hu.isStronglyPredictable_of_isLeftContinuous fun ω ↦ (hc ω).isLeftContinuous

/-- A strongly adapted process with almost-surely left-continuous paths, on a densely ordered time
index, has a predictable indistinguishable version on the same raw filtration. No completeness or
right continuity of the filtration is required. The selected version need not be left-continuous on
exceptional paths. -/
theorem exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
    [IsCompletelyMetrizableSpace E] {P : Measure Ω}
    (hu : StronglyAdapted ℱ u) (hc : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ u t ω)) :
    ∃ v : ι → Ω → E, IsStronglyPredictable ℱ v ∧ v ≡ᵐ[P] u :=
  hu.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous_of_covBy hc
    (.of_forall fun _ _ _ h ↦ (not_covBy_of_denselyOrdered h).elim)

/-- A strongly adapted process with almost-surely continuous paths, on a densely ordered time index,
has an almost-surely continuous predictable indistinguishable version on the same raw filtration. -/
theorem exists_isStronglyPredictable_indist_of_ae_continuous
    [IsCompletelyMetrizableSpace E] {P : Measure Ω}
    (hu : StronglyAdapted ℱ u) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ u t ω)) :
    ∃ v : ι → Ω → E, IsStronglyPredictable ℱ v ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ v t ω)) ∧ v ≡ᵐ[P] u := by
  obtain ⟨v, hv, heq⟩ := hu.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
    (hc.mono fun _ h ↦ h.isLeftContinuous)
  refine ⟨v, hv, ?_, heq⟩
  filter_upwards [hc, heq] with ω hω heqω
  exact hω.congr (fun t ↦ (heqω t).symm)

end MeasureTheory.StronglyAdapted

/-- A sample-space map measurable at every time is measurable on predictable
sigma-algebras when time is left unchanged. -/
theorem MeasureTheory.Filtration.measurable_prodMap_predictable {ι Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [Preorder ι] [OrderBot ι]
    (ℱ : Filtration ι m) (𝒢 : Filtration ι m') {f : Ω → Ω'}
    (hf : ∀ t, Measurable[ℱ t, 𝒢 t] f) :
    @Measurable (ι × Ω) (ι × Ω') ℱ.predictable 𝒢.predictable (Prod.map id f) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    rw [MeasurableSpace.map_def]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨f ⁻¹' A, hf ⊥ hA, rfl⟩)
  · intro t A hA
    rw [MeasurableSpace.map_def]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨t, f ⁻¹' A, hf t hA, rfl⟩)

/-- Predictable sets are measurable in the ambient time-product sigma-algebra. -/
theorem MeasureTheory.Filtration.predictable_le_prod {ι Ω : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [ClosedIicTopology ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] (ℱ : Filtration ι m) :
    ℱ.predictable ≤ inferInstanceAs (MeasurableSpace (ι × Ω)) :=
  measurableSpace_le_predictable_of_measurableSet
    (fun _ hA => (Set.Iic_bot (α := ι) ▸ measurableSet_Iic).prod (ℱ.le _ _ hA))
    (fun _ _ hA => measurableSet_Ioi.prod (ℱ.le _ _ hA))

/-- The map `((t, ω), s) ↦ (min s t, ω)` is measurable to the predictable σ-algebra, when `(t, ω)`
ranges over the predictable σ-algebra and `s` over the Borel σ-algebra. Hence a predictable process
can be stopped at a second time variable. -/
theorem MeasureTheory.Filtration.measurable_min_prodMk_predictable {ι Ω : Type*}
    {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] (ℱ : Filtration ι m) :
    Measurable[ℱ.predictable.prod inferInstance, ℱ.predictable]
      fun p : (ι × Ω) × ι ↦ (min p.2 p.1.1, p.1.2) := by
  let : MeasurableSpace (ι × Ω) := ℱ.predictable
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) fun i A hA ↦ ?_
  · rw [MeasurableSpace.map_def]
    have h : (fun p : (ι × Ω) × ι ↦ (min p.2 p.1.1, p.1.2)) ⁻¹' ({⊥} ×ˢ A)
        = (univ ×ˢ A) ×ˢ {⊥} ∪ ({⊥} ×ˢ A) ×ˢ univ := by
      ext ⟨⟨t, ω⟩, s⟩
      simp only [mem_preimage, mem_prod, mem_singleton_iff, min_eq_bot, mem_union, mem_univ]
      tauto
    rw [h]
    have h_bot : MeasurableSet ({⊥} : Set ι) := Set.Iic_bot (α := ι) ▸ measurableSet_Iic
    exact ((measurableSet_predictable_univ_prod hA).prod h_bot).union
      ((measurableSet_predictable_singleton_bot_prod hA).prod .univ)
  · rw [MeasurableSpace.map_def]
    have h : (fun p : (ι × Ω) × ι ↦ (min p.2 p.1.1, p.1.2)) ⁻¹' (Ioi i ×ˢ A)
        = (Ioi i ×ˢ A) ×ˢ Ioi i := by
      ext ⟨⟨t, ω⟩, s⟩
      simp only [mem_preimage, mem_prod, mem_Ioi, lt_min_iff]
      tauto
    rw [h]
    exact (measurableSet_predictable_Ioi_prod hA).prod measurableSet_Ioi

/-- A strongly predictable process, as a function on `ι × Ω`, is strongly measurable for the
predictable σ-algebra. -/
theorem MeasureTheory.IsStronglyPredictable.stronglyMeasurable_uncurry {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] [TopologicalSpace E] {ℱ : Filtration ι m}
    {H : ι → Ω → E} (hH : IsStronglyPredictable ℱ H) :
    StronglyMeasurable[ℱ.predictable] (Function.uncurry H) := by
  rwa [IsStronglyPredictable] at hH

/-- A process which, as a function on `ι × Ω`, is strongly measurable for the predictable σ-algebra
is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.of_stronglyMeasurable_uncurry {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] [TopologicalSpace E] {ℱ : Filtration ι m}
    {H : ι → Ω → E} (hH : StronglyMeasurable[ℱ.predictable] (Function.uncurry H)) :
    IsStronglyPredictable ℱ H := by
  rwa [IsStronglyPredictable]

/-- Each time-section (path) `t ↦ H t ω` of a strongly predictable process is strongly measurable
in time. -/
theorem MeasureTheory.IsStronglyPredictable.stronglyMeasurable_path {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    [TopologicalSpace E] {ℱ : Filtration ι m} {H : ι → Ω → E}
    (hH : IsStronglyPredictable ℱ H) {ω : Ω} :
    StronglyMeasurable (fun t ↦ H t ω) :=
  (hH.mono ℱ.predictable_le_prod).of_uncurry_right

/-- The norm of a strongly predictable process is jointly measurable in time and in the sample
point. Applied to a difference of strongly predictable processes, this gives the joint measurability
of their distance. -/
theorem MeasureTheory.IsStronglyPredictable.measurable_eNorm {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    [TopologicalSpace E] [ContinuousENorm E] {ℱ : Filtration ι m} {H : ι → Ω → E}
    (hH : IsStronglyPredictable ℱ H) : Measurable fun p : ι × Ω ↦ ‖H p.1 p.2‖ₑ :=
  (hH.stronglyMeasurable_uncurry.mono ℱ.predictable_le_prod).eNorm

/-- Each time-section (path) of a strongly predictable process has measurable squared extended
norm `t ↦ ‖H t ω‖ₑ ^ 2`. -/
theorem MeasureTheory.IsStronglyPredictable.measurable_enorm_sq_path {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    [TopologicalSpace E] [ContinuousENorm E] {ℱ : Filtration ι m} {H : ι → Ω → E}
    (hH : IsStronglyPredictable ℱ H) {ω : Ω} :
    Measurable (fun t ↦ ‖H t ω‖ₑ ^ 2) :=
  hH.stronglyMeasurable_path.eNorm.pow_const 2

/-- Calendar time is measurable for the predictable sigma-algebra. -/
theorem MeasureTheory.Filtration.measurable_fst_predictable {ι Ω : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    (ℱ : Filtration ι m) : Measurable[ℱ.predictable] (Prod.fst : ι × Ω → ι) := by
  apply measurable_of_Ioi
  intro t
  simpa only [Set.prod_univ] using
    measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := t) MeasurableSet.univ

/-- A predictably measurable function, extended by zero outside a measurable set of times,
defines a strongly predictable process. In particular, the time predicate can impose a
deterministic maturity cutoff without any continuity assumption at maturity. -/
theorem Measurable.isStronglyPredictable_ite_zero {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Zero E]
    {ℱ : Filtration ι m} {f : ι × Ω → E} (hf : Measurable[ℱ.predictable] f)
    {P : ι → Prop} [DecidablePred P] (hP : MeasurableSet {t | P t}) :
    IsStronglyPredictable ℱ (fun t ω => if P t then f (t, ω) else 0) :=
  (hf.ite (hP.preimage ℱ.measurable_fst_predictable) measurable_const).stronglyMeasurable
