/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Strong measurability: continuous maps, exponentials, local homeos, and finite-support approx

A continuous function from a space with the Borel `σ`-algebra to a pseudo-metrizable space is
strongly measurable as soon as its range lies in a compact set, since the range is then separable.
No countability assumption on the domain is needed.

Also provides `MeasureTheory.StronglyMeasurable.exp_I_mul_add` for the strong measurability of
`ω ↦ Complex.exp (Complex.I * α * (f ω : ℂ) + b)` when `f` is real-valued and strongly measurable.

Strong measurability also descends along a surjective local homeomorphism out of a Lindelöf
space: a function on its codomain is strongly measurable exactly when its composite with the local
homeomorphism is. Extending an `mΩ`-strongly measurable function by zero outside a set `T` gives
an `mProd`-strongly measurable function on `ι × Ω` whenever `T ×ˢ A` is `mProd`-measurable for all
`mΩ`-measurable `A`.

Finite-support approximation transfers between strongly measurable functions whenever
convergence of the constant zero sequence to the first implies convergence to the second.

## Main results

* `Continuous.stronglyMeasurable_of_range_subset_isCompact`: a continuous function whose range
  lies in a compact set is strongly measurable.
* `MeasureTheory.StronglyMeasurable.exp_I_mul_add`: complex exponential of a strongly measurable
  real function scaled by `I * α` and shifted by `b : ℂ`.
* `IsLocalHomeomorph.stronglyMeasurable_comp_iff`: `g ∘ f` is strongly measurable exactly when
  `g` is, for a surjective local homeomorphism `f` out of a Lindelöf space.
* `MeasureTheory.StronglyMeasurable.indicator_prod`: extending an `mΩ`-strongly measurable
  function by zero outside a set `T` preserves strong measurability on `ι × Ω` when measurable
  rectangles `T ×ˢ A` are `mProd`-measurable.
* `MeasureTheory.FinStronglyMeasurable.of_tendsto_const_zero`: transfer finite-support
  approximation using convergence of constant zero sequences.
* `Finset.stronglyMeasurable_sup'` and `Finset.stronglyMeasurable_fun_sup'`: finite nonempty
  suprema preserve strong measurability.
-/

public section

open MeasureTheory TopologicalSpace

open scoped Topology

/-- A continuous function whose range lies in a compact set is strongly measurable, without any
countability assumption on the domain. -/
theorem Continuous.stronglyMeasurable_of_range_subset_isCompact {X Z : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {u : X → Z} (hu : Continuous u) {s : Set Z} (hs : IsCompact s)
    (hus : ∀ x, u x ∈ s) : StronglyMeasurable u := by
  borelize Z
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨hu.measurable, ?_⟩
  exact (hs.isSeparable).mono (Set.range_subset_iff.2 hus)

/-- For a surjective local homeomorphism `f` out of a Lindelöf space, a map `g` out of the
codomain of `f` is strongly measurable exactly when `g ∘ f` is. -/
theorem IsLocalHomeomorph.stronglyMeasurable_comp_iff {α β γ : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [LindelofSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [TopologicalSpace γ] [PseudoMetrizableSpace γ]
    {f : α → β} (hf : IsLocalHomeomorph f) (hsurj : Function.Surjective f) {g : β → γ} :
    StronglyMeasurable (g ∘ f) ↔ StronglyMeasurable g := by
  borelize γ
  simp only [stronglyMeasurable_iff_measurable_separable, hf.measurable_comp_iff hsurj,
    hsurj.range_comp]

/-- A complex exponential of a real strongly measurable function `f` scaled by `I * α` and shifted
by a constant `b : ℂ` is strongly measurable. -/
theorem MeasureTheory.StronglyMeasurable.exp_I_mul_add {Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (α : ℂ) (b : ℂ) :
    StronglyMeasurable[m] (fun ω ↦ Complex.exp (Complex.I * α * (f ω : ℂ) + b)) :=
  Complex.continuous_exp.comp_stronglyMeasurable <| (stronglyMeasurable_const.mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hf)).add stronglyMeasurable_const

/-- Extending an `mΩ`-strongly measurable function `a` by zero outside a set `T` yields an
`mProd`-strongly measurable function on `ι × Ω`, provided every `mΩ`-measurable rectangle `T ×ˢ A`
is `mProd`-measurable. -/
theorem MeasureTheory.StronglyMeasurable.indicator_prod
    {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {mProd : MeasurableSpace (ι × Ω)}
    [TopologicalSpace E] [Zero E] {a : Ω → E} (ha : StronglyMeasurable[mΩ] a)
    {T : Set ι} (hT : ∀ ⦃A : Set Ω⦄, MeasurableSet[mΩ] A → MeasurableSet[mProd] (T ×ˢ A)) :
    StronglyMeasurable[mProd] (fun p : ι × Ω ↦ T.indicator (fun _ ↦ a p.2) p.1) := by
  classical
  let S : Set (ι × Ω) := T ×ˢ Set.univ
  have hS : MeasurableSet[mProd] S := hT MeasurableSet.univ
  have hproj : @Measurable S Ω inferInstance mΩ (fun p : S ↦ p.val.2) := by
    intro A hA
    refine ⟨T ×ˢ A, hT hA, ?_⟩
    ext p
    simp [S, p.property.1]
  simpa [S, Set.indicator_apply] using
    (ha.comp_measurable hproj).dite (stronglyMeasurable_const (b := (0 : E))) hS

namespace MeasureTheory

open Filter Set

/-- A strongly measurable function is finitely strongly measurable if convergence of the
constant zero sequence to a finitely strongly measurable function implies convergence to it.
This transfers finite-support approximation without any separation assumption on the spaces. -/
theorem FinStronglyMeasurable.of_tendsto_const_zero {α X G : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace X] [TopologicalSpace G] [Zero X] [Zero G]
    {u : α → X} (hu : FinStronglyMeasurable u μ) {v : α → G}
    (hv : StronglyMeasurable v)
    (hzero : ∀ t, Tendsto (fun _ : ℕ ↦ (0 : X)) atTop (𝓝 (u t)) →
      Tendsto (fun _ : ℕ ↦ (0 : G)) atTop (𝓝 (v t))) :
    FinStronglyMeasurable v μ := by
  classical
  -- Outside the union of the approximants’ supports, zero converges to the input.
  let s := ⋃ n, Function.support (hu.approx n)
  have hs : MeasurableSet s := .iUnion fun n ↦ (hu.approx n).measurableSet_support
  have hμs : SigmaFinite (μ.restrict s) := by
    refine ⟨⟨⟨fun n ↦ sᶜ ∪ Function.support (hu.approx n), fun _ ↦ trivial,
      fun n ↦ ?_, ?_⟩⟩⟩
    · rw [Measure.restrict_apply' hs, Set.union_inter_distrib_right,
        Set.compl_inter_self s, Set.empty_union]
      exact (measure_mono Set.inter_subset_left).trans_lt (hu.fin_support_approx n)
    · rw [← Set.union_iUnion]
      exact Set.compl_union_self s
  have hv' := (hv.indicator hs).finStronglyMeasurable_of_set_sigmaFinite hs
    (fun t ht ↦ Set.indicator_of_notMem ht _) hμs
  refine ⟨fun n ↦ (hv'.approx n).restrict s, fun n ↦ ?_, fun t ↦ ?_⟩
  · refine (measure_mono ?_).trans_lt (hv'.fin_support_approx n)
    intro t ht
    by_cases hts : t ∈ s
    · simpa [SimpleFunc.restrict_apply _ hs, hts, Function.mem_support] using ht
    · simp [SimpleFunc.restrict_apply _ hs, hts, Function.mem_support] at ht
  · by_cases hts : t ∈ s
    · simpa [SimpleFunc.restrict_apply _ hs, hts] using hv'.tendsto_approx t
    · have hut : ∀ n, hu.approx n t = 0 := by
        intro n
        by_contra hn
        exact hts (Set.mem_iUnion.2 ⟨n, hn⟩)
      have ht := hzero t (by simpa only [hut] using hu.tendsto_approx t)
      simpa [SimpleFunc.restrict_apply _ hs, hts] using ht

end MeasureTheory

section Order

/-- The supremum of a nonempty finite family of strongly measurable functions is strongly
measurable. -/
@[fun_prop]
theorem _root_.Finset.stronglyMeasurable_sup' {α β ι : Type*} {_ : MeasurableSpace α}
    [TopologicalSpace β] [SemilatticeSup β] [ContinuousSup β] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → β} (hf : ∀ i ∈ s, StronglyMeasurable (f i)) : StronglyMeasurable (s.sup' hs f) :=
  s.sup'_induction (p := fun g ↦ StronglyMeasurable g) hs f (fun _ ha _ hb ↦ ha.sup hb) hf

/-- The pointwise supremum of a nonempty finite family of strongly measurable functions is strongly
measurable. -/
@[fun_prop]
theorem _root_.Finset.stronglyMeasurable_fun_sup' {α β ι : Type*} {_ : MeasurableSpace α}
    [TopologicalSpace β] [SemilatticeSup β] [ContinuousSup β] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → β} (hf : ∀ i ∈ s, StronglyMeasurable (f i)) :
    StronglyMeasurable fun a ↦ s.sup' hs fun i ↦ f i a := by
  simpa only [← Finset.sup'_apply] using s.stronglyMeasurable_sup' hs hf

end Order

end
