/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Strong measurability on products

Applying a jointly strongly measurable family of continuous linear maps to a.e. strongly
measurable data in the second coordinate gives an a.e. strongly measurable function on the
product. This supplies joint measurability for parameter-dependent operator integrals.

A jointly a.e. strongly measurable family of functions whose values lie almost everywhere in a
nonempty measurable set `s`, for almost every parameter, can be replaced by a jointly strongly
measurable family with all values in `s`, changing almost every member of the family only on a null
set
(`MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_uncurry_forall_mem`). For functions
on an open set with a norm bound almost everywhere, there is a jointly a.e. strongly measurable
replacement for which the bound holds at every point, for almost every parameter
(`MeasureTheory.AEStronglyMeasurable.exists_uncurry_forall_mem_norm_le`).
-/

public section

namespace MeasureTheory

variable {α β 𝕜 E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Applying a jointly strongly measurable family of continuous linear maps to a.e. strongly
measurable data in the second coordinate gives a jointly a.e. strongly measurable function. -/
theorem StronglyMeasurable.aestronglyMeasurable_prod_clm_apply
    {μ : Measure α} {ν : Measure β} {A : α → β → E →L[𝕜] F}
    (hA : StronglyMeasurable (Function.uncurry A)) {g : β → E}
    (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun z : α × β ↦ A z.1 z.2 (g z.2)) (μ.prod ν) := by
  exact hg.comp_snd.clm_apply_of_forall fun x ↦
    (continuous_eval_const x).comp_aestronglyMeasurable hA.aestronglyMeasurable

/-- Let `f a`, `a ∈ α`, be a jointly a.e. strongly measurable family of functions on `β`, and let
`s` be a nonempty measurable set such that, for almost every `a`, `f a b ∈ s` for almost every `b`.
Then there is a jointly strongly measurable family `g` with `g a b ∈ s` for every `a` and `b`, and
`f a = g a` almost everywhere for almost every `a`. -/
theorem AEStronglyMeasurable.exists_stronglyMeasurable_uncurry_forall_mem {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → β → X}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν)) {s : Set X} (hs : MeasurableSet s)
    (hne : s.Nonempty) (hmem : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f a b ∈ s) :
    ∃ g : α → β → X, StronglyMeasurable (Function.uncurry g) ∧ (∀ a b, g a b ∈ s) ∧
      ∀ᵐ a ∂μ, f a =ᵐ[ν] g a := by
  obtain ⟨g, hg, hgs, hfg⟩ := hf.exists_stronglyMeasurable_range_subset hs hne
    ((Measure.ae_prod_iff_ae_ae₀ (hf.aemeasurable.nullMeasurableSet_preimage hs)).2 hmem)
  exact ⟨Function.curry g, hg, fun a b ↦ hgs (a, b), Measure.ae_ae_of_ae_prod hfg⟩

/-- **Joint a.e. strong measurability of a bounded representative.** Let `f(t, ·)` be a family of
functions on an open set `Ω`, jointly a.e. strongly measurable in `(t, x)`, with `‖f(t, ·)‖ ≤ K`
almost everywhere on `Ω` for almost every `t`. Then there is a jointly a.e. strongly measurable
family `f'` with `‖f'(t, x)‖ ≤ K` at every point `x` of `Ω` for almost every `t`, such that
`f(t, ·) = f'(t, ·)` almost everywhere on `Ω` for almost every `t`. -/
theorem AEStronglyMeasurable.exists_uncurry_forall_mem_norm_le {T X G : Type*}
    [MeasurableSpace T] {ν : Measure T} [TopologicalSpace X] [MeasurableSpace X]
    {mu : Measure X} [SFinite mu] [mu.IsOpenPosMeasure]
    {Omega : TopologicalSpace.Opens X} [SeminormedAddGroup G] {f : T → X → G} {K : ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (ν.prod (mu.restrict Omega)))
    (hK : ∀ᵐ t ∂ν, ∀ᵐ x ∂mu.restrict Omega, ‖f t x‖ ≤ K) :
    ∃ f' : T → X → G, AEStronglyMeasurable (Function.uncurry f') (ν.prod (mu.restrict Omega)) ∧
      (∀ᵐ t ∂ν, ∀ x ∈ (Omega : Set X), ‖f' t x‖ ≤ K) ∧
      ∀ᵐ t ∂ν, f t =ᵐ[mu.restrict Omega] f' t := by
  borelize G
  obtain hempty | hne := (Omega : Set X).eq_empty_or_nonempty
  · exact ⟨f, hf, by simp [hempty], ae_of_all _ fun _ ↦ .rfl⟩
  obtain hK0 | hK0 := lt_or_ge K 0
  · -- On a nonempty `Ω` a negative bound cannot hold, so almost no parameter is left.
    have : (ae (mu.restrict Omega)).NeBot :=
      ae_restrict_neBot.2 (Omega.isOpen.measure_pos mu hne).ne'
    refine ⟨f, hf, hK.mono fun t ht ↦ ?_, ae_of_all _ fun _ ↦ .rfl⟩
    exact ht.exists.elim fun x hx ↦ absurd ((norm_nonneg _).trans hx) hK0.not_ge
  obtain ⟨f', hf', hf'_mem, hff'⟩ := hf.exists_stronglyMeasurable_uncurry_forall_mem
    (s := Metric.closedBall 0 K) Metric.isClosed_closedBall.measurableSet
    (Metric.nonempty_closedBall.2 hK0) (by simpa only [mem_closedBall_zero_iff] using hK)
  exact ⟨f', hf'.aestronglyMeasurable, ae_of_all _ fun t x _ ↦
    mem_closedBall_zero_iff.1 (hf'_mem t x), hff'⟩

end MeasureTheory
