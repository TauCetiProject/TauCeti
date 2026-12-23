/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Topology.MetricSpace.Kuratowski

/-!
# Absolutely continuous curves in pseudometric spaces

Mathlib defines `AbsolutelyContinuousOnInterval f a b` for maps `f : ℝ → X` into an arbitrary
pseudometric space, but states continuity (`AbsolutelyContinuousOnInterval.continuousOn`) and
bounded variation (`AbsolutelyContinuousOnInterval.boundedVariationOn`) only for maps into a
seminormed additive group. This file supplies both for an arbitrary pseudometric target, as needed
for curves in metric spaces which are not normed, such as spaces of probability measures with a
Wasserstein distance.

Both are transferred from the normed case along the Fréchet–Kuratowski embedding
`TauCeti.kuratowskiEmbedding` of a pseudometric space into the bounded continuous real functions
on it. This embedding is an isometry, so it preserves absolute continuity, continuity and
variation.

## Main results

* `AbsolutelyContinuousOnInterval.continuousOn'`: an absolutely continuous curve in a pseudometric
  space is continuous on its interval.
* `AbsolutelyContinuousOnInterval.aemeasurable_restrict_Ioc`: an absolutely continuous curve is
  almost everywhere measurable on its ordered half-open parameter interval for any measure.
* `AbsolutelyContinuousOnInterval.boundedVariationOn'`: an absolutely continuous curve in a
  pseudometric space has bounded variation on its interval.
* `AbsolutelyContinuousOnInterval.prodMk`: a pair of absolutely continuous curves is an absolutely
  continuous curve in the product.
* `LocallyLipschitz.absolutelyContinuousOnInterval`: a locally Lipschitz curve is absolutely
  continuous on every compact interval.
* `TauCeti.continuousOn_Ici_of_absolutelyContinuousOnInterval`: a curve absolutely continuous on
  every `[b, x]` is continuous on `[b, ∞)`.
-/

public section

open Set

namespace AbsolutelyContinuousOnInterval

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- An absolutely continuous curve in a pseudometric space is continuous on its interval. This
generalizes `AbsolutelyContinuousOnInterval.continuousOn` from seminormed groups to pseudometric
spaces. -/
theorem continuousOn' (hγ : AbsolutelyContinuousOnInterval γ a b) : ContinuousOn γ (uIcc a b) :=
  have he := TauCeti.isometry_kuratowskiEmbedding (γ a)
  he.isUniformInducing.isInducing.continuousOn_iff.2
    (he.lipschitzWith.comp_absolutelyContinuousOnInterval hγ).continuousOn

/-- An absolutely continuous curve in a pseudometric space is almost everywhere measurable on
its ordered half-open parameter interval, with respect to any measure on the parameter space. -/
theorem aemeasurable_restrict_Ioc [MeasurableSpace X] [BorelSpace X]
    {μ : MeasureTheory.Measure ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AEMeasurable γ (μ.restrict (Ioc a b)) :=
  (hγ.continuousOn'.mono (Ioc_subset_uIoc.trans uIoc_subset_uIcc)).aemeasurable measurableSet_Ioc

/-- An absolutely continuous curve in a pseudometric space has bounded variation on its interval.
This generalizes `AbsolutelyContinuousOnInterval.boundedVariationOn` from seminormed groups to
pseudometric spaces. -/
theorem boundedVariationOn' (hγ : AbsolutelyContinuousOnInterval γ a b) :
    BoundedVariationOn γ (uIcc a b) := by
  have he := TauCeti.isometry_kuratowskiEmbedding (γ a)
  have hvar : eVariationOn (TauCeti.kuratowskiEmbedding (γ a) ∘ γ) (uIcc a b) =
      eVariationOn γ (uIcc a b) := by
    simp only [eVariationOn, Function.comp_apply, he.edist_eq]
  rw [BoundedVariationOn, ← hvar]
  exact (he.lipschitzWith.comp_absolutelyContinuousOnInterval hγ).boundedVariationOn

/-- A pair of absolutely continuous curves in pseudometric spaces is an absolutely continuous curve
in their product. -/
theorem prodMk {Y : Type*} [PseudoMetricSpace Y] {δ : ℝ → Y}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hδ : AbsolutelyContinuousOnInterval δ a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (γ t, δ t)) a b := by
  unfold AbsolutelyContinuousOnInterval at hγ hδ ⊢
  refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (fun _ ↦ ?_)
    (by simpa using hγ.add hδ)
  rw [← Finset.sum_add_distrib]
  gcongr
  rw [Prod.dist_eq]
  exact max_le_add_of_nonneg dist_nonneg dist_nonneg

end AbsolutelyContinuousOnInterval

/-- A locally Lipschitz curve in a pseudometric space is absolutely continuous on every compact
interval. -/
theorem LocallyLipschitz.absolutelyContinuousOnInterval {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} (hf : LocallyLipschitz f) (a b : ℝ) : AbsolutelyContinuousOnInterval f a b :=
  (hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_uIcc).choose_spec.absolutelyContinuousOnInterval

namespace TauCeti

/-- A curve in a pseudometric space absolutely continuous on every interval `[b, x]` is continuous
on `[b, ∞)`. -/
theorem continuousOn_Ici_of_absolutelyContinuousOnInterval {X : Type*} [PseudoMetricSpace X]
    {b : ℝ} {γ : ℝ → X} (hγ : ∀ x, b ≤ x → AbsolutelyContinuousOnInterval γ b x) :
    ContinuousOn γ (Ici b) := fun x (hx : b ≤ x) ↦ by
  have hbx : b ≤ x + 1 := hx.trans (lt_add_one x).le
  have hc := (hγ (x + 1) hbx).continuousOn'
  rw [uIcc_of_le hbx] at hc
  exact (hc x ⟨hx, (lt_add_one x).le⟩).mono_of_mem_nhdsWithin
    (Ici_inter_Iic (a := b) ▸ inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one x)))

end TauCeti
