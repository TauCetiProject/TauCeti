/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint measurability of functions transported by a family of maps

Let `ψ t`, `t ∈ [a, b]`, be a jointly continuous family of injective measure-preserving maps of a
Polish space, and let `ω t ∘ ψ t = ω₀` for an a.e. strongly measurable `ω₀`. Then the function
`(t, x) ↦ ω t x` is a.e. strongly measurable on `(a, b) × E` for the product of Lebesgue measure
and the invariant measure (`TauCeti.aestronglyMeasurable_uncurry_of_apply_eq`): the map
`(t, x) ↦ (t, ψ t x)` is a measurable embedding that preserves the product measure, and it carries
`(t, x) ↦ ω₀ x` to `(t, x) ↦ ω t x`. For the flow of a divergence-free field this is the joint
measurability of a quantity transported by the flow, such as the vorticity of a two-dimensional
Euler flow.
-/

public section

open Function MeasureTheory Set

namespace TauCeti

variable {E β : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [SFinite μ] [TopologicalSpace β]

/-- A function carried by a jointly continuous family of injective measure-preserving maps
`ψ t`, `t ∈ [a, b]`, from an a.e. strongly measurable `ω₀`, `ω t (ψ t x) = ω₀ x`, is jointly a.e.
strongly measurable on `(a, b) × E`: the map `(t, x) ↦ (t, ψ t x)` is a measurable embedding
preserving the product measure. -/
theorem aestronglyMeasurable_uncurry_of_apply_eq {ψ : ℝ → E → E} {ω : ℝ → E → β} {ω₀ : E → β}
    {a b : ℝ} (hab : a ≤ b) (hψc : ContinuousOn (uncurry ψ) (Icc a b ×ˢ univ))
    (hinj : ∀ t ∈ Icc a b, Injective (ψ t)) (hmp : ∀ t ∈ Icc a b, MeasurePreserving (ψ t) μ μ)
    (hω₀ : AEStronglyMeasurable ω₀ μ) (hω : ∀ t ∈ Icc a b, ∀ x, ω t (ψ t x) = ω₀ x) :
    AEStronglyMeasurable (uncurry ω) ((volume.restrict (Ioo a b)).prod μ) := by
  -- Clamp the time to `[a, b]`, so that the map `(t, x) ↦ (t, ψ (c t) x)` is continuous.
  set c : ℝ → ℝ := fun t ↦ max a (min t b)
  have hc (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hct (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    simp only [c, min_eq_left ht.2, max_eq_right ht.1]
  have hg : Continuous fun q : ℝ × E ↦ ψ (c q.1) q.2 :=
    hψc.comp_continuous ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
      continuous_snd) fun q ↦ ⟨hc q.1, mem_univ _⟩
  set F : ℝ × E → ℝ × E := fun q ↦ (q.1, ψ (c q.1) q.2)
  have hFi : Injective F := fun p q hpq ↦ by
    simp only [F, Prod.mk.injEq] at hpq
    obtain ⟨h₁, h₂⟩ := hpq
    rw [h₁] at h₂
    exact Prod.ext h₁ (hinj _ (hc q.1) h₂)
  have hFm : MeasurePreserving F ((volume.restrict (Ioo a b)).prod μ)
      ((volume.restrict (Ioo a b)).prod μ) :=
    (MeasurePreserving.id _).skew_product (g := fun t ↦ ψ (c t)) hg.measurable
      (ae_of_all _ fun t ↦ (hmp _ (hc t)).map_eq)
  refine (hFm.aestronglyMeasurable_comp_iff
    ((continuous_fst.prodMk hg).measurableEmbedding hFi)).1 ?_
  refine (hω₀.comp_snd).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with q hq
  simp only [comp_apply, F, uncurry_apply_pair, hct q.1 (Ioo_subset_Icc_self hq),
    hω q.1 (Ioo_subset_Icc_self hq)]

end TauCeti
