/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Pullbacks of measures and injectivity of pushforwards

Pulling a measure back along a measurable embedding `g` and then along an arbitrary map `f` is the
same as pulling it back along `g ∘ f`. Mathlib's `MeasureTheory.Measure.comap_comap` needs a
measurable-image hypothesis on `f`; strengthening `g` to a measurable embedding removes every
hypothesis on `f`, which allows iterated pullbacks along maps such as arbitrary subtype inclusions.

A measure that is finite on compact sets restricts to a finite measure on every compact subspace,
such as a closed ball of a proper space.

Pushforward along a map that induces the domain measurable space is injective on measures
(`MeasureTheory.Measure.map_injective_of_comap`). This lets equalities of laws be pulled back
along maps such as the underlying-measure map of point measures. In particular this holds for
topologically inducing maps between Borel spaces, such as the inclusion of a uniform space in its
completion (`MeasureTheory.Measure.map_injective_of_isInducing`).

If such a map is moreover injective and its range has full measure for `μ`, then pushing forward
the pullback of `μ` recovers `μ` (`MeasureTheory.Measure.map_comap_of_ae_mem_range`). The range need
not be measurable, so the map need not be a measurable embedding. This applies, for example, to the
inclusion of a Tychonoff space in its Stone–Čech compactification.

## Main declarations

* `MeasurableEmbedding.measurePreserving_comap` gives a measure on the source of a measurable
  embedding whose range has full measure. Its pushforward is the given measure.

* `MeasurableEmbedding.comap_comap`: `(μ.comap g).comap f = μ.comap (g ∘ f)` for a measurable
  embedding `g` and any `f`.
* `MeasureTheory.Measure.map_injective_of_comap`: pushforward is injective on measures along a
  map inducing the measurable space of its domain.
* `MeasureTheory.Measure.map_injective_of_isInducing`: pushforward is injective on measures along
  a topologically inducing map between Borel spaces.
* `MeasureTheory.Measure.map_comap_of_ae_mem_range`: `(μ.comap f).map f = μ` for an injective map
  `f` inducing the measurable space of its domain, if `μ`-almost every point lies in its range.
* `MeasureTheory.Measure.map_comap_eq_comap_of_image_preimage`: a map `e` preserves the pullback of
  `μ` along `f` if `f` intertwines it with a map that preserves `μ`.
* `MeasureTheory.Measure.isFiniteMeasure_comap_subtypeVal`: the pullback of a measure finite on
  compact sets to a compact subspace is finite.
-/

public section

open MeasureTheory Set

namespace MeasurableEmbedding

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {g : β → γ}

/-- If the range of a measurable embedding has full measure, the embedding preserves
the pullback measure on the source and the given measure on the target. -/
theorem measurePreserving_comap {μ : Measure γ} (hg : MeasurableEmbedding g)
    (h : ∀ᵐ y ∂μ, y ∈ range g) : MeasurePreserving g (μ.comap g) μ := by
  refine ⟨hg.measurable, ?_⟩
  rw [hg.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem h

/-- Pulling a measure back along a measurable embedding `g` and then along an arbitrary map `f`
agrees with pulling it back along `g ∘ f`, with no injectivity or measurable-image assumption on
`f` (unlike `MeasureTheory.Measure.comap_comap`). -/
theorem comap_comap (hg : MeasurableEmbedding g) (f : α → β) (μ : Measure γ) :
    (μ.comap g).comap f = μ.comap (g ∘ f) := by
  have himg : ∀ A : Set β, MeasurableSet A → NullMeasurableSet (g '' A) μ :=
    fun A hA => (hg.measurableSet_image' hA).nullMeasurableSet
  have hqmp : QuasiMeasurePreserving g (μ.comap g) μ :=
    ⟨hg.measurable.aemeasurable, by
      rw [hg.map_comap]
      exact Measure.restrict_le_self.absolutelyContinuous⟩
  by_cases hR : Function.Injective f ∧
      ∀ A : Set α, MeasurableSet A → NullMeasurableSet ((g ∘ f) '' A) μ
  · have hL : ∀ A : Set α, MeasurableSet A → NullMeasurableSet (f '' A) (μ.comap g) := by
      intro A hA
      have : f '' A = g ⁻¹' ((g ∘ f) '' A) := by
        rw [image_comp, preimage_image_eq _ hg.injective]
      rw [this]
      exact (hR.2 A hA).preimage hqmp
    ext A hA
    rw [Measure.comap_apply₀ _ _ hR.1 hL hA.nullMeasurableSet,
      Measure.comap_apply₀ _ _ (hg.injective.comp hR.1) hR.2 hA.nullMeasurableSet,
      Measure.comap_apply₀ _ _ hg.injective himg (hL A hA), image_comp]
  · rw [Measure.comap_undef (f := g ∘ f) fun h => hR ⟨h.1.of_comp, h.2⟩]
    refine Measure.comap_undef fun h => hR ⟨h.1, fun A hA => ?_⟩
    have := Measure.NullMeasurableSet.image _ _ hg.injective himg (h.2 A hA)
    rwa [image_comp]

end MeasurableEmbedding

namespace MeasureTheory.Measure

/-- Pushing forward along a map that induces the domain measurable space is injective on
measures. Neither injectivity of the map nor measurability of its range is required. -/
theorem map_injective_of_comap {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {f : α → β} (hf : mα = mβ.comap f) :
    Function.Injective (Measure.map f) := by
  have hmeas : Measurable f := Measurable.of_comap_le hf.ge
  intro μ ν h
  ext s hs
  have hs' : MeasurableSet[mβ.comap f] s := hf ▸ hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs'
  simpa only [map_apply hmeas ht] using congrArg (fun Q ↦ Q t) h

/-- Pushing forward along a topologically inducing map between Borel spaces is injective on
measures. Neither injectivity of the map nor measurability of its range is required. -/
theorem map_injective_of_isInducing {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {f : α → β}
    (hf : Topology.IsInducing f) : Function.Injective (Measure.map f) := by
  refine map_injective_of_comap ?_
  rw [BorelSpace.measurable_eq (X := α), BorelSpace.measurable_eq (X := β), hf.comap_borel]

/-- If an injective map `f` induces the measurable space of its domain and `μ`-almost every point
lies in the range of `f`, then pushing forward the pullback of `μ` along `f` recovers `μ`. Unlike
in `MeasurableEmbedding.measurePreserving_comap`, the range of `f` need not be measurable. -/
theorem map_comap_of_ae_mem_range {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {f : α → β} (hf : mα = mβ.comap f) (hinj : Function.Injective f)
    {μ : Measure β} (h : ∀ᵐ y ∂μ, y ∈ range f) : (μ.comap f).map f = μ := by
  have hmeas : Measurable f := Measurable.of_comap_le hf.ge
  -- A measurable set of `α` is the trace of a measurable set on the conull range of `f`.
  have himage (s : Set α) (hs : MeasurableSet s) : NullMeasurableSet (f '' s) μ := by
    rw [hf] at hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    rw [image_preimage_eq_inter_range]
    exact ht.nullMeasurableSet.inter
      (nullMeasurableSet_univ.congr (Filter.eventuallyEqSet_univ.2 h).symm)
  ext t ht
  rw [map_apply hmeas ht, comap_apply₀ _ _ hinj himage (hmeas ht).nullMeasurableSet,
    image_preimage_eq_inter_range]
  exact measure_inter_conull (mem_ae_iff.1 h)

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ : Measure α}
  [IsFiniteMeasureOnCompacts μ]

/-- The pullback of a measure that is finite on compact sets to a compact subspace is finite. -/
instance isFiniteMeasure_comap_subtypeVal {s : Set α} [CompactSpace s] :
    IsFiniteMeasure (μ.comap ((↑) : s → α)) :=
  ⟨(comap_apply_le _ _ nullMeasurableSet_univ).trans_lt (by
    rw [image_univ, Subtype.range_coe]
    exact (isCompact_iff_compactSpace.2 ‹_›).measure_lt_top)⟩

/-- Let `f : α → β` intertwine `e : α → α` with a map `φ : β → β` that preserves `μ`, in the sense
that `f '' (e ⁻¹' s) = φ ⁻¹' (f '' s)` for every measurable set `s`. Then `e` preserves the pullback
of `μ` along `f`. No hypothesis on `f` is needed for the pullback to be defined: otherwise it is the
zero measure. -/
theorem map_comap_eq_comap_of_image_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {f : α → β} {e : α → α} {φ : β → β} (he : Measurable e)
    (hφ : AEMeasurable φ μ) (hμ : μ.map φ = μ)
    (h : ∀ s, MeasurableSet s → f '' (e ⁻¹' s) = φ ⁻¹' (f '' s)) :
    (μ.comap f).map e = μ.comap f := by
  -- Adapted from Mathlib's `Measure.IsMulLeftInvariant.comap`; the new case is the undefined
  -- pullback.
  by_cases hc : Function.Injective f ∧ ∀ s, MeasurableSet s → NullMeasurableSet (f '' s) μ
  · ext s hs
    rw [Measure.map_apply he hs,
      Measure.comap_apply₀ _ _ hc.1 hc.2 (hs.preimage he).nullMeasurableSet,
      Measure.comap_apply₀ _ _ hc.1 hc.2 hs.nullMeasurableSet, h s hs,
      ← Measure.map_apply₀ hφ (hμ.symm ▸ hc.2 s hs), hμ]
  · rw [Measure.comap_undef hc, Measure.map_zero]

end MeasureTheory.Measure
