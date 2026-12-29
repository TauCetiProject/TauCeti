/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import TauCeti.MeasureTheory.Measure.Map.Basic

/-!
# Laws under a change of measure

Let `f` be a map on a measure space `(α, μ)` and `D` a density. This file compares a measure `κ`
with the pushforward `μ.map f` when `κ` is the pushforward along `f` of the measure `μ` with
density `D`.

The two criteria are for a dichotomy, as in the Cameron–Martin theorem: `κ ≠ 0` has such a density
if a condition `p` holds, and is mutually singular with `μ.map f` otherwise. If `f` is almost
everywhere measurable, `p` is then equivalent to `κ ≪ μ.map f`. If the density is almost everywhere
measurable and almost everywhere nonzero, `p` is equivalent to mutual absolute continuity of `κ` and
`μ.map f`, for any map `f`.

## Main results

* `MeasureTheory.Measure.absolutelyContinuous_map_iff_of_mutuallySingular`: the criterion for
  `κ ≪ μ.map f`, for `κ ≠ 0`, an almost everywhere measurable map `f` and any density.
* `MeasureTheory.Measure.equiv_map_iff_of_mutuallySingular`: the criterion for
  mutual absolute continuity, for `κ ≠ 0`, any map `f` and an almost everywhere measurable and
  almost everywhere nonzero density.
* `MeasureTheory.Measure.map_mul_const_eq_map_withDensity_of_not_aemeasurable` and
  `MeasureTheory.Measure.map_add_const_eq_map_withDensity_of_not_aemeasurable`: if a map `f`
  to a group with measurable translations is not almost everywhere measurable, the pushforward of
  `μ` along a right translate of `f` is the pushforward along `f` of `μ` with any almost everywhere
  measurable and almost everywhere nonzero density. Both are the default value of `Measure.map`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}

/-- Let `f` be a map to a group with measurable translations. If `f` is not almost everywhere
measurable, the pushforward of `μ` along a right translate of `f` and the pushforward along `f` of
`μ` with an almost everywhere measurable and almost everywhere nonzero density are equal: both are
the default value of `Measure.map`. -/
@[to_additive /-- Let `f` be a map to an additive group with measurable translations. If `f` is not
almost everywhere measurable, the pushforward of `μ` along a right translate of `f` and the
pushforward along `f` of `μ` with an almost everywhere measurable and almost everywhere nonzero
density are equal: both are the default value of `Measure.map`. -/]
theorem map_mul_const_eq_map_withDensity_of_not_aemeasurable {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] {f : α → G} (hf : ¬AEMeasurable f μ) (c : G)
    {D : α → ℝ≥0∞} (hD : AEMeasurable D μ) (hD0 : ∀ᵐ x ∂μ, D x ≠ 0) :
    μ.map (fun x ↦ f x * c) = (μ.withDensity D).map f :=
  map_eq_map_of_not_aemeasurable
    (fun h ↦ hf ((measurableEmbedding_mulRight c).aemeasurable_comp_iff.1 h))
    fun h ↦ hf (h.mono_ac (withDensity_absolutelyContinuous' hD hD0))

variable {κ : Measure β} [NeZero κ] {f : α → β} {p : Prop}

/-- Let `f` be almost everywhere measurable, and let `κ` be a nonzero measure that is mutually
singular with `μ.map f` unless `p` holds, and that is the pushforward along `f` of `μ` with some
density if `p` holds. Then `κ` is absolutely continuous with respect to `μ.map f` if and only if `p`
holds. The density need not be measurable. -/
theorem absolutelyContinuous_map_iff_of_mutuallySingular (hf : AEMeasurable f μ)
    (hs : ¬p → κ ⟂ₘ μ.map f) (hd : p → ∃ D : α → ℝ≥0∞, κ = (μ.withDensity D).map f) :
    κ ≪ μ.map f ↔ p := by
  refine ⟨fun hac ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hp
    exact NeZero.ne κ (eq_zero_of_absolutelyContinuous_of_mutuallySingular hac (hs hp))
  · obtain ⟨D, rfl⟩ := hd hp
    exact (withDensity_absolutelyContinuous μ D).map_of_aemeasurable hf

/-- Let `κ` be a nonzero measure that is mutually singular with `μ.map f` unless `p` holds, and that
is the pushforward along `f` of `μ` with an almost everywhere measurable and almost everywhere
nonzero density if `p` holds. Then `κ` and `μ.map f` are mutually absolutely continuous if and only
if `p` holds. The map `f` need not be almost everywhere measurable. -/
theorem equiv_map_iff_of_mutuallySingular (hs : ¬p → κ ⟂ₘ μ.map f)
    (hd : p → ∃ D : α → ℝ≥0∞, AEMeasurable D μ ∧ (∀ᵐ x ∂μ, D x ≠ 0) ∧
      κ = (μ.withDensity D).map f) :
    (κ ≪ μ.map f ∧ μ.map f ≪ κ) ↔ p := by
  refine ⟨fun hac ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hp
    exact NeZero.ne κ (eq_zero_of_absolutelyContinuous_of_mutuallySingular hac.1 (hs hp))
  · obtain ⟨D, hD, hD0, rfl⟩ := hd hp
    have hμ := withDensity_absolutelyContinuous' hD hD0
    by_cases hf : AEMeasurable f μ
    · have hD' := withDensity_absolutelyContinuous μ D
      exact ⟨hD'.map_of_aemeasurable hf, hμ.map_of_aemeasurable (hf.mono_ac hD')⟩
    · rw [map_eq_map_of_not_aemeasurable hf fun h ↦ hf (h.mono_ac hμ)]
      exact ⟨.rfl, .rfl⟩

end MeasureTheory.Measure
