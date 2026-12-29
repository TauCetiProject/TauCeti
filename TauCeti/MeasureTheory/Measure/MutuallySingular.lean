/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Mutual singularity of images and products of measures

Measures whose images under one map are mutually singular are mutually singular
(`MeasureTheory.Measure.MutuallySingular.of_map`). So two laws on a space of paths are told apart by
any measurable functional of the path which tells its two laws apart.

Binary products of measures with s-finite second factors are mutually singular exactly when the
first factors or the second factors are (`MeasureTheory.Measure.mutuallySingular_prod_iff`).
-/

public section

namespace MeasureTheory.Measure.MutuallySingular

/-- Two measures are mutually singular if their images under one map are. -/
theorem of_map {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ ν : Measure α} {f : α → β} (hμ : AEMeasurable f μ)
    (hν : AEMeasurable f ν) (h : μ.map f ⟂ₘ ν.map f) : μ ⟂ₘ ν := by
  obtain ⟨s, hs, h₁, h₂⟩ := h
  rw [Measure.map_apply_of_aemeasurable hμ hs] at h₁
  rw [Measure.map_apply_of_aemeasurable hν hs.compl] at h₂
  exact .mk h₁ h₂ (by simp)

end MeasureTheory.Measure.MutuallySingular

namespace MeasureTheory.Measure

/-- Binary products of measures with s-finite second factors are mutually singular exactly when the
first factors or the second factors are mutually singular. -/
@[simp]
theorem mutuallySingular_prod_iff {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ ν : Measure α} {μ' ν' : Measure β} [SFinite μ'] [SFinite ν'] :
    μ.prod μ' ⟂ₘ ν.prod ν' ↔ μ ⟂ₘ ν ∨ μ' ⟂ₘ ν' := by
  constructor
  · rintro ⟨s, hs, hμ, hν⟩
    rw [measure_prod_null hs] at hμ
    rw [measure_prod_null hs.compl] at hν
    refine or_iff_not_imp_right.2 fun h ↦ ?_
    -- The sections of `s` over a point cannot separate `μ'` from `ν'`, so the points whose section
    -- is not `μ'`-null separate `μ` from `ν`.
    refine ⟨{x | μ' (Prod.mk x ⁻¹' s) = 0}ᶜ,
      (measurable_measure_prodMk_left hs (measurableSet_singleton 0)).compl, hμ, ?_⟩
    rw [compl_compl]
    refine measure_mono_null ?_ (ae_iff.1 hν)
    exact fun x hx hx' ↦ h ⟨_, measurable_prodMk_left hs, hx, hx'⟩
  · rintro (⟨s, hs, hμ, hν⟩ | ⟨s, hs, hμ, hν⟩)
    · refine ⟨s ×ˢ Set.univ, hs.prod .univ, by simp [hμ], ?_⟩
      simp [Set.compl_prod_eq_union, hν]
    · refine ⟨Set.univ ×ˢ s, MeasurableSet.univ.prod hs, by simp [hμ], ?_⟩
      simp [Set.compl_prod_eq_union, hν]

end MeasureTheory.Measure
