/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mutual singularity of images and products of measures

Measures whose images under one map are mutually singular are mutually singular
(`MeasureTheory.Measure.MutuallySingular.of_map`). So two laws on a space of paths are told apart by
any measurable functional of the path which tells its two laws apart.

Binary products of measures with s-finite second factors are mutually singular exactly when the
first factors or the second factors are (`MeasureTheory.Measure.mutuallySingular_prod_iff`).
Finite products of σ-finite measures are mutually singular exactly when the factors are at some
coordinate (`MeasureTheory.Measure.mutuallySingular_pi_iff`).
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

/-- Finite products of σ-finite measures are mutually singular exactly when the two factors at some
coordinate are mutually singular. -/
@[simp]
theorem mutuallySingular_pi_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] : Measure.pi μ ⟂ₘ Measure.pi ν ↔ ∃ i, μ i ⟂ₘ ν i := by
  constructor
  · -- If no two factors are mutually singular, the product of the measures `μ i ⊓ ν i` is a nonzero
    -- measure below both products.
    contrapose!
    intro h hs
    have (i : ι) : SigmaFinite (μ i ⊓ ν i) := sigmaFinite_of_le (μ i) inf_le_left
    have h0 : Measure.pi (fun i ↦ μ i ⊓ ν i) = 0 :=
      le_bot_iff.1 (hs.disjoint (pi_mono fun _ ↦ inf_le_left) (pi_mono fun _ ↦ inf_le_right))
    rw [← measure_univ_eq_zero, pi_univ, Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, -, hi⟩ := h0
    exact h i (mutuallySingular_iff_disjoint.2 (disjoint_iff.2 (measure_univ_eq_zero.1 hi)))
  · rintro ⟨i, s, hs, hμ, hν⟩
    exact ⟨Function.eval i ⁻¹' s, measurable_pi_apply i hs,
      (quasiMeasurePreserving_eval μ i).preimage_null hμ,
      (quasiMeasurePreserving_eval ν i).preimage_null hν⟩

end MeasureTheory.Measure
