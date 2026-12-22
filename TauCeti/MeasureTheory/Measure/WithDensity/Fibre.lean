/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib

/-!
# Distributions under a product disintegration with constant fibre mass

If `T : X × Y → Z` transports a product measure to `μ`, weighting `μ` and then evaluating a
function constant on each `Y`-slice of `T` only changes the law by the mass of the weight along
that slice (`MeasureTheory.MeasurePreserving.identDistrib_withDensity_of_lintegral`). In
particular a constant fibre mass gives a scalar multiple of the unweighted law
(`MeasureTheory.MeasurePreserving.identDistrib_withDensity_of_lintegral_const`).
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

/-- Suppose `T` unfolds `μ` into `m × ν`, and `f (T (x, y)) = g x`. Under a density `β` on `μ`,
`f` has the same distribution as `g` under `m` weighted by the integrals of `β` along the slices
of `T`. -/
theorem identDistrib_withDensity_of_lintegral {X Y Z E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace E]
    {m : Measure X} {ν : Measure Y} [SFinite ν] {μ : Measure Z}
    {T : X × Y → Z} (hT : MeasurePreserving T (m.prod ν) μ)
    {β : Z → ℝ≥0∞} (hβ : Measurable β)
    {f : Z → E} {g : X → E} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ᵐ p ∂m.prod ν, f (T p) = g p.1) :
    IdentDistrib f g (μ.withDensity β) (m.withDensity fun x ↦ ∫⁻ y, β (T (x, y)) ∂ν) := by
  have hc : Measurable fun x ↦ ∫⁻ y, β (T (x, y)) ∂ν :=
    (hβ.comp hT.measurable).lintegral_prod_right'
  refine ⟨hf.aemeasurable, hg.aemeasurable, ext_of_lintegral _ fun φ hφ ↦ ?_⟩
  have hmf : Measurable (fun z ↦ φ (f z)) := hφ.comp hf
  rw [lintegral_map hφ hf, lintegral_map hφ hg,
    lintegral_withDensity_eq_lintegral_mul _ hβ hmf,
    ← hT.lintegral_comp (hβ.mul hmf)]
  calc
    _ = ∫⁻ p, β (T p) * φ (g p.1) ∂m.prod ν :=
      lintegral_congr_ae (hfg.mono fun p hp ↦ by simp only [Pi.mul_apply, hp])
    _ = ∫⁻ x, (∫⁻ y, β (T (x, y)) ∂ν) * φ (g x) ∂m := by
      have hm : Measurable (fun p ↦ β (T p) * φ (g p.1)) :=
        (hβ.comp hT.measurable).mul ((hφ.comp hg).comp measurable_fst)
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      have hs : Measurable (fun y ↦ β (T (x, y))) :=
        (hβ.comp hT.measurable).comp (measurable_const.prodMk measurable_id)
      exact lintegral_mul_const (φ (g x)) hs
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hc (hφ.comp hg)).symm

/-- Suppose `T` unfolds `μ` into `m × ν`, and `f (T (x, y)) = g x`. Under a density `β` on `μ`
whose integral along the slices of `T` is constantly `c`, `f` has the same distribution as `g`
under `c • m`. The identity also holds for zero or infinite fibre mass. -/
theorem identDistrib_withDensity_of_lintegral_const {X Y Z E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace E]
    {m : Measure X} {ν : Measure Y} [SFinite ν] {μ : Measure Z}
    {T : X × Y → Z} (hT : MeasurePreserving T (m.prod ν) μ)
    {β : Z → ℝ≥0∞} (hβ : Measurable β) {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂m, ∫⁻ y, β (T (x, y)) ∂ν = c)
    {f : Z → E} {g : X → E} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ᵐ p ∂m.prod ν, f (T p) = g p.1) : IdentDistrib f g (μ.withDensity β) (c • m) := by
  have h := hT.identDistrib_withDensity_of_lintegral hβ hf hg hfg
  rwa [withDensity_congr_ae (g := fun _ ↦ c) hc, withDensity_const] at h

end MeasureTheory.MeasurePreserving
