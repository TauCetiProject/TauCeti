/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.MeasureTheory.Measure.Prod.WithDensity
public import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Stability of measures with log-concave densities

`MeasureTheory.Measure.HasLogConcaveDensity` records the existence of a measurable,
pointwise log-concave density relative to a reference measure. For Haar reference measures
this property survives products, convolutions and surjective affine images, including
lower-dimensional marginals. Probability normalization is independent of these density
statements. In particular they apply to unnormalized densities as well.

The marginal theorem of Prékopa is the key input for both convolution and projection.
See Brazitikos, Giannopoulos, Valettas and Vritsiou, *Geometry of Isotropic Convex Bodies*,
Chapter 2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Convolution against a measure satisfying Prékopa–Leindler preserves log-concavity
of nonnegative functions, even when the integral takes infinite values. -/
theorem LogConcave.lconvolution {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] {ρ : Measure E}
    {f g : E → ℝ≥0∞} (hf : LogConcave f) (hg : LogConcave g)
    (hmf : Measurable f) (hmg : Measurable g)
    (hρ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ρ.HasPrekopaLeindler θ) :
    LogConcave (f ⋆ₗ[ρ] g) := by
  have h : LogConcave (fun z : E × E ↦ g (-z.2 + z.1)) := by
    simpa only [Function.comp_def, LinearMap.coe_toAffineMap, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.snd_apply, LinearMap.fst_apply] using
      hg.comp_affineMap (-LinearMap.snd ℝ E E + LinearMap.fst ℝ E E).toAffineMap
  have hm : Measurable (fun z : E × E ↦ g (-z.2 + z.1)) := by fun_prop
  have h' := h.lintegral_prod_right (ν := ρ.withDensity f)
    (fun _ ha hb ↦ Measure.HasPrekopaLeindler.withDensity (hρ ha hb) ha hb hmf hf) hm
  have heq : f ⋆ₗ[ρ] g = fun x ↦ ∫⁻ y, g (-y + x) ∂ρ.withDensity f := by
    ext x
    rw [lconvolution_def]
    exact (lintegral_withDensity_eq_lintegral_mul ρ hmf (by fun_prop :
      Measurable fun y ↦ g (-y + x))).symm
  rw [heq]
  exact h'

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

section Module

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {μ ρ : Measure E} {ν σ : Measure F}

/-- The measure `μ` admits a measurable log-concave density relative to `ρ`.
The choice of representative matters since log-concavity is pointwise. -/
def HasLogConcaveDensity (μ ρ : Measure E) : Prop :=
  ∃ f : E → ℝ≥0∞, Measurable f ∧ LogConcave f ∧ μ = ρ.withDensity f

theorem hasLogConcaveDensity_iff :
    μ.HasLogConcaveDensity ρ ↔
      ∃ f : E → ℝ≥0∞, Measurable f ∧ LogConcave f ∧ μ = ρ.withDensity f :=
  Iff.rfl

/-- A product of measures with log-concave densities has a log-concave joint density. -/
theorem HasLogConcaveDensity.prod [SFinite σ]
    (hμ : μ.HasLogConcaveDensity ρ) (hν : ν.HasLogConcaveDensity σ) :
    (μ.prod ν).HasLogConcaveDensity (ρ.prod σ) := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  obtain ⟨g, hg, hgc, rfl⟩ := hν
  exact ⟨_, (hf.comp measurable_fst).mul (hg.comp measurable_snd),
    (hfc.comp_affineMap (LinearMap.fst ℝ E F).toAffineMap).mul
      (hgc.comp_affineMap (LinearMap.snd ℝ E F).toAffineMap), prod_withDensity hf hg⟩

/-- The first marginal has a log-concave density if the reference measure in the
second factor satisfies Prékopa–Leindler. -/
theorem HasLogConcaveDensity.fst [SFinite σ] {η : Measure (E × F)}
    (hη : η.HasLogConcaveDensity (ρ.prod σ))
    (hσ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → σ.HasPrekopaLeindler θ) :
    η.fst.HasLogConcaveDensity ρ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hη
  exact ⟨_, hf.lintegral_prod_right', hfc.lintegral_prod_right hσ hf,
    fst_withDensity_prod hf.aemeasurable⟩

/-- Translation preserves the existence of a log-concave density over a
translation-invariant reference measure. -/
theorem HasLogConcaveDensity.map_add_right [MeasurableAdd E]
    [ρ.IsAddRightInvariant] (hμ : μ.HasLogConcaveDensity ρ) (a : E) :
    (μ.map (· + a)).HasLogConcaveDensity ρ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  refine ⟨fun x ↦ f (x - a), by simp only [sub_eq_add_neg]; fun_prop,
    hfc.comp_affineMap (AffineMap.id ℝ E - AffineMap.const ℝ E a), ?_⟩
  simpa only [Function.comp_def, add_sub_cancel_right, map_add_right_eq_self] using
    (Measure.map_withDensity_comp (μ := ρ) (f := (· + a)) (g := fun x ↦ f (x - a))
      (by fun_prop) (by simp only [sub_eq_add_neg]; fun_prop))

end Module

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [BorelSpace F]
  {μ ν ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- Convolution preserves the existence of a log-concave Haar density. -/
theorem HasLogConcaveDensity.conv (hμ : μ.HasLogConcaveDensity ρ)
    (hν : ν.HasLogConcaveDensity ρ) : (μ ∗ ν).HasLogConcaveDensity ρ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  obtain ⟨g, hg, hgc, rfl⟩ := hν
  exact ⟨_, measurable_lconvolution ρ hf hg,
    hfc.lconvolution hgc hf hg (fun _ ha hb ↦ hasPrekopaLeindler_of_isAddHaarMeasure ρ ha hb),
    conv_withDensity_eq_lconvolution hf hg⟩

/-- An invertible linear change of coordinates allows any Haar normalization on the target. -/
theorem HasLogConcaveDensity.map_linearEquiv (hμ : μ.HasLogConcaveDensity ρ)
    (e : E ≃ₗ[ℝ] F) (σ : Measure F) [σ.IsAddHaarMeasure] :
    (μ.map e).HasLogConcaveDensity σ := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  let m := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hm : (ρ.map m).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map ρ
  have hmap : (ρ.withDensity f).map e = (ρ.map m).withDensity (f ∘ e.symm) :=
    m.map_withDensity ρ f
  have hg : Measurable (f ∘ e.symm) := hf.comp m.symm.measurable
  rw [hmap, isAddLeftInvariant_eq_smul (ρ.map m) σ, ENNReal.smul_def,
    withDensity_smul_measure, ← withDensity_smul _ hg]
  exact ⟨_, measurable_const.mul hg,
    (logConcave_const _).mul (hfc.comp_affineMap e.symm.toAffineMap), rfl⟩

/-- Every surjective linear image has a log-concave Haar density. This includes
projections onto arbitrary subspaces. -/
theorem HasLogConcaveDensity.map_linearMap (hμ : μ.HasLogConcaveDensity ρ)
    (L : E →ₗ[ℝ] F) (hL : Function.Surjective L) (σ : Measure F) [σ.IsAddHaarMeasure] :
    (μ.map L).HasLogConcaveDensity σ := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective L hL
  obtain ⟨T, hT⟩ := (LinearMap.ker L).exists_isCompl
  let P := (LinearMap.ker L).projectionOnto T hT
  let e := L.equivProdOfSurjectiveOfIsCompl P (LinearMap.range_eq_top.mpr hL)
    (Submodule.range_projectionOnto hT) (by rwa [Submodule.ker_projectionOnto])
  have he := hμ.map_linearEquiv e (σ.prod addHaar)
  have heq : (μ.map e).fst = μ.map L := by
    have hm : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
    rw [Measure.fst, map_map measurable_fst hm]
    simp [Function.comp_def, e]
  rw [← heq]
  exact he.fst fun _ ha hb ↦ hasPrekopaLeindler_of_isAddHaarMeasure _ ha hb

/-- Surjective affine images, in particular affine bijections, preserve log-concave
Haar densities. -/
theorem HasLogConcaveDensity.map_affineMap (hμ : μ.HasLogConcaveDensity ρ)
    (A : E →ᵃ[ℝ] F) (hA : Function.Surjective A) (σ : Measure F) [σ.IsAddHaarMeasure] :
    (μ.map A).HasLogConcaveDensity σ := by
  have hL := A.linear_surjective_iff.mpr hA
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective A.linear hL
  have h := (hμ.map_linearMap A.linear hL σ).map_add_right (A 0)
  rw [map_map (by fun_prop) A.linear.continuous_of_finiteDimensional.measurable] at h
  rw [A.decomp]
  exact h

end MeasureTheory.Measure
