/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.MeasureTheory.Measure.Prod.WithDensity
public import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Convex.SupportingChord
import TauCeti.Topology.Order.OpenInterval

/-!
# Stability of measures with log-concave densities

`MeasureTheory.Measure.HasLogConcaveDensity` records the existence of a measurable,
pointwise log-concave density relative to a reference measure. For Haar reference measures
this property survives products, convolutions and surjective affine images, including
lower-dimensional marginals. Probability normalization is independent of these density
statements. In particular they apply to unnormalized densities as well.

A nonzero measure on `ℝ` with a log-concave density `f`, carried by a bounded interval, is carried
by the open interval which is the interior of the support of `f`
(`TauCeti.LogConcave.exists_Ioo_eq_interior_support`). If the measure is finite, then `f` is finite
there (`TauCeti.LogConcave.exists_Ioo_of_withDensity`). Otherwise the measure is a multiple of
Lebesgue measure on that interval by `∞`, and all its Bochner integrals are `0`
(`TauCeti.LogConcave.integral_withDensity_eq_zero_of_not_isFiniteMeasure`).

The marginal theorem of Prékopa is the key input for both convolution and projection.
See Brazitikos, Giannopoulos, Valettas and Vritsiou, *Geometry of Isotropic Convex Bodies*,
Chapter 2.
-/

public section

open MeasureTheory Set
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

/-! ### Densities on a bounded interval -/

/-- A nonzero measure with a log-concave density `f`, carried by `[a, b]`, is carried by the
interior of the support of `f`, which is an open interval inside `[a, b]`. -/
theorem LogConcave.exists_Ioo_eq_interior_support {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    (h0 : volume.withDensity f ≠ 0) {a b : ℝ} (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ interior (Function.support f) = Ioo α β ∧
      (volume.withDensity f).restrict (Ioo α β) = volume.withDensity f := by
  set I := interior (Function.support f)
  have hconv : Convex ℝ I := hf.convex_support.interior
  have hnull : ∀ᵐ t ∂volume.withDensity f, t ∈ I := by
    rw [ae_withDensity_iff hf.measurable]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (hf.convex_support.addHaar_frontier volume)] with t ht hft
    by_contra htI
    exact ht ⟨subset_closure hft, htI⟩
  have hne : I.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact h0 (ae_eq_bot.1 (by simpa [hemp] using hnull))
  have hsub : I ⊆ Icc a b := by
    have hz : volume (I ∩ (Icc a b)ᶜ) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_withDensity_iff hf.measurable).1 hsupp] with t ht h
      exact h.2 (ht (interior_subset h.1))
    have := (isOpen_interior.inter isClosed_Icc.isOpen_compl).measure_eq_zero_iff volume |>.1 hz
    exact fun t ht ↦ by_contra fun h ↦ (this ▸ (⟨ht, h⟩ : t ∈ I ∩ (Icc a b)ᶜ) : t ∈ (∅ : Set ℝ))
  have hIoo : I = Ioo (sInf I) (sSup I) :=
    hconv.isPreconnected.eq_Ioo_csInf_csSup_of_isOpen isOpen_interior hne
      (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub)
  have hlt : sInf I < sSup I := by
    rw [hIoo] at hne
    exact nonempty_Ioo.1 hne
  refine ⟨sInf I, sSup I, le_csInf hne fun t ht ↦ (hsub ht).1, hlt,
    csSup_le hne fun t ht ↦ (hsub ht).2, hIoo, ?_⟩
  rw [← hIoo]
  exact Measure.restrict_eq_self_of_ae_mem hnull

/-- An infinite measure with a log-concave density, carried by `[a, b]`, is `∞` times Lebesgue
measure on an interval, so that the integral of every function has the default value `0`. -/
theorem LogConcave.integral_withDensity_eq_zero_of_not_isFiniteMeasure {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    {a b : ℝ} (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b)
    (hinf : ¬IsFiniteMeasure (volume.withDensity f)) (w : ℝ → F) :
    ∫ t, w t ∂volume.withDensity f = 0 := by
  have h0 : volume.withDensity f ≠ 0 := fun h ↦ hinf (h ▸ inferInstance)
  obtain ⟨α, β, -, -, -, hI, hres⟩ := hf.exists_Ioo_eq_interior_support h0 hsupp
  rw [restrict_withDensity measurableSet_Ioo] at hres
  by_cases htop : ∃ x, f x = ∞
  · obtain ⟨x, hx⟩ := htop
    have hconst : (volume.restrict (Ioo α β)).withDensity f =
        (volume.restrict (Ioo α β)).withDensity fun _ ↦ ∞ :=
      withDensity_congr_ae <| (ae_restrict_iff' measurableSet_Ioo).2 <| .of_forall fun t ht ↦
        hf.eq_top_of_mem_interior_support hx (hI ▸ ht)
    rw [← hres, hconst, withDensity_const, integral_smul_measure, ENNReal.toReal_top, zero_smul]
  · push Not at htop
    have hpos (t : ℝ) (ht : t ∈ Ioo α β) : f t ≠ 0 := interior_subset (hI ▸ ht)
    obtain ⟨C, hC⟩ := (hf.concaveOn_log_toReal (convex_Ioo α β) hpos
      fun t _ ↦ htop t).bddAbove_image bddBelow_Ioo bddAbove_Ioo
    refine absurd (hres ▸ isFiniteMeasure_withDensity (ne_top_of_le_ne_top ?_
      (setLIntegral_mono measurable_const fun t ht ↦
        show f t ≤ ENNReal.ofReal (Real.exp C) from ?_))) hinf
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne
    · rw [← ENNReal.ofReal_toReal (htop t)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.log_le_iff_le_exp (ENNReal.toReal_pos (hpos t ht) (htop t))]
      exact hC (mem_image_of_mem _ ht)

/-- A nonzero finite measure with a log-concave density `f`, carried by `[a, b]`, is carried by
an open interval inside `[a, b]` on which `f` is positive and finite. -/
theorem LogConcave.exists_Ioo_of_withDensity {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    [IsFiniteMeasure (volume.withDensity f)] (h0 : volume.withDensity f ≠ 0) {a b : ℝ}
    (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ (∀ t ∈ Ioo α β, f t ≠ 0 ∧ f t ≠ ∞) ∧
      (volume.withDensity f).restrict (Ioo α β) = volume.withDensity f := by
  obtain ⟨α, β, haα, hαβ, hβb, hI, hres⟩ := hf.exists_Ioo_eq_interior_support h0 hsupp
  refine ⟨α, β, haα, hαβ, hβb, fun t ht ↦ ⟨interior_subset (hI ▸ ht), fun htop ↦ ?_⟩, hres⟩
  have : volume.withDensity f (Ioo α β) = ∞ := by
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_congr_fun measurableSet_Ioo
        fun y hy ↦ hf.eq_top_of_mem_interior_support htop (hI ▸ hy), setLIntegral_const,
      ENNReal.top_mul (isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 hαβ)).ne']
  exact measure_ne_top _ _ this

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

/-- A measurable log-concave weight gives a measure with a log-concave density. -/
theorem HasLogConcaveDensity.of_withDensity {f : E → ℝ≥0∞} (hf : Measurable f)
    (hfc : LogConcave f) : (ρ.withDensity f).HasLogConcaveDensity ρ :=
  ⟨f, hf, hfc, rfl⟩

/-- Scaling a measure preserves the existence of a log-concave density. -/
theorem HasLogConcaveDensity.smul (hμ : μ.HasLogConcaveDensity ρ) (c : ℝ≥0∞) :
    (c • μ).HasLogConcaveDensity ρ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  rw [← withDensity_smul c hf, Pi.smul_def]
  simp only [smul_eq_mul]
  exact .of_withDensity (measurable_const.mul hf) ((logConcave_const c).mul hfc)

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
  rw [map_add_right_withDensity]
  exact .of_withDensity (hf.comp (measurable_sub_const' a))
    (hfc.comp_affineMap (AffineMap.id ℝ E - AffineMap.const ℝ E a))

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

/-- A linear equivalence sends a measure with a log-concave Haar density to a measure
with a log-concave density relative to any Haar measure on the target. -/
theorem HasLogConcaveDensity.map_linearEquiv (hμ : μ.HasLogConcaveDensity ρ)
    (e : E ≃ₗ[ℝ] F) (σ : Measure F) [σ.IsAddHaarMeasure] :
    (μ.map e).HasLogConcaveDensity σ := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  let m := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : ⇑m = ⇑e := by simp [m]
  have he' : ⇑m.symm = ⇑e.symm := by simp [m]
  have hm : (ρ.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map ρ
  rw [← he, m.map_withDensity, he, he']
  rw [isAddLeftInvariant_eq_smul (ρ.map e) σ,
    ENNReal.smul_def, withDensity_smul_measure]
  apply HasLogConcaveDensity.smul
  apply HasLogConcaveDensity.of_withDensity
  · rw [← he']
    exact hf.comp m.symm.measurable
  · exact hfc.comp_affineMap e.symm.toAffineMap

/-- A surjective linear map sends a measure with a log-concave Haar density to a measure
with a log-concave density relative to any Haar measure on the target. This includes
projections onto arbitrary subspaces. -/
theorem HasLogConcaveDensity.map_linearMap (hμ : μ.HasLogConcaveDensity ρ)
    (L : E →ₗ[ℝ] F) (hL : Function.Surjective L) (σ : Measure F) [σ.IsAddHaarMeasure] :
    (μ.map L).HasLogConcaveDensity σ := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective L hL
  let A := L.toContinuousLinearMap
  let e := A.linearCoord hL
  have he := hμ.map_linearEquiv e.toLinearEquiv (σ.prod addHaar)
  have heq : (μ.map e).fst = μ.map L := by
    rw [Measure.fst_map_prodMk e.continuous.measurable.fst e.continuous.measurable.snd]
    exact congrArg μ.map (funext (A.linearCoord_apply_fst hL))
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
  simpa only [Pi.add_def, Function.comp_def] using h

end MeasureTheory.Measure
