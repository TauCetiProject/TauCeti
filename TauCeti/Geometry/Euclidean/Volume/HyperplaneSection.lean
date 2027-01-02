/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section
import TauCeti.MeasureTheory.Measure.LogConcave

/-!
# Volumes of hyperplane sections as densities of marginals

Let `E` be a real inner product space of finite dimension `n`, let `s` be a subset of `E` and let
`θ` be a unit vector. The `(n - 1)`-dimensional volume of the section of `s` by the hyperplane
`{x | ⟪x, θ⟫ = t}` is `μHE[n - 1] (s ∩ {x | ⟪x, θ⟫ = t})`, for Mathlib's Euclidean Hausdorff
measure. This file studies it as a function of the height `t`.

By Cavalieri's principle, this function is the density of the image of Lebesgue measure on `s`
under `x ↦ ⟪x, θ⟫`. So if `X` is uniformly distributed on `s`, then `⟪X, θ⟫` has density
`t ↦ (volume s)⁻¹ * μHE[n - 1] (s ∩ {x | ⟪x, θ⟫ = t})`.

A density is only determined almost everywhere, so its value at a given height needs a choice of
representative. For a convex set `s` the section function is log-concave, by the Brunn–Minkowski
inequality, and it is continuous at the height of every interior point of `s`. Hence every density
of `⟪X, θ⟫` which is continuous at such a height takes there the value given by the section.

## Main results

* `TauCeti.euclideanHausdorffMeasure_inter_setOf_inner_eq`: the volume of a hyperplane section is
  the Lebesgue measure of the corresponding subset of `(ℝ ∙ θ)ᗮ`.
* `TauCeti.map_inner_restrict_volume`: the section function is the density of the image of
  Lebesgue measure on `s` under `x ↦ ⟪x, θ⟫`.
* `MeasureTheory.pdf.IsUniform.hasLaw_inner`: the law of `⟪X, θ⟫` for `X` uniform on `s`.
* `Convex.logConcave_euclideanHausdorffMeasure_inter_setOf_inner_eq`: the section function of a
  convex set is log-concave.
* `Convex.continuousAt_euclideanHausdorffMeasure_inter_setOf_inner_eq`: it is continuous at the
  heights of interior points.
* `Convex.eq_inv_mul_euclideanHausdorffMeasure_of_hasLaw_inner`: the value of a density of
  `⟪X, θ⟫` at the height of an interior point, if the density is continuous there.

## References

* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Chapter 3.
-/

public section

open MeasureTheory Module Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {θ : E} {s : Set E}

namespace TauCeti

/-- The `(n - 1)`-dimensional volume of the section of a set `s` by the hyperplane
`{x | ⟪x, θ⟫ = t}`, for a unit vector `θ`, is the Lebesgue measure of the set of `y ∈ (ℝ ∙ θ)ᗮ` with
`y + t • θ ∈ s`. The set `s` is arbitrary. -/
theorem euclideanHausdorffMeasure_inter_setOf_inner_eq (hθ : ‖θ‖ = 1) (s : Set E) (t : ℝ) :
    μHE[finrank ℝ E - 1] (s ∩ {x | ⟪x, θ⟫ = t}) =
      volume {y : (ℝ ∙ θ)ᗮ | (y : E) + t • θ ∈ s} := by
  rw [← Measure.restrict_apply' (measurableSet_eq_fun (by fun_prop) measurable_const),
    euclideanHausdorffMeasure_restrict_setOf_inner_eq hθ,
    (isometry_smul_add_coe t).isClosedEmbedding.measurableEmbedding.map_apply]
  simp only [preimage, add_comm]

/-- The volume of the hyperplane sections of a Lebesgue-measurable set orthogonal to a unit vector
is an almost everywhere measurable function of the height. -/
theorem aemeasurable_euclideanHausdorffMeasure_inter_setOf_inner_eq (hθ : ‖θ‖ = 1)
    (hs : NullMeasurableSet s) :
    AEMeasurable fun t : ℝ ↦ μHE[finrank ℝ E - 1] (s ∩ {x | ⟪x, θ⟫ = t}) := by
  simpa only [euclideanHausdorffMeasure_inter_setOf_inner_eq hθ] using
    aemeasurable_volume_hyperplaneSection θ hs

/-- **Hyperplane sections are the density of a marginal.** For a Lebesgue-measurable set `s` and a
unit vector `θ`, the image of Lebesgue measure on `s` under `x ↦ ⟪x, θ⟫` has density
`t ↦ μHE[n - 1] (s ∩ {x | ⟪x, θ⟫ = t})`, where `n` is the dimension of the space. -/
theorem map_inner_restrict_volume (hθ : ‖θ‖ = 1) (hs : NullMeasurableSet s) :
    (volume.restrict s).map (fun x ↦ ⟪x, θ⟫) =
      volume.withDensity fun t ↦ μHE[finrank ℝ E - 1] (s ∩ {x | ⟪x, θ⟫ = t}) := by
  have hm : Measurable fun x : E ↦ ⟪x, θ⟫ := by fun_prop
  ext I hI
  rw [Measure.map_apply hm hI, Measure.restrict_apply (hm hI), withDensity_apply _ hI]
  simp_rw [euclideanHausdorffMeasure_inter_setOf_inner_eq hθ]
  rw [← volume_sep_inner_mem_eq_setLIntegral θ hθ hs hI]
  congr 1
  ext x
  simp [real_inner_comm, and_comm]

end TauCeti

/-- **The law of a linear functional of a uniform random vector.** If `X` is uniformly distributed
on a set `s` and `θ` is a unit vector, then `⟪X, θ⟫` has density
`t ↦ (volume s)⁻¹ * μHE[n - 1] (s ∩ {x | ⟪x, θ⟫ = t})`, where `n` is the dimension of the space. -/
theorem MeasureTheory.pdf.IsUniform.hasLaw_inner {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → E} (hX : pdf.IsUniform X s P) (hs : NullMeasurableSet s)
    (hθ : ‖θ‖ = 1) :
    HasLaw (fun ω ↦ ⟪X ω, θ⟫) (volume.withDensity fun t ↦
      (volume s)⁻¹ * μHE[finrank ℝ E - 1] (s ∩ {x | ⟪x, θ⟫ = t})) P := by
  refine HasLaw.fun_comp (Y := fun x ↦ ⟪x, θ⟫) ⟨by fun_prop, ?_⟩ hX
  have hm : Measurable fun x : E ↦ ⟪x, θ⟫ := by fun_prop
  ext I hI
  rw [Measure.map_apply hm hI, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    ← Measure.map_apply hm hI, TauCeti.map_inner_restrict_volume hθ hs, withDensity_apply _ hI,
    withDensity_apply _ hI, lintegral_const_mul'' _
      (TauCeti.aemeasurable_euclideanHausdorffMeasure_inter_setOf_inner_eq hθ hs).restrict]

namespace Convex

/-- **Hyperplane sections of a convex set are log-concave** (Brunn). The `(n - 1)`-dimensional
volume of the section of a convex set by `{x | ⟪x, θ⟫ = t}` is a log-concave function of `t`. The
set need be neither bounded nor Borel measurable. -/
theorem logConcave_euclideanHausdorffMeasure_inter_setOf_inner_eq (hs : Convex ℝ s)
    (hθ : ‖θ‖ = 1) :
    TauCeti.LogConcave fun t : ℝ ↦ μHE[finrank ℝ E - 1] (s ∩ {x | ⟪x, θ⟫ = t}) := by
  simp_rw [TauCeti.euclideanHausdorffMeasure_inter_setOf_inner_eq hθ]
  refine TauCeti.logConcave_def.2 fun t u a b ha hb hab ↦ ?_
  rcases hb.eq_or_lt with rfl | hb
  · simp [show a = 1 by linarith]
  rcases ha.eq_or_lt with rfl | ha
  · simp [show b = 1 by linarith]
  obtain rfl : a = 1 - b := by linarith
  have hsec : Convex ℝ {y : (ℝ ∙ θ)ᗮ | (y : E) + u • θ ∈ s} :=
    (hs.translate_preimage_left (u • θ)).linear_preimage (ℝ ∙ θ)ᗮ.subtype
  refine (TauCeti.volume_rpow_mul_volume_rpow_le (hsec.nullMeasurableSet volume) hb
    (by linarith)).trans (measure_mono fun y hy ↦ ?_)
  exact hs.set_combo_subset ha.le hb.le hab
    (TauCeti.smul_hyperplaneSection_add_smul_hyperplaneSection_subset θ s s (1 - b) b t u hy)

/-- The `(n - 1)`-dimensional volume of the section of a convex set by `{x | ⟪x, θ⟫ = t}` is
continuous, as a function of `t` with values in `[0, ∞]`, at the height of every interior point of
the set. -/
theorem continuousAt_euclideanHausdorffMeasure_inter_setOf_inner_eq (hs : Convex ℝ s)
    (hθ : ‖θ‖ = 1) {x : E} (hx : x ∈ interior s) :
    ContinuousAt (fun t : ℝ ↦ μHE[finrank ℝ E - 1] (s ∩ {x | ⟪x, θ⟫ = t})) ⟪x, θ⟫ := by
  refine (hs.logConcave_euclideanHausdorffMeasure_inter_setOf_inner_eq
    hθ).continuousOn_interior_support.continuousAt (isOpen_interior.mem_nhds ?_)
  -- The sections at the heights of interior points, which form an open set, have positive volume.
  refine interior_maximal (fun t ht ↦ ?_) (TauCeti.isOpen_image_inner_interior hθ s)
    ⟨x, hx, real_inner_comm _ _⟩
  rw [Function.mem_support, TauCeti.euclideanHausdorffMeasure_inter_setOf_inner_eq hθ]
  exact (TauCeti.volume_hyperplaneSection_pos θ hθ ht).ne'

/-- **The density of a marginal at the height of an interior point.** Let `X` be uniformly
distributed on a convex set `s` of a space of dimension `n`, let `θ` be a unit vector and let `g` be
a density of `⟪X, θ⟫` which is continuous at the height `⟪x, θ⟫` of an interior point `x` of `s`.
Then the value of `g` there is `(volume s)⁻¹` times the `(n - 1)`-dimensional volume of the section
of `s` through `x` orthogonal to `θ`. -/
theorem eq_inv_mul_euclideanHausdorffMeasure_of_hasLaw_inner (hs : Convex ℝ s) (hθ : ‖θ‖ = 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → E} (hX : pdf.IsUniform X s P)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g) (hgX : HasLaw (fun ω ↦ ⟪X ω, θ⟫) (volume.withDensity g) P)
    {x : E} (hx : x ∈ interior s) (hgx : ContinuousAt g ⟪x, θ⟫) :
    g ⟪x, θ⟫ = (volume s)⁻¹ * μHE[finrank ℝ E - 1] (s ∩ {y | ⟪y, θ⟫ = ⟪x, θ⟫}) := by
  have hsm : NullMeasurableSet s := hs.nullMeasurableSet volume
  have h0 : volume s ≠ 0 := (Measure.measure_pos_of_nonempty_interior volume ⟨x, hx⟩).ne'
  have hae := (withDensity_eq_iff_of_sigmaFinite hg
    ((TauCeti.aemeasurable_euclideanHausdorffMeasure_inter_setOf_inner_eq hθ hsm).const_mul _)).1
    (hgX.map_eq.symm.trans (hX.hasLaw_inner hsm hθ).map_eq)
  -- Two functions which are equal almost everywhere and continuous at a point agree there.
  exact tendsto_nhds_unique_of_frequently_eq hgx (ENNReal.Tendsto.const_mul
    (hs.continuousAt_euclideanHausdorffMeasure_inter_setOf_inner_eq hθ hx)
    (.inr (ENNReal.inv_ne_top.2 h0))) (mem_closure_iff_frequently.1 (Measure.dense_of_ae hae _))

end Convex
