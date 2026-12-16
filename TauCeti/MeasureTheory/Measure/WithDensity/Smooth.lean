/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.MeasureTheory.Measure.WithDensity.Subtype

import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Smooth probability densities concentrated on prescribed sets

A smooth bump places unit mass inside a given ball for any locally finite measure positive
on nonempty opens, in any normed space admitting smooth bumps. In a finite-dimensional real
inner product space a normalised Gaussian gives a strictly positive density even on a set of
infinite volume. Mixing two bumps with a small Gaussian component gives an everywhere
positive smooth density that assigns almost all its mass to the union of two prescribed
sets, each containing a ball inside the domain. The sets can overlap or coincide.

## Main results

* `MeasureTheory.exists_contDiff_bump` gives a nonnegative smooth bump of mass one.
* `MeasureTheory.exists_contDiff_pos_density` normalises a smooth positive function on
  any set of positive volume.
* `MeasureTheory.exists_contDiff_density` gives quantitative lower bounds on the masses
  of both sets and their union inside the domain.
* `MeasureTheory.exists_contDiff_density_subtype` gives the same bounds on relative balls
  in a measurable set with dense interior.
-/

public section

open Metric Set
open scoped ContDiff ENNReal

namespace MeasureTheory

/-- In a space admitting smooth bumps, every ball of positive radius contains the support
of a nonnegative smooth function with integral one on every set containing the ball. -/
theorem exists_contDiff_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, 0 ≤ β x) ∧ tsupport β ⊆ ball a r ∧
      ∀ U, ball a r ⊆ U → ∫⁻ x in U, ENNReal.ofReal (β x) ∂μ = 1 := by
  -- The prescribed ball can have infinite mass. Choose a neighbourhood of finite mass.
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds a
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (ball_mem_nhds a hr) hs)
  obtain ⟨b, hb⟩ := TauCeti.exists_contDiffBump_tsupport_subset_ball a hδ
  obtain ⟨hbr, hbs⟩ := subset_inter_iff.1 (hb.trans hδs)
  have hi : Integrable b μ :=
    (integrableOn_iff_integrable_of_support_subset ((subset_tsupport b).trans hbs)).1
      (Measure.integrableOn_of_bounded hμs.ne b.continuous.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg b.nonneg).trans_le b.le_one))
  have hpos := integral_pos_of_integrable_nonneg_ne_zero b.continuous hi b.nonneg'
    (b.eventuallyEq_one.eq_of_nhds.trans_ne one_ne_zero)
  rw [b.tsupport_eq] at hbr
  refine ⟨b.normed μ, b.contDiff_normed, b.nonneg_normed, (b.tsupport_normed_subset μ).trans hbr,
    fun U hU ↦ ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (b.integrable_normed' μ).integrableOn
    (ae_of_all _ b.nonneg_normed),
    b.setIntegral_normed_of_integral_ne_zero hpos.ne' (ball_subset_closedBall.trans (hbr.trans hU)),
    ENNReal.ofReal_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every set of positive volume admits a probability density that is smooth and strictly
positive on the entire ambient space. -/
theorem exists_contDiff_pos_density {s : Set E} (hs : volume s ≠ 0) :
    ∃ γ : E → ℝ, ContDiff ℝ ∞ γ ∧ (∀ x, 0 < γ x) ∧ ∫⁻ x in s, ENNReal.ofReal (γ x) = 1 := by
  have hint : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) (volume.restrict s) := by
    simpa only [one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] using
      (TauCeti.integrable_cexp_neg_mul_sq_norm (V := E) one_pos).norm.restrict (s := s)
  have : NeZero (volume s) := ⟨hs⟩
  let I := ∫ x in s, Real.exp (-‖x‖ ^ 2)
  have hI : 0 < I := integral_exp_pos hint
  have hpos (x : E) : 0 < Real.exp (-‖x‖ ^ 2) / I := div_pos (Real.exp_pos _) hI
  refine ⟨fun x ↦ Real.exp (-‖x‖ ^ 2) / I, ((contDiff_norm_sq ℝ).neg.exp).div_const _,
    hpos, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const I) (ae_of_all _ fun x ↦ (hpos x).le),
    integral_div, div_self hI.ne', ENNReal.ofReal_one]

/-- If `s ∩ A` and `s ∩ B` each contain a ball of positive radius, there is a smooth,
everywhere positive density of mass one on `s` giving mass at least `(1 - ε) / 2` to each
intersection and at least `1 - ε` to their union. Choosing `A = B` concentrates the mass
on a single set. -/
theorem exists_contDiff_density {s A B : Set E} {ε : ℝ}
    (hA : ∃ a : E, ∃ r > 0, ball a r ⊆ s ∩ A) (hB : ∃ b : E, ∃ r > 0, ball b r ⊆ s ∩ B)
    (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < g x) ∧ ∫⁻ x in s, ENNReal.ofReal (g x) = 1 ∧
      ENNReal.ofReal ((1 - ε) / 2) ≤ ∫⁻ x in s ∩ A, ENNReal.ofReal (g x) ∧
      ENNReal.ofReal ((1 - ε) / 2) ≤ ∫⁻ x in s ∩ B, ENNReal.ofReal (g x) ∧
      ENNReal.ofReal (1 - ε) ≤ ∫⁻ x in s ∩ (A ∪ B), ENNReal.ofReal (g x) := by
  obtain ⟨a, r₁, hr₁, ha⟩ := hA
  obtain ⟨b, r₂, hr₂, hb⟩ := hB
  have hs := (measure_ball_pos volume a hr₁).trans_le (measure_mono (ha.trans inter_subset_left))
  obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := exists_contDiff_pos_density hs.ne'
  rcases le_total 1 ε with h | h
  · have h₀ := sub_nonpos.mpr h
    have hhalf := div_nonpos_of_nonpos_of_nonneg h₀ zero_le_two
    exact ⟨γ, hγ, hγ₀, hγ₁, by simp [ENNReal.ofReal_eq_zero.2 h₀,
      ENNReal.ofReal_eq_zero.2 hhalf]⟩
  obtain ⟨βa, hβa, ha₀, -, ha₁⟩ := exists_contDiff_bump volume a hr₁
  obtain ⟨βb, hβb, hb₀, -, hb₁⟩ := exists_contDiff_bump volume b hr₂
  let k := (1 - ε) / 2
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr h) zero_le_two
  have hdouble : ENNReal.ofReal k * (1 + 1) = ENNReal.ofReal (1 - ε) := by
    rw [mul_add, mul_one, ← ENNReal.ofReal_add hk hk, add_halves]
  let g x := k * (βa x + βb x) + ε * γ x
  have hmass (U : Set E) : (∫⁻ x in U, ENNReal.ofReal (g x)) =
      ENNReal.ofReal k * ((∫⁻ x in U, ENNReal.ofReal (βa x)) +
        ∫⁻ x in U, ENNReal.ofReal (βb x)) + ENNReal.ofReal ε * ∫⁻ x in U, ENNReal.ofReal (γ x) := by
    have hsplit (x : E) : ENNReal.ofReal (g x) =
        ENNReal.ofReal k * (ENNReal.ofReal (βa x) + ENNReal.ofReal (βb x)) +
          ENNReal.ofReal ε * ENNReal.ofReal (γ x) := by
      unfold g
      rw [ENNReal.ofReal_add (by positivity [ha₀ x, hb₀ x]) (by positivity [hγ₀ x]),
        ENNReal.ofReal_mul hk, ENNReal.ofReal_add (ha₀ x) (hb₀ x), ENNReal.ofReal_mul hε.le]
    have hma := hβa.continuous.measurable.ennreal_ofReal
    have hmab : Measurable fun x ↦ ENNReal.ofReal (βa x) + ENNReal.ofReal (βb x) :=
      hma.add hβb.continuous.measurable.ennreal_ofReal
    simp only [hsplit, lintegral_add_left (hmab.const_mul _), lintegral_add_left hma,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ⟨g, (contDiff_const.mul (hβa.add hβb)).add (contDiff_const.mul hγ),
    fun x ↦ by unfold g; positivity [ha₀ x, hb₀ x, hγ₀ x], ?_, ?_, ?_, ?_⟩
  · rw [hmass, ha₁ s (ha.trans inter_subset_left), hb₁ s (hb.trans inter_subset_left), hγ₁]
    rw [hdouble, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h) hε.le, sub_add_cancel,
      ENNReal.ofReal_one]
  · rw [hmass, ha₁ _ ha]
    exact (le_mul_of_one_le_right' le_self_add).trans le_self_add
  · rw [hmass, hb₁ _ hb]
    exact (le_mul_of_one_le_right' le_add_self).trans le_self_add
  · rw [inter_union_distrib_left, hmass, ha₁ _ (ha.trans subset_union_left),
      hb₁ _ (hb.trans subset_union_right), hdouble]
    exact le_self_add

/-- On a measurable set with dense interior, a smooth positive probability density can put
mass at least `(1 - ε) / 2` in each of two relative balls and at least `1 - ε` in their union.
The resulting measure has full support, even when the centres are on the boundary. -/
theorem exists_contDiff_density_subtype {Y : Set E} (hYm : MeasurableSet Y)
    (hY : Y ⊆ closure (interior Y)) (y₁ y₂ : Y) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ g : E → ℝ, let ν := (volume.comap ((↑) : Y → E)).withDensity fun y ↦ ENNReal.ofReal (g y)
      ContDiff ℝ ∞ g ∧ (∀ y, 0 < g y) ∧ IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧
        ENNReal.ofReal ((1 - ε) / 2) ≤ ν (ball y₁ ρ) ∧
        ENNReal.ofReal ((1 - ε) / 2) ≤ ν (ball y₂ ρ) ∧
        ENNReal.ofReal (1 - ε) ≤ ν (ball y₁ ρ ∪ ball y₂ ρ) := by
  obtain ⟨g, hg, hgpos, hg₁, hbounds⟩ := exists_contDiff_density
    (TauCeti.exists_ball_subset_inter_ball (hY y₁.property) hρ)
    (TauCeti.exists_ball_subset_inter_ball (hY y₂.property) hρ) hε
  have himage (y : Y) : ((↑) : Y → E) '' ball y ρ = Y ∩ ball (y : E) ρ :=
    (Subtype.image_ball y ρ).trans (inter_comm _ _)
  have hmass {A : Set Y} (hA : MeasurableSet A) :=
    withDensity_comap_apply (μ := volume) hYm (fun y ↦ ENNReal.ofReal (g y)) hA
  refine ⟨g, hg, hgpos, isProbabilityMeasure_withDensity_comap hYm hg₁,
    isOpenPosMeasure_withDensity_comap hYm hY hg.continuous.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.2 (hgpos y)).ne'), ?_⟩
  simpa only [hmass measurableSet_ball, hmass (measurableSet_ball.union measurableSet_ball),
    image_union, himage, ← inter_union_distrib_left] using hbounds

end MeasureTheory
