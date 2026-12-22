/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs
import Mathlib.Probability.Moments.Variance
import TauCeti.Combinatorics.DenseGraphLimits.AEEqFun.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Extremal inequalities for graphons

This file records the first analytic extremal consequences of the graphon API.  The main results
are Goodman's inequality

`t(K₃, W) ≥ 2 * t(K₂, W)^2 - t(K₂, W)`,

and Sidorenko's inequality for the four-cycle.  Goodman's proof writes the nonnegative integral
`∫ W(x,y) (1 - W(x,z)) (1 - W(y,z))` in two ways and uses Cauchy--Schwarz for the degree
function, followed by Mantel's triangle-free corollary.  The four-cycle proof identifies its
density with the integral of the square of a two-step kernel and applies two second-moment
inequalities.

Equality `t(C₄, W) = t(K₂, W)⁴` holds exactly for graphons that are almost everywhere constant:
`C₄` is *forcing*.  Equality in both second-moment inequalities makes the degree function almost
everywhere `c = t(K₂, W)` and the two-step kernel almost everywhere `c²`; then, for every measurable
`S`, the function `z ↦ ∫ x in S, W x z` has variance `0`, so `W` integrates to `c μ(S) μ(T)` over
every measurable rectangle `S × T`.  Rectangles form a π-system generating the product σ-algebra,
so the measures with densities `W` and `c` coincide and `W = c` almost everywhere.

All statements are for arbitrary probability carriers; no atomlessness or standard Borel
assumption is involved.

## Main results

* `goodman_triangle_density` — Goodman's lower bound for triangle density;
* `mantel_triangle_free` — a triangle-free graphon has edge density at most `1 / 2`.
* `sidorenko_cycleGraph_four` — the 4-cycle density is at least the fourth power of edge density.
* `homDensity_cycleGraph_four_eq_pow_iff` — equality holds exactly for graphons almost everywhere
  equal to their edge density.

## References

* A. Goodman, "On sets of acquaintances and strangers at a party", *American Mathematical Monthly*
  66 (1959), 778--783; see also L. Lovász, *Large Networks and Graph Limits*, §7.2.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press (2023),
  Theorem 5.2.1 and Definition 5.0.6, [online notes](https://yufeizhao.com/gtacbook/gtacbook.pdf).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace DenseGraphLimits

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def graphonDegree (W : Graphon Ω μ) (x : Ω) : ℝ := ∫ y, W x y ∂μ

private theorem integrable_graphonDegree (W : Graphon Ω μ) :
    Integrable (graphonDegree W) μ := by
  -- The definition is private so the expected function does not unfold under `simpa` here.
  change Integrable (fun x ↦ ∫ y, W x y ∂μ) μ
  exact (integrable_edge_integrand W).integral_prod_left

private theorem integrable_graphon_slice (W : Graphon Ω μ) (x : Ω) :
    Integrable (fun y ↦ W x y) μ := by
  apply (integrable_const (1 : ℝ)).mono
    ((W.measurable.comp measurable_prodMk_left).aestronglyMeasurable)
  filter_upwards [] with y
  simpa only [Function.comp_apply, Function.uncurry_apply_pair, Real.norm_eq_abs,
    abs_of_nonneg (W.nonneg x y), norm_one] using W.le_one x y

private theorem graphonDegree_nonneg (W : Graphon Ω μ) (x : Ω) : 0 ≤ graphonDegree W x := by
  exact integral_nonneg fun y ↦ W.nonneg x y

private theorem graphonDegree_le_one (W : Graphon Ω μ) (x : Ω) : graphonDegree W x ≤ 1 := by
  have h := integral_mono (integrable_graphon_slice W x) (integrable_const (1 : ℝ))
    (fun y ↦ W.le_one x y)
  simpa [graphonDegree] using h

private theorem integrable_graphonDegree_sq (W : Graphon Ω μ) :
    Integrable (fun x ↦ graphonDegree W x ^ 2) μ := by
  apply (integrable_const (1 : ℝ)).mono
    ((integrable_graphonDegree W).aestronglyMeasurable.pow 2)
  filter_upwards [] with x
  -- The norm bound is the square of the pointwise `[0, 1]` bound on the degree.
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_one]
  have hsq := mul_self_le_mul_self (graphonDegree_nonneg W x) (graphonDegree_le_one W x)
  simpa [pow_two] using hsq

private theorem integral_graphonDegree_sq_ge (W : Graphon Ω μ) :
    (∫ x, graphonDegree W x ∂μ) ^ 2 ≤ ∫ x, graphonDegree W x ^ 2 ∂μ := by
  have h := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (graphonDegree W) Set.univ (measure_ne_top μ Set.univ)
    (by simpa using integrable_graphonDegree_sq W)
  simpa [measureReal_def, IsProbabilityMeasure.measure_univ] using h

private theorem integrable_triple_graphon_edge (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1) (μ.prod (μ.prod μ)) := by
  have hm : Measurable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1) :=
    W.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  apply (integrable_const (1 : ℝ)).mono
    hm.aestronglyMeasurable
  filter_upwards [] with p
  simpa only [Function.comp_apply, Function.uncurry_apply_pair, norm_one, Real.norm_eq_abs,
    abs_of_nonneg (W.nonneg _ _)] using W.le_one p.1 p.2.1

private theorem integrable_triple_graphon_two_edges_left (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 * W p.1 p.2.2)
      (μ.prod (μ.prod μ)) := by
  apply (integrable_const (1 : ℝ)).mono
    (by
      have hxy : Measurable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1) :=
        W.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hxz : Measurable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.2) :=
        W.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact (hxy.mul hxz).aestronglyMeasurable)
  filter_upwards [] with p
  have h₁ := W.nonneg p.1 p.2.1
  have h₂ := W.nonneg p.1 p.2.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂), norm_one]
  simpa only [one_mul] using mul_le_mul (W.le_one _ _) (W.le_one _ _) h₂ (by norm_num)

private theorem integral_triple_graphon_edge (W : Graphon Ω μ) :
    (∫ p : Ω × Ω × Ω, W p.1 p.2.1 ∂(μ.prod (μ.prod μ))) =
      ∫ x, ∫ y, W x y ∂μ ∂μ := by
  rw [integral_prod _ (integrable_triple_graphon_edge W)]
  simp_rw [integral_fun_fst]
  simp [measureReal_def, IsProbabilityMeasure.measure_univ]

private theorem integral_triple_graphon_two_edges_left (W : Graphon Ω μ) :
    (∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.1 p.2.2 ∂(μ.prod (μ.prod μ))) =
      ∫ x, graphonDegree W x ^ 2 ∂μ := by
  rw [integral_prod _ (integrable_triple_graphon_two_edges_left W)]
  simp_rw [integral_prod_mul]
  simp only [graphonDegree, pow_two]

private theorem integrable_pair_graphon_mixed (W : Graphon Ω μ) (x : Ω) :
    Integrable (fun p : Ω × Ω ↦ W x p.1 * W p.1 p.2) (μ.prod μ) := by
  apply (integrable_const (1 : ℝ)).mono
    (by
      have h₁ : Measurable (fun p : Ω × Ω ↦ W x p.1) :=
        W.measurable.comp (measurable_const.prodMk measurable_fst)
      have h₂ : Measurable (fun p : Ω × Ω ↦ W p.1 p.2) :=
        W.measurable
      exact (h₁.mul h₂).aestronglyMeasurable)
  filter_upwards [] with p
  have h₁ := W.nonneg x p.1
  have h₂ := W.nonneg p.1 p.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂), norm_one]
  simpa only [one_mul] using mul_le_mul (W.le_one _ _) (W.le_one _ _) h₂ (by norm_num)

private theorem integrable_triple_graphon_two_edges_right (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 * W p.2.1 p.2.2)
      (μ.prod (μ.prod μ)) := by
  apply (integrable_const (1 : ℝ)).mono
    (by
      have h₁ : Measurable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1) :=
        W.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h₂ : Measurable (fun p : Ω × Ω × Ω ↦ W p.2.1 p.2.2) :=
        W.measurable.comp (measurable_fst.comp measurable_snd |>.prodMk
          (measurable_snd.comp measurable_snd))
      exact (h₁.mul h₂).aestronglyMeasurable)
  filter_upwards [] with p
  have h₁ := W.nonneg p.1 p.2.1
  have h₂ := W.nonneg p.2.1 p.2.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂), norm_one]
  simpa only [one_mul] using mul_le_mul (W.le_one _ _) (W.le_one _ _) h₂ (by norm_num)

private theorem integral_triple_graphon_two_edges_right (W : Graphon Ω μ) :
    (∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.2.1 p.2.2 ∂(μ.prod (μ.prod μ))) =
      ∫ x, graphonDegree W x ^ 2 ∂μ := by
  have hinner (x : Ω) :
      (∫ p : Ω × Ω, W x p.1 * W p.1 p.2 ∂(μ.prod μ)) =
        ∫ y, W x y * graphonDegree W y ∂μ := by
    rw [integral_prod _ (integrable_pair_graphon_mixed W x)]
    simp only [integral_const_mul, graphonDegree]
  rw [integral_prod _ (integrable_triple_graphon_two_edges_right W)]
  simp_rw [hinner]
  have hpair : Integrable (fun p : Ω × Ω ↦ W p.1 p.2 * graphonDegree W p.2) (μ.prod μ) := by
    have hdprod : Integrable (fun p : Ω × Ω ↦ graphonDegree W p.2) (μ.prod μ) :=
      (integrable_graphonDegree W).comp_snd μ
    have h := hdprod.mul_bdd W.measurable.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        -- This rewrites the `uncurry W` norm bound supplied by `W.measurable`.
        change ‖W p.1 p.2‖ ≤ 1
        simpa only [Real.norm_eq_abs, abs_of_nonneg (W.nonneg _ _)] using
          W.le_one p.1 p.2)
    -- `W` is a two-variable function while its measurable theorem is stated for `uncurry W`.
    change Integrable (fun p : Ω × Ω ↦ graphonDegree W p.2 * W p.1 p.2) (μ.prod μ) at h
    simpa only [mul_comm] using h
  have hpair_swap :
      Integrable (fun p : Ω × Ω ↦ W p.2 p.1 * graphonDegree W p.1) (μ.prod μ) := by
    exact hpair.swap
  rw [← integral_prod _ hpair, ← integral_prod_swap]
  -- `integral_prod_swap` leaves the coordinate permutation in projection notation.
  change (∫ p : Ω × Ω, W p.2 p.1 * graphonDegree W p.1 ∂(μ.prod μ)) = _
  rw [integral_prod _ hpair_swap]
  congr 1
  funext x
  -- The product projections in the iterated integral reduce to the displayed coordinates.
  change (∫ y, W y x * graphonDegree W x ∂μ) = _
  rw [integral_mul_const]
  have hs : (∫ a, W a x ∂μ) = graphonDegree W x := by
    apply integral_congr_ae
    filter_upwards [] with a
    rw [Graphon.symm]
  rw [hs]
  simp only [pow_two]

private theorem integral_goodman_witness_nonneg (W : Graphon Ω μ) :
    0 ≤ ∫ p : Ω × Ω × Ω,
      W p.1 p.2.1 * (1 - W p.1 p.2.2) * (1 - W p.2.1 p.2.2)
        ∂(μ.prod (μ.prod μ)) := by
  exact integral_nonneg fun p ↦ by
    exact mul_nonneg (mul_nonneg (W.nonneg _ _) (sub_nonneg.mpr (W.le_one _ _)))
      (sub_nonneg.mpr (W.le_one _ _))

private theorem integral_goodman_witness_expand (W : Graphon Ω μ) :
    (∫ p : Ω × Ω × Ω,
      W p.1 p.2.1 * (1 - W p.1 p.2.2) * (1 - W p.2.1 p.2.2)
        ∂(μ.prod (μ.prod μ))) =
      (∫ p : Ω × Ω × Ω, W p.1 p.2.1 ∂(μ.prod (μ.prod μ))) -
        (∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.1 p.2.2
          ∂(μ.prod (μ.prod μ))) -
        (∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.2.1 p.2.2
          ∂(μ.prod (μ.prod μ))) +
        (∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.1 p.2.2 * W p.2.1 p.2.2
          ∂(μ.prod (μ.prod μ))) := by
  have h₁ := integrable_triple_graphon_edge W
  have h₂ := integrable_triple_graphon_two_edges_left W
  have h₃ := integrable_triple_graphon_two_edges_right W
  have h₄ := integrable_triangle_integrand W
  have h₁₂ : Integrable (fun p : Ω × Ω × Ω ↦
      W p.1 p.2.1 - W p.1 p.2.1 * W p.1 p.2.2) (μ.prod (μ.prod μ)) := h₁.sub h₂
  have h₁₂₃ : Integrable (fun p : Ω × Ω × Ω ↦
      W p.1 p.2.1 - W p.1 p.2.1 * W p.1 p.2.2 -
        W p.1 p.2.1 * W p.2.1 p.2.2) (μ.prod (μ.prod μ)) := h₁₂.sub h₃
  have hpoint : (fun p : Ω × Ω × Ω ↦
      W p.1 p.2.1 * (1 - W p.1 p.2.2) * (1 - W p.2.1 p.2.2)) =
      (fun p : Ω × Ω × Ω ↦
        W p.1 p.2.1 - W p.1 p.2.1 * W p.1 p.2.2 -
          W p.1 p.2.1 * W p.2.1 p.2.2) +
        (fun p : Ω × Ω × Ω ↦
          W p.1 p.2.1 * W p.1 p.2.2 * W p.2.1 p.2.2) := by
    funext p
    simp only [Pi.add_apply]
    ring
  rw [hpoint]
  -- Make the pointwise sum explicit for the integral linearity lemma.
  change (∫ p : Ω × Ω × Ω,
      (W p.1 p.2.1 - W p.1 p.2.1 * W p.1 p.2.2 -
        W p.1 p.2.1 * W p.2.1 p.2.2) +
        W p.1 p.2.1 * W p.1 p.2.2 * W p.2.1 p.2.2
        ∂(μ.prod (μ.prod μ))) = _
  rw [integral_add h₁₂₃ h₄, integral_sub h₁₂ h₃, integral_sub h₁ h₂]

private theorem integral_graphonDegree_eq_edge_density (W : Graphon Ω μ) :
    (∫ x, graphonDegree W x ∂μ) =
      homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  rw [homDensity_top_fin_two_eq_integral_integral]
  rfl

private def twoStepIntegral (W : Graphon Ω μ) (x z : Ω) : ℝ :=
  ∫ y, W x y * W y z ∂μ

private theorem integrable_twoStep_integrand (W : Graphon Ω μ) :
    Integrable (fun p : (Ω × Ω) × Ω ↦ W p.1.1 p.2 * W p.2 p.1.2)
      ((μ.prod μ).prod μ) := by
  apply (integrable_const (1 : ℝ)).mono
    (by
      have h₁ : Measurable (fun p : (Ω × Ω) × Ω ↦ W p.1.1 p.2) :=
        W.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have h₂ : Measurable (fun p : (Ω × Ω) × Ω ↦ W p.2 p.1.2) :=
        W.measurable.comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      exact (h₁.mul h₂).aestronglyMeasurable)
  filter_upwards [] with p
  have h₁ := W.nonneg p.1.1 p.2
  have h₂ := W.nonneg p.2 p.1.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂), norm_one]
  simpa only [one_mul] using mul_le_mul (W.le_one _ _) (W.le_one _ _) h₂ (by norm_num)

private theorem integrable_twoStep (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω ↦ twoStepIntegral W p.1 p.2) (μ.prod μ) := by
  -- Unfold the local two-step notation so the product-measure integrability lemma applies.
  change Integrable (fun p : Ω × Ω ↦ ∫ y, W p.1 y * W y p.2 ∂μ) (μ.prod μ)
  exact (integrable_twoStep_integrand W).integral_prod_left

private theorem twoStep_nonneg (W : Graphon Ω μ) (x z : Ω) :
    0 ≤ twoStepIntegral W x z := by
  exact integral_nonneg fun y ↦ mul_nonneg (W.nonneg _ _) (W.nonneg _ _)

private theorem integrable_twoStep_slice (W : Graphon Ω μ) (x z : Ω) :
    Integrable (fun y ↦ W x y * W y z) μ := by
  apply (integrable_const (1 : ℝ)).mono
    ((W.measurable.comp (measurable_const.prodMk measurable_id)).mul
      (W.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  filter_upwards [] with y
  have hbound : W x y * W y z ≤ 1 := by
    simpa only [one_mul] using
      mul_le_mul (W.le_one x y) (W.le_one y z) (W.nonneg y z) (by norm_num)
  simpa [Function.comp_def, Real.norm_eq_abs,
    abs_of_nonneg (W.nonneg x y), abs_of_nonneg (W.nonneg y z)] using hbound

private theorem twoStep_le_one (W : Graphon Ω μ) (x z : Ω) :
    twoStepIntegral W x z ≤ 1 := by
  have h := integral_mono (integrable_twoStep_slice W x z) (integrable_const (1 : ℝ))
    (fun y ↦ by
      simpa only [one_mul] using
        mul_le_mul (W.le_one x y) (W.le_one y z) (W.nonneg y z) (by norm_num))
  simpa [twoStepIntegral, one_mul, mul_one] using h

private theorem integrable_twoStep_sq (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω ↦ twoStepIntegral W p.1 p.2 ^ 2) (μ.prod μ) := by
  apply (integrable_const (1 : ℝ)).mono
    ((integrable_twoStep W).aestronglyMeasurable.pow 2)
  filter_upwards [] with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_one]
  have hsq := mul_self_le_mul_self (twoStep_nonneg W p.1 p.2)
    (twoStep_le_one W p.1 p.2)
  simpa [pow_two] using hsq

private theorem prodAssoc_prodComm_apply (p : (Ω × Ω) × Ω) :
    ((MeasurableEquiv.prodAssoc : ((Ω × Ω) × Ω) ≃ᵐ Ω × Ω × Ω).trans
      ((MeasurableEquiv.refl Ω).prodCongr
        (MeasurableEquiv.prodComm : (Ω × Ω) ≃ᵐ Ω × Ω))) p =
      (p.1.1, p.2, p.1.2) := by
  rfl

private theorem integral_twoStep_eq_degree_sq (W : Graphon Ω μ) :
    (∫ p : Ω × Ω, twoStepIntegral W p.1 p.2 ∂(μ.prod μ)) =
      ∫ x, graphonDegree W x ^ 2 ∂μ := by
  -- Expose the iterated integral so Fubini can rewrite it as a product-measure integral.
  change (∫ p : Ω × Ω, (∫ y, W p.1 y * W y p.2 ∂μ) ∂(μ.prod μ)) = _
  rw [integral_integral (integrable_twoStep_integrand W)]
  have hpath : MeasurePreserving
      ((MeasurableEquiv.prodAssoc : ((Ω × Ω) × Ω) ≃ᵐ Ω × Ω × Ω).trans
        ((MeasurableEquiv.refl Ω).prodCongr
          (MeasurableEquiv.prodComm : (Ω × Ω) ≃ᵐ Ω × Ω)))
      ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) :=
    ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ μ μ)
  calc
    (∫ z, (fun p : (Ω × Ω) × Ω ↦ W p.1.1 p.2 * W p.2 p.1.2) z
        ∂((μ.prod μ).prod μ)) =
        ∫ q : Ω × Ω × Ω, W q.1 q.2.1 * W q.2.1 q.2.2
          ∂(μ.prod (μ.prod μ)) := by
      rw [← hpath.integral_comp
        ((MeasurableEquiv.prodAssoc : ((Ω × Ω) × Ω) ≃ᵐ Ω × Ω × Ω).trans
          ((MeasurableEquiv.refl Ω).prodCongr
            (MeasurableEquiv.prodComm : (Ω × Ω) ≃ᵐ Ω × Ω))).measurableEmbedding]
      simp only [prodAssoc_prodComm_apply]
    _ = ∫ x, graphonDegree W x ^ 2 ∂μ := integral_triple_graphon_two_edges_right W

private theorem homDensity_cycleGraph_four_eq_twoStep_sq (W : Graphon Ω μ) :
    homDensity (SimpleGraph.cycleGraph 4) W =
      ∫ p : Ω × Ω, twoStepIntegral W p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  calc
    homDensity (SimpleGraph.cycleGraph 4) W =
        ∫ p : (Ω × Ω) × (Ω × Ω),
          W p.1.1 p.2.1 * W p.2.1 p.1.2 * W p.1.2 p.2.2 * W p.2.2 p.1.1
            ∂((μ.prod μ).prod (μ.prod μ)) := homDensity_cycleGraph_four W
    _ = ∫ q : Ω × Ω, ∫ r : Ω × Ω,
          (W q.1 r.1 * W r.1 q.2) *
            (W q.2 r.2 * W r.2 q.1) ∂(μ.prod μ) ∂(μ.prod μ) := by
      simpa only [mul_assoc] using integral_prod _ (integrable_cycleGraph_four W)
    _ = ∫ q : Ω × Ω,
          (∫ y, W q.1 y * W y q.2 ∂μ) *
            (∫ y, W q.2 y * W y q.1 ∂μ) ∂(μ.prod μ) := by
      apply integral_congr_ae
      filter_upwards [] with q
      rw [integral_prod_mul
        (fun y : Ω ↦ W q.1 y * W y q.2)
        (fun y : Ω ↦ W q.2 y * W y q.1)]
    _ = ∫ q : Ω × Ω, twoStepIntegral W q.1 q.2 ^ 2 ∂(μ.prod μ) := by
      apply integral_congr_ae
      filter_upwards [] with q
      have hsecond : (∫ w, W q.2 w * W w q.1 ∂μ) =
          ∫ w, W q.1 w * W w q.2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with w
        calc
          W q.2 w * W w q.1 = W w q.2 * W q.1 w := by
            congr 1
            · exact Graphon.symm W q.2 w
            · exact Graphon.symm W w q.1
          _ = W q.1 w * W w q.2 := by
            rw [Graphon.symm W w q.2]
            ring
      rw [hsecond]
      simp only [twoStepIntegral, pow_two]

private theorem integral_goodman_witness_value (W : Graphon Ω μ) :
    (∫ p : Ω × Ω × Ω,
      W p.1 p.2.1 * (1 - W p.1 p.2.2) * (1 - W p.2.1 p.2.2)
        ∂(μ.prod (μ.prod μ))) =
      homDensity (⊤ : SimpleGraph (Fin 2)) W -
        2 * (∫ x, graphonDegree W x ^ 2 ∂μ) +
        homDensity (⊤ : SimpleGraph (Fin 3)) W := by
  rw [integral_goodman_witness_expand, integral_triple_graphon_edge,
    integral_triple_graphon_two_edges_left, integral_triple_graphon_two_edges_right,
    homDensity_top_fin_two_eq_integral_integral]
  rw [← homDensity_top_fin_three W]
  ring

/-! The public extremal inequalities. -/

/-- **Goodman's inequality.**  For every graphon, triangle density is at least
`2 * t(K₂, W)^2 - t(K₂, W)`. -/
theorem goodman_triangle_density (W : Graphon Ω μ) :
    2 * homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 2 -
        homDensity (⊤ : SimpleGraph (Fin 2)) W ≤
      homDensity (⊤ : SimpleGraph (Fin 3)) W := by
  have hnonneg := integral_goodman_witness_nonneg W
  rw [integral_goodman_witness_value] at hnonneg
  have hsq := integral_graphonDegree_sq_ge W
  rw [integral_graphonDegree_eq_edge_density] at hsq
  nlinarith

/-- **Mantel's inequality for graphons.**  A graphon with zero triangle density has edge
density at most `1 / 2`. -/
theorem mantel_triangle_free (W : Graphon Ω μ)
    (htriangle : homDensity (⊤ : SimpleGraph (Fin 3)) W = 0) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W ≤ 1 / 2 := by
  have hgoodman := goodman_triangle_density W
  rw [htriangle] at hgoodman
  nlinarith [homDensity_nonneg (⊤ : SimpleGraph (Fin 2)) W]

/-! ### The four-cycle inequality -/

/-- **Sidorenko's inequality for the 4-cycle.**  The 4-cycle homomorphism density is at least the
fourth power of the edge density, on every probability carrier. This is the graphon form of the
`K_{2,2}` case in Y. Zhao, *Graph Theory and Additive Combinatorics*, Theorem 5.2.1. -/
theorem sidorenko_cycleGraph_four (W : Graphon Ω μ) :
    homDensity (SimpleGraph.cycleGraph 4) W ≥
      homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 4 := by
  have hmean := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun p : Ω × Ω ↦ twoStepIntegral W p.1 p.2) Set.univ
    (measure_ne_top (μ.prod μ) Set.univ)
    (by simpa using integrable_twoStep_sq W)
  have hmean' :
      (∫ p : Ω × Ω, twoStepIntegral W p.1 p.2 ∂(μ.prod μ)) ^ 2 ≤
        ∫ p : Ω × Ω, twoStepIntegral W p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    simpa [measureReal_def, IsProbabilityMeasure.measure_univ] using hmean
  rw [integral_twoStep_eq_degree_sq W] at hmean'
  rw [← homDensity_cycleGraph_four_eq_twoStep_sq W] at hmean'
  have hdegree := integral_graphonDegree_sq_ge W
  rw [integral_graphonDegree_eq_edge_density] at hdegree
  calc
    homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 4 =
        (homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 2) *
          (homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 2) := by ring
    _ ≤ (∫ x, graphonDegree W x ^ 2 ∂μ) *
        (∫ x, graphonDegree W x ^ 2 ∂μ) :=
      mul_self_le_mul_self (sq_nonneg _) hdegree
    _ = (∫ x, graphonDegree W x ^ 2 ∂μ) ^ 2 := by ring
    _ ≤ homDensity (SimpleGraph.cycleGraph 4) W := hmean'

/-! ### The equality case of the four-cycle inequality -/

/-- A graphon is integrable for every finite measure on the square of its carrier. -/
private theorem integrable_graphon_of_isFiniteMeasure (W : Graphon Ω μ) (ν : Measure (Ω × Ω))
    [IsFiniteMeasure ν] : Integrable (fun p : Ω × Ω ↦ W p.1 p.2) ν :=
  .of_bound W.measurable.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg _ _)]
    exact W.le_one _ _)

/-- Equality in `sidorenko_cycleGraph_four` forces equality in both of its Cauchy–Schwarz steps:
the degree function is almost everywhere equal to the edge density `c`, and the two-step kernel is
almost everywhere equal to `c²`. -/
private theorem ae_eq_of_homDensity_cycleGraph_four_eq (W : Graphon Ω μ)
    (h : homDensity (SimpleGraph.cycleGraph 4) W = homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 4) :
    (∀ᵐ x ∂μ, graphonDegree W x = homDensity (⊤ : SimpleGraph (Fin 2)) W) ∧
      ∀ᵐ p ∂(μ.prod μ),
        twoStepIntegral W p.1 p.2 = homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 2 := by
  set c := homDensity (⊤ : SimpleGraph (Fin 2)) W
  have hd₁ : ∫ x, graphonDegree W x ∂μ = c := integral_graphonDegree_eq_edge_density W
  have hd₂ : c ^ 2 ≤ ∫ x, graphonDegree W x ^ 2 ∂μ := hd₁ ▸ integral_graphonDegree_sq_ge W
  have hs₁ := integral_twoStep_eq_degree_sq W
  have hs₂ := homDensity_cycleGraph_four_eq_twoStep_sq W
  have hmemd : MemLp (graphonDegree W) 2 μ :=
    .of_bound (integrable_graphonDegree W).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (graphonDegree_nonneg W x)]
      exact graphonDegree_le_one W x)
  have hmems : MemLp (fun p : Ω × Ω ↦ twoStepIntegral W p.1 p.2) 2 (μ.prod μ) :=
    .of_bound (integrable_twoStep W).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (twoStep_nonneg W p.1 p.2)]
      exact twoStep_le_one W p.1 p.2)
  -- Cauchy–Schwarz for the two-step kernel `s`: `(∫ d²)² = (∫ s)² ≤ ∫ s² = c⁴`.
  have hs₃ : (∫ p : Ω × Ω, twoStepIntegral W p.1 p.2 ∂(μ.prod μ)) ^ 2 ≤
      ∫ p : Ω × Ω, twoStepIntegral W p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    have hvar := ProbabilityTheory.variance_nonneg
      (fun p : Ω × Ω ↦ twoStepIntegral W p.1 p.2) (μ.prod μ)
    rw [ProbabilityTheory.variance_eq_sub hmems] at hvar
    simp only [Pi.pow_apply] at hvar
    linarith
  rw [hs₁, ← hs₂, h] at hs₃
  -- Together with `c² ≤ ∫ d²` this pins the second moment of the degree at `c²`.
  have hD : ∫ x, graphonDegree W x ^ 2 ∂μ = c ^ 2 := by
    nlinarith [sq_nonneg (∫ x, graphonDegree W x ^ 2 ∂μ - c ^ 2), sq_nonneg c]
  -- Both functions therefore have variance `0`, so they are almost everywhere constant.
  have hsmean : ∫ p : Ω × Ω, twoStepIntegral W p.1 p.2 ∂(μ.prod μ) = c ^ 2 := hs₁.trans hD
  have hvard : ProbabilityTheory.variance (graphonDegree W) μ = 0 := by
    rw [ProbabilityTheory.variance_eq_sub hmemd]
    simp only [Pi.pow_apply]
    rw [hD, hd₁, sub_self]
  have hvars : ProbabilityTheory.variance
      (fun p : Ω × Ω ↦ twoStepIntegral W p.1 p.2) (μ.prod μ) = 0 := by
    rw [ProbabilityTheory.variance_eq_sub hmems]
    simp only [Pi.pow_apply]
    rw [← hs₂, h, hsmean]
    ring
  exact ⟨by simpa only [hd₁] using
      ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hmemd hvard,
    by simpa only [hsmean] using
      ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hmems hvars⟩

/-- The second moment of the neighbourhood function `z ↦ ∫ x in S, W x z` of a set `S` is the
integral of the two-step kernel over `S × S`. -/
private theorem integral_setIntegral_sq_eq (W : Graphon Ω μ) (S : Set Ω) :
    ∫ z, (∫ x in S, W x z ∂μ) ^ 2 ∂μ =
      ∫ p in S ×ˢ S, twoStepIntegral W p.1 p.2 ∂(μ.prod μ) := by
  have hprod (z : Ω) : (∫ x in S, W x z ∂μ) ^ 2 =
      ∫ p : Ω × Ω, W p.1 z * W z p.2 ∂((μ.restrict S).prod (μ.restrict S)) := by
    rw [integral_prod_mul (fun x ↦ W x z) (fun y ↦ W z y), pow_two]
    simp only [Graphon.symm W z]
  simp_rw [hprod]
  rw [integral_integral_swap, ← Measure.prod_restrict]
  · simp only [twoStepIntegral]
  · refine .of_bound ?_ 1 (ae_of_all _ fun q ↦ ?_)
    · exact ((W.measurable.comp (measurable_snd.fst.prodMk measurable_fst)).mul
        (W.measurable.comp (measurable_fst.prodMk measurable_snd.snd))).aestronglyMeasurable
    · obtain ⟨z, x, y⟩ := q
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (W.nonneg _ _) (W.nonneg _ _))]
      simpa only [one_mul] using
        mul_le_mul (W.le_one _ _) (W.le_one _ _) (W.nonneg _ _) zero_le_one

/-- If the degree function of `W` is almost everywhere `c` and its two-step kernel almost
everywhere `c²`, then the integral of `W` over every measurable rectangle `S × T` is
`c μ(S) μ(T)`, as for the constant graphon `c`. -/
private theorem setIntegral_prod_eq_of_ae_eq (W : Graphon Ω μ) {c : ℝ}
    (hd : ∀ᵐ x ∂μ, graphonDegree W x = c)
    (hs : ∀ᵐ p ∂(μ.prod μ), twoStepIntegral W p.1 p.2 = c ^ 2) {S T : Set Ω}
    (hS : MeasurableSet S) :
    ∫ p in S ×ˢ T, W p.1 p.2 ∂(μ.prod μ) = c * μ.real S * μ.real T := by
  -- `h z = ∫ x in S, W x z` is the degree of `z` into `S`.
  set h : Ω → ℝ := fun z ↦ ∫ x in S, W x z ∂μ
  have hW (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] :
      Integrable (fun p : Ω × Ω ↦ W p.2 p.1) ν := by
    simpa only [Graphon.symm W] using integrable_graphon_of_isFiniteMeasure W ν
  -- The mean of `h` is `c μ(S)`, because the degree is almost everywhere `c`.
  have hmean : ∫ z, h z ∂μ = c * μ.real S := by
    have hd' : ∀ᵐ x ∂(μ.restrict S), ∫ y, W x y ∂μ = c :=
      ae_restrict_of_ae (by simpa only [graphonDegree] using hd)
    simp only [h]
    rw [integral_integral_swap (hW _), integral_congr_ae hd']
    simp [mul_comm]
  -- The second moment of `h` is `c² μ(S)²`, because the two-step kernel is almost everywhere `c²`.
  have hsq : ∫ z, h z ^ 2 ∂μ = (c * μ.real S) ^ 2 := by
    rw [integral_setIntegral_sq_eq W S,
      setIntegral_congr_ae (hS.prod hS) (hs.mono fun p hp _ ↦ hp), setIntegral_const,
      measureReal_prod_prod, smul_eq_mul]
    ring
  have hmem : MemLp h 2 μ := by
    refine .of_bound (hW (μ.prod (μ.restrict S))).integral_prod_left.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ ?_)
    have h0 : 0 ≤ h z := setIntegral_nonneg hS fun x _ ↦ W.nonneg x z
    have hz : IntegrableOn (fun x ↦ W x z) S μ := by
      simpa only [Graphon.symm W _ z] using (integrable_graphon_slice W z).integrableOn
    have h1 : h z ≤ 1 :=
      calc h z ≤ ∫ _ in S, (1 : ℝ) ∂μ :=
            setIntegral_mono hz (integrable_const 1) fun x ↦ W.le_one x z
        _ ≤ 1 := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  -- Hence `h` has variance `0`, so `h = c μ(S)` almost everywhere, and integrating over `T`
  -- gives the claim.
  have hvar : ProbabilityTheory.variance h μ = 0 := by
    rw [ProbabilityTheory.variance_eq_sub hmem]
    simp only [Pi.pow_apply]
    rw [hsq, hmean, sub_self]
  have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hmem hvar
  rw [hmean] at hae
  rw [setIntegral_prod _ (integrable_edge_integrand W).integrableOn,
    integral_integral_swap (integrable_graphon_of_isFiniteMeasure W _),
    integral_congr_ae (ae_restrict_of_ae hae)]
  simp [mul_comm]

/-- A graphon whose integral over every measurable rectangle `S × T` is `c μ(S) μ(T)` is
`μ ⊗ μ`-almost everywhere equal to `c`: the measures with densities `W` and `c` agree on the
π-system of rectangles, which generates the product σ-algebra. -/
private theorem ae_eq_of_setIntegral_prod_eq (W : Graphon Ω μ) {c : ℝ}
    (h : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
      ∫ p in S ×ˢ T, W p.1 p.2 ∂(μ.prod μ) = c * μ.real S * μ.real T) :
    ∀ᵐ p ∂(μ.prod μ), W p.1 p.2 = c := by
  have hint := integrable_edge_integrand W
  have hc : 0 ≤ c := by
    have huniv := h Set.univ Set.univ .univ .univ
    simp only [Set.univ_prod_univ, Measure.restrict_univ, probReal_univ, mul_one] at huniv
    exact huniv ▸ integral_nonneg fun p ↦ W.nonneg p.1 p.2
  have hfin : ∫⁻ p, ENNReal.ofReal (W p.1 p.2) ∂(μ.prod μ) ≠ ⊤ :=
    (hint.lintegral_lt_top).ne
  have hrect (S T : Set Ω) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (W p.1 p.2)) (S ×ˢ T) =
        (μ.prod μ).withDensity (fun _ ↦ ENNReal.ofReal c) (S ×ˢ T) := by
    rw [withDensity_apply _ (hS.prod hT), withDensity_apply _ (hS.prod hT),
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (ae_of_all _ fun p ↦ W.nonneg p.1 p.2), h S T hS hT, setLIntegral_const,
      Measure.prod_prod]
    simp [Measure.real, ENNReal.ofReal_mul hc, mul_assoc]
  have hmeas : (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (W p.1 p.2)) =
      (μ.prod μ).withDensity (fun _ ↦ ENNReal.ofReal c) := by
    have : IsFiniteMeasure ((μ.prod μ).withDensity fun p ↦ ENNReal.ofReal (W p.1 p.2)) :=
      isFiniteMeasure_withDensity hfin
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨S, hS, T, hT, rfl⟩
      exact hrect S T hS hT
    · rw [← Set.univ_prod_univ]
      exact hrect _ _ .univ .univ
  filter_upwards [(withDensity_eq_iff (f := fun p ↦ ENNReal.ofReal (W p.1 p.2))
    W.measurable.ennreal_ofReal.aemeasurable aemeasurable_const hfin).1 hmeas] with p hp
  exact (ENNReal.ofReal_eq_ofReal_iff (W.nonneg _ _) hc).1 hp

/-- **The 4-cycle forces the constant graphon.** On every probability carrier, a graphon `W`
attains equality `t(C₄, W) = t(K₂, W)⁴` in Sidorenko's inequality for the 4-cycle exactly when it
is `μ ⊗ μ`-almost everywhere equal to the constant `t(K₂, W)`. See Y. Zhao, *Graph Theory and
Additive Combinatorics*, Definition 5.0.6 and the paragraph after it. -/
theorem homDensity_cycleGraph_four_eq_pow_iff (W : Graphon Ω μ) :
    homDensity (SimpleGraph.cycleGraph 4) W = homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 4 ↔
      ∀ᵐ p ∂(μ.prod μ), W p.1 p.2 = homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hd, hs⟩ := ae_eq_of_homDensity_cycleGraph_four_eq W h
    exact ae_eq_of_setIntegral_prod_eq W fun S T hS _ ↦
      setIntegral_prod_eq_of_ae_eq W hd hs hS
  · let c : unitInterval :=
      ⟨homDensity (⊤ : SimpleGraph (Fin 2)) W, homDensity_nonneg _ W, homDensity_le_one _ W⟩
    rw [homDensity_congr_ae (SimpleGraph.cycleGraph 4) (W := Graphon.const μ c)
      (by simpa only [Graphon.const_apply] using h), homDensity_const]
    rfl

end DenseGraphLimits

end TauCeti
