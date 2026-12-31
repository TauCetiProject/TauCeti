/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Subdifferential.SupportFunction

/-!
# The volume of a convex set as a total Monge–Ampère mass

Let `K` be a nonempty bounded convex set in a finite-dimensional real inner product space `E`, with
support function `h_K x = sup_{y ∈ K} ⟪y, x⟫`, and let `u : E → ℝ` be a convex function at bounded
distance from `h_K`. The subgradients of `u` fill `K` up to its frontier:

  `interior K ⊆ ∂u(E) ⊆ closure K`.

The frontier of a convex set is null, so the total Monge–Ampère mass of `u` is the volume of `K`
(`MeasureTheory.Measure.mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le`), for every
reference measure `μ` absolutely continuous with respect to an additive Haar measure. For `u` twice
differentiable and `μ` an additive Haar measure,

  `μ K = ∫ det (D²u) dμ`

(`MeasureTheory.Measure.integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`). Such
`u` exist for every `K`
(`Bornology.IsBounded.exists_contDiff_convexOn_abs_sub_realSupportFunction_le`).

Since support functions turn Minkowski combinations into linear combinations, this expresses the
volumes of all Minkowski combinations of convex sets `K i` through the determinants of the linear
combinations of fixed Hessians `D²(u i)`. This is how mixed volumes are compared with mixed
discriminants in `TauCeti.Analysis.Convex.MixedVolume.Minkowski`.

## Main statements

* `MeasureTheory.Measure.mongeAmpereMeasure_univ_le_of_le_realSupportFunction_add`: if
  `u ≤ h_K + C`, the total Monge–Ampère mass is at most the volume of the closed convex hull of `K`;
* `MeasureTheory.Measure.mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le`:
  the total Monge–Ampère mass is the volume of `K`;
* `MeasureTheory.Measure.lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le` and
  `MeasureTheory.Measure.integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`: the
  twice differentiable case;
* `MeasureTheory.Measure.integrable_det_hessianOperator_of_le_realSupportFunction_add`: the
  determinant of the Hessian is integrable as soon as `u ≤ h_K + C`.

The two inclusions, each from one of the two bounds on `u - h_K`, are
`Set.Nonempty.subgradientImage_univ_subset_closure_convexHull` and
`Bornology.IsBounded.interior_subset_subgradientImage_univ`.

## References

* M. Gromov, *Convex sets and Kähler manifolds*, in *Advances in Differential Geometry and
  Topology*, World Scientific, 1990, 1–38, for volumes of Minkowski sums through gradient images of
  sums of convex functions.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §1.1.
-/

public section

open Filter InnerProductSpace Set TauCeti
open scoped Gradient

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E} {u : E → ℝ} {C : ℝ}
  (μ : Measure E)

/-- If `u` exceeds the support function of a nonempty set `K` by at most a constant, then its total
Monge–Ampère mass is at most the measure of the closed convex hull of `K`. Neither convexity of `u`
nor absolute continuity of `μ` is needed, since without them the Monge–Ampère measure is `0`. -/
theorem mongeAmpereMeasure_univ_le_of_le_realSupportFunction_add (hne : K.Nonempty)
    (hu : ∀ x, u x ≤ realSupportFunction K x + C) :
    mongeAmpereMeasure μ (fun x => (u x : EReal)) univ ≤ μ (closure (convexHull ℝ K)) := by
  by_cases hf : Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ p.2}
  swap
  · simp [mongeAmpereMeasure_eq_zero_of_not_convex μ (f := fun x => (u x : EReal)) hf]
  by_cases hμ : μ ≪ (addHaar : Measure E)
  swap
  · simp [mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous μ hμ]
  rw [mongeAmpereMeasure_apply μ hf (fun _ => EReal.coe_ne_bot _) hμ MeasurableSet.univ]
  simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, ofPred_true, interior_univ, inter_univ]
  exact measure_mono (hne.subgradientImage_univ_subset_closure_convexHull hu)

/-- **The volume of a convex set as a total Monge–Ampère mass.** If a convex function `u` on `E` is
at bounded distance from the support function of a nonempty bounded convex set `K`, then its total
Monge–Ampère mass is `μ K`, for every measure `μ` that is absolutely continuous with respect to an
additive Haar measure. -/
theorem mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le {ν : Measure E}
    [ν.IsAddHaarMeasure] (hμ : μ ≪ ν) (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    mongeAmpereMeasure μ (fun x => (u x : EReal)) univ = μ K := by
  have hc : Continuous u := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have hfr : μ (frontier K) = 0 := hμ (hK.addHaar_frontier ν)
  refine le_antisymm ?_ ?_
  · rw [← measure_closure_of_null_frontier hfr, ← hK.convexHull_eq]
    exact mongeAmpereMeasure_univ_le_of_le_realSupportFunction_add μ hne fun x => by
      linarith [(abs_le.1 (hu x)).2]
  · rw [← measure_interior_of_null_frontier hfr,
      mongeAmpereMeasure_apply μ hconv.convex_epigraph_coe (fun _ => EReal.coe_ne_bot _) hμ
        MeasurableSet.univ]
    simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, ofPred_true, interior_univ, inter_univ]
    exact measure_mono (hb.interior_subset_subgradientImage_univ hc.lowerSemicontinuous fun x => by
      linarith [(abs_le.1 (hu x)).1])

variable [μ.IsAddHaarMeasure]

/-- The integral of the determinant of the Hessian of a twice differentiable convex function is its
total Monge–Ampère mass. -/
private theorem lintegral_det_hessianOperator_eq_mongeAmpereMeasure_univ
    (hconv : ConvexOn ℝ univ u) (hd : Differentiable ℝ u) (hd₂ : Differentiable ℝ (∇ u)) :
    ∫⁻ x, ENNReal.ofReal (hessianOperator u x).det ∂μ =
      mongeAmpereMeasure μ (fun x => (u x : EReal)) univ := by
  simp [mongeAmpereMeasure_coe_eq_withDensity_det μ hconv hd hd₂, fderiv_gradient]

/-- If a twice differentiable convex function `u` is at bounded distance from the support function
of a nonempty bounded convex set `K`, then the integral of the determinant of its Hessian is `μ K`,
in extended nonnegative reals. -/
theorem lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hd : Differentiable ℝ u) (hd₂ : Differentiable ℝ (∇ u))
    (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    ∫⁻ x, ENNReal.ofReal (hessianOperator u x).det ∂μ = μ K := by
  rw [lintegral_det_hessianOperator_eq_mongeAmpereMeasure_univ μ hconv hd hd₂,
    mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le μ AbsolutelyContinuous.rfl hK hne
      hb hconv hu]

/-- If a twice differentiable convex function `u` exceeds the support function of a bounded set by
at most a constant, then the determinant of its Hessian is integrable. -/
theorem integrable_det_hessianOperator_of_le_realSupportFunction_add
    (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hd : Differentiable ℝ u) (hd₂ : Differentiable ℝ (∇ u))
    (hu : ∀ x, u x ≤ realSupportFunction K x + C) :
    Integrable (fun x => (hessianOperator u x).det) μ := by
  -- The support function of `∅` is that of `{0}`.
  obtain ⟨L, hLne, hLb, hLu⟩ : ∃ L : Set E, L.Nonempty ∧ Bornology.IsBounded L ∧
      ∀ x, u x ≤ realSupportFunction L x + C := by
    obtain rfl | hne := K.eq_empty_or_nonempty
    · exact ⟨{0}, singleton_nonempty 0, Bornology.isBounded_singleton, by simpa using hu⟩
    · exact ⟨K, hne, hb, hu⟩
  have hpos (x : E) : (hessianOperator u x : E →ₗ[ℝ] E).IsPositive :=
    hconv.isPositive_hessianOperator univ_mem (Eventually.of_forall hd)
  have hmeas : Measurable fun x => (hessianOperator u x).det := by
    simpa only [fderiv_gradient] using measurable_det_fderiv ℝ (∇ u)
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x => (hpos x).det_nonneg),
    lintegral_det_hessianOperator_eq_mongeAmpereMeasure_univ μ hconv hd hd₂]
  exact ((mongeAmpereMeasure_univ_le_of_le_realSupportFunction_add μ hLne hLu).trans_lt
    (isBounded_convexHull.2 hLb).closure.measure_lt_top).ne

/-- **The volume of a convex set as an integral of Hessian determinants.** If a twice
differentiable convex function `u` is at bounded distance from the support function of a nonempty
bounded convex set `K`, then `∫ det (D²u) dμ = μ K`. -/
theorem integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hd : Differentiable ℝ u) (hd₂ : Differentiable ℝ (∇ u))
    (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    ∫ x, (hessianOperator u x).det ∂μ = μ.real K := by
  have hpos (x : E) : (hessianOperator u x : E →ₗ[ℝ] E).IsPositive :=
    hconv.isPositive_hessianOperator univ_mem (Eventually.of_forall hd)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => (hpos x).det_nonneg)
    (integrable_det_hessianOperator_of_le_realSupportFunction_add μ hb hconv hd hd₂ fun x => by
      linarith [(abs_le.1 (hu x)).2]).aestronglyMeasurable,
    lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le μ hK hne hb hconv hd hd₂ hu,
    Measure.real]

end MeasureTheory.Measure
