/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Convex.Subdifferential.SupportFunction

/-!
# The volume of a convex set as a total Monge–Ampère mass

Let `K` be a nonempty bounded convex set in a finite-dimensional real inner product space `E`, with
support function `h_K x = sup_{y ∈ K} ⟪y, x⟫`, and let `u : E → ℝ` be a convex function at bounded
distance from `h_K`. The subgradients of `u` fill `K` up to its frontier:

  `interior K ⊆ ∂u(E) ⊆ closure K`.

The frontier of a convex set is null, so the total Monge–Ampère mass of `u` is the volume of `K`
(`MeasureTheory.Measure.mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le`), and for `u`
twice differentiable

  `μ K = ∫ det (D²u) dμ`

(`MeasureTheory.Measure.integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`). Such
`u` exist for every `K`: mollify the support function
(`Bornology.IsBounded.exists_contDiff_convexOn_abs_sub_realSupportFunction_le`).

Since support functions turn Minkowski combinations into linear combinations, this expresses the
volumes of all Minkowski combinations of convex sets `K i` through the determinants of the linear
combinations of fixed Hessians `D²(u i)`. This is how mixed volumes are compared with mixed
discriminants in `TauCeti.Analysis.Convex.MixedVolume.Minkowski`.

## Main statements

* `MeasureTheory.Measure.mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le`:
  the total Monge–Ampère mass is the volume of `K`;
* `MeasureTheory.Measure.lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`,
  `MeasureTheory.Measure.integrable_det_hessianOperator_of_abs_sub_realSupportFunction_le` and
  `MeasureTheory.Measure.integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`: the
  twice differentiable case.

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
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The volume of a convex set as a total Monge–Ampère mass.** If a convex function `u` on `E` is
at bounded distance from the support function of a nonempty bounded convex set `K`, then its total
Monge–Ampère mass is `μ K`. -/
theorem mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    mongeAmpereMeasure μ (fun x => (u x : EReal)) univ = μ K := by
  have hc : Continuous u := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have hfr : μ (frontier K) = 0 := hK.addHaar_frontier μ
  rw [mongeAmpereMeasure_apply μ hconv.convex_epigraph_coe (fun _ => EReal.coe_ne_bot _)
    AbsolutelyContinuous.rfl MeasurableSet.univ]
  simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, ofPred_true, interior_univ, inter_univ]
  refine le_antisymm ?_ ?_
  · rw [← measure_closure_of_null_frontier hfr, ← hK.convexHull_eq]
    exact measure_mono (hne.subgradientImage_univ_subset_closure_convexHull fun x => by
      linarith [(abs_le.1 (hu x)).2])
  · rw [← measure_interior_of_null_frontier hfr]
    exact measure_mono (hb.interior_subset_subgradientImage_univ hc fun x => by
      linarith [(abs_le.1 (hu x)).1])

/-- If a twice differentiable convex function `u` is at bounded distance from the support function
of a nonempty bounded convex set `K`, then the integral of the determinant of its Hessian is `μ K`,
in extended nonnegative reals. -/
theorem lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hd : Differentiable ℝ u) (hd₂ : Differentiable ℝ (∇ u))
    (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    ∫⁻ x, ENNReal.ofReal (hessianOperator u x).det ∂μ = μ K := by
  have h := mongeAmpereMeasure_eq_withDensity_det μ hconv.convex_epigraph_coe
    (fun _ => EReal.coe_ne_bot _) (fun x _ => by simpa using hd x) (fun x _ => by simpa using hd₂ x)
  rw [← mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le μ hK hne hb hconv hu, h]
  simp [fderiv_gradient]

/-- If a twice differentiable convex function `u` is at bounded distance from the support function
of a bounded set, then the determinant of its Hessian is integrable. -/
theorem integrable_det_hessianOperator_of_abs_sub_realSupportFunction_le
    (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hd : Differentiable ℝ u) (hd₂ : Differentiable ℝ (∇ u))
    (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    Integrable (fun x => (hessianOperator u x).det) μ := by
  -- The support function of `K` is that of its convex hull, and that of `∅` is that of `{0}`.
  obtain ⟨L, hL, hLne, hLb, hLu⟩ : ∃ L : Set E, Convex ℝ L ∧ L.Nonempty ∧ Bornology.IsBounded L ∧
      ∀ x, |u x - realSupportFunction L x| ≤ C := by
    obtain rfl | hne := K.eq_empty_or_nonempty
    · exact ⟨{0}, convex_singleton 0, singleton_nonempty 0, Bornology.isBounded_singleton,
        by simpa using hu⟩
    · exact ⟨convexHull ℝ K, convex_convexHull ℝ K, hne.convexHull, isBounded_convexHull.2 hb,
        by simpa using hu⟩
  have hpos (x : E) : (hessianOperator u x : E →ₗ[ℝ] E).IsPositive :=
    hconv.isPositive_hessianOperator univ_mem (Eventually.of_forall hd)
  have hmeas : Measurable fun x => (hessianOperator u x).det := by
    simpa only [fderiv_gradient] using measurable_det_fderiv ℝ (∇ u)
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x => (hpos x).det_nonneg),
    lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le μ hL hLne hLb hconv hd hd₂
      hLu]
  exact hLb.measure_lt_top.ne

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
    (integrable_det_hessianOperator_of_abs_sub_realSupportFunction_le μ hb hconv hd hd₂
      hu).aestronglyMeasurable,
    lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le μ hK hne hb hconv hd hd₂ hu,
    Measure.real]

end MeasureTheory.Measure
