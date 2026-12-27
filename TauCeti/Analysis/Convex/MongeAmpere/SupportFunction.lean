/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Analysis.Calculus.BumpFunction.Semiconcavity

/-!
# The volume of a convex set as a total Monge–Ampère mass

Let `K` be a nonempty bounded convex set in a finite-dimensional real inner product space `E`, with
support function `h_K x = sup_{y ∈ K} ⟪y, x⟫`, and let `u : E → ℝ` be a convex function at bounded
distance from `h_K`. The subgradients of `u` fill `K` up to its frontier:

  `interior K ⊆ ∂u(E) ⊆ closure K`.

The frontier of a convex set is null, so the total Monge–Ampère mass of `u` is the volume of `K`
(`TauCeti.mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le`), and for `u` of class `C²`

  `μ K = ∫ det (D²u) dμ`

(`TauCeti.integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`). Such `u` exist for
every `K`: mollify the support function
(`Bornology.IsBounded.exists_contDiff_convexOn_abs_sub_realSupportFunction_le`).

Since support functions turn Minkowski combinations into linear combinations, this expresses the
volumes of all Minkowski combinations of convex sets `K i` through the determinants of the linear
combinations of fixed Hessians `D²(u i)`. This is how mixed volumes are compared with mixed
discriminants in `TauCeti.Analysis.Convex.MixedVolume.Minkowski`.

## Main statements

* `TauCeti.subgradientImage_univ_subset_closure`, `TauCeti.interior_subset_subgradientImage_univ`:
  the two inclusions, each from one of the two bounds on `u - h_K`;
* `TauCeti.mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le`: the total Monge–Ampère
  mass is the volume of `K`;
* `TauCeti.lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`,
  `TauCeti.integrable_det_hessianOperator_of_abs_sub_realSupportFunction_le` and
  `TauCeti.integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`: the `C²` case;
* `Bornology.IsBounded.exists_contDiff_convexOn_abs_sub_realSupportFunction_le`: smooth
  convex functions at bounded distance from a support function.

## References

* M. Gromov, *Convex sets and Kähler manifolds*, in *Advances in Differential Geometry and
  Topology*, World Scientific, 1990, 1–38, for volumes of Minkowski sums through gradient images of
  sums of convex functions.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §1.1.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of a bounded set is at distance at most `1` from a smooth convex
function: a mollification of it. -/
theorem Bornology.IsBounded.exists_contDiff_convexOn_abs_sub_realSupportFunction_le
    [FiniteDimensional ℝ E] {K : Set E} (hK : Bornology.IsBounded K) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ ConvexOn ℝ univ u ∧
      ∀ x, |u x - realSupportFunction K x| ≤ 1 := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_realSupportFunction hK
  obtain ⟨u, hu, -, hd, hconv⟩ := hL.exists_contDiff_lipschitzWith_dist_lt_convexOn convex_univ
    (convexOn_realSupportFunction hK) one_pos (subset_univ _) one_pos
  exact ⟨u, hu, hconv, fun x => by simpa only [Real.dist_eq] using (hd x).le⟩

namespace TauCeti

variable {K : Set E} {u : E → ℝ} {C : ℝ}

/-- If `u` exceeds the support function of a nonempty bounded convex set `K` by at most a constant,
then every subgradient of `u` lies in the closure of `K`. -/
theorem subgradientImage_univ_subset_closure [CompleteSpace E] (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K)
    (hu : ∀ x, u x ≤ realSupportFunction K x + C) :
    subgradientImage (innerₗ E) (fun x => (u x : EReal)) univ ⊆ closure K := by
  intro y hy
  obtain ⟨x, -, hx⟩ := (mem_subgradientImage_iff _).1 hy
  rw [mem_subdifferential_coe_iff] at hx
  rw [← hK.convexHull_eq, mem_closure_convexHull_iff_forall_inner_le_supportFunction]
  intro v
  rw [← coe_realSupportFunction hne (hb.image_inner v).bddAbove, EReal.coe_le_coe_iff]
  -- Test the subgradient inequality at `t • v` and let `t → ∞`.
  by_contra! hlt
  set D := C - u x + ⟪x, y⟫
  obtain ⟨t, ht⟩ := exists_gt (max 0 (D / (⟪y, v⟫ - realSupportFunction K v)))
  have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
  have h₁ := (div_lt_iff₀ (sub_pos.2 hlt)).1 ((le_max_right _ _).trans_lt ht)
  have h₂ := (hx (t • v)).trans (hu (t • v))
  rw [realSupportFunction_smul_right K ht0.le, innerₗ_apply_apply, inner_sub_left,
    real_inner_smul_left, real_inner_comm y v] at h₂
  simp only [D] at h₁
  linarith

variable [FiniteDimensional ℝ E]

/-- If a continuous function `u` is at least the support function of a bounded set `K` minus a
constant, then every interior point of `K` is a subgradient of `u`. -/
theorem interior_subset_subgradientImage_univ (hb : Bornology.IsBounded K) (hc : Continuous u)
    (hu : ∀ x, realSupportFunction K x - C ≤ u x) :
    interior K ⊆ subgradientImage (innerₗ E) (fun x => (u x : EReal)) univ := by
  intro y hy
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  -- `u - ⟪·, y⟫` grows at least like `ε ‖·‖`, so it has a minimum, where `y` is a subgradient.
  have hgrow (z : E) : ε * ‖z‖ - C ≤ u z - ⟪z, y⟫ := by
    have h := realSupportFunction_mono (nonempty_closedBall.2 hε.le) hball
      (hb.image_inner z).bddAbove
    rw [realSupportFunction_closedBall y z hε.le, real_inner_comm] at h
    linarith [hu z]
  obtain ⟨x, hx⟩ := Continuous.exists_forall_le (f := fun z => u z - ⟪z, y⟫) (by fun_prop)
    (tendsto_atTop_mono hgrow (tendsto_atTop_add_const_right _ _
      (tendsto_norm_cocompact_atTop.const_mul_atTop hε)))
  refine (mem_subgradientImage_iff _).2 ⟨x, mem_univ x, ?_⟩
  exact (mem_subdifferential_coe_iff_isMinOn_sub _ _).2 fun z _ => hx z

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The volume of a convex set as a total Monge–Ampère mass.** If a convex function `u` on `E` is
at bounded distance from the support function of a nonempty bounded convex set `K`, then its total
Monge–Ampère mass is `μ K`. -/
theorem mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    mongeAmpereMeasure μ (fun x => (u x : EReal)) univ = μ K := by
  have hepi : Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ p.2} := by
    simpa using hconv.convex_epigraph
  have hc : Continuous u := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have hfr : μ (frontier K) = 0 := hK.addHaar_frontier μ
  rw [mongeAmpereMeasure_apply μ hepi (fun _ => EReal.coe_ne_bot _) Measure.AbsolutelyContinuous.rfl
    MeasurableSet.univ]
  simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, ofPred_true, interior_univ, inter_univ]
  refine le_antisymm ?_ ?_
  · rw [← measure_closure_of_null_frontier hfr]
    exact measure_mono (subgradientImage_univ_subset_closure hK hne hb fun x => by
      linarith [(abs_le.1 (hu x)).2])
  · rw [← measure_interior_of_null_frontier hfr]
    exact measure_mono (interior_subset_subgradientImage_univ hb hc fun x => by
      linarith [(abs_le.1 (hu x)).1])

/-- If a `C²` convex function `u` is at bounded distance from the support function of a nonempty
bounded convex set `K`, then the integral of the determinant of its Hessian is `μ K`, in extended
nonnegative reals. -/
theorem lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hsmooth : ContDiff ℝ 2 u) (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    ∫⁻ x, ENNReal.ofReal (hessianOperator u x).det ∂μ = μ K := by
  have hepi : Convex ℝ {p : E × ℝ | (u p.1 : EReal) ≤ p.2} := by
    simpa using hconv.convex_epigraph
  have h := mongeAmpereMeasure_eq_withDensity_det μ hepi (fun _ => EReal.coe_ne_bot _)
    (fun x _ => by simpa using (hsmooth.differentiable two_ne_zero).differentiableAt)
    (fun x _ => by simpa using (hsmooth.contDiffAt.hasFDerivAt_gradient (x := x)).differentiableAt)
  rw [← mongeAmpereMeasure_univ_eq_of_abs_sub_realSupportFunction_le μ hK hne hb hconv hu, h]
  simp [fderiv_gradient]

/-- If a `C²` convex function `u` is at bounded distance from the support function of a nonempty
bounded convex set, then the determinant of its Hessian is integrable. -/
theorem integrable_det_hessianOperator_of_abs_sub_realSupportFunction_le (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hsmooth : ContDiff ℝ 2 u) (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    Integrable (fun x => (hessianOperator u x).det) μ := by
  have hcont : Continuous fun x => (hessianOperator u x).det :=
    ContinuousLinearMap.continuous_det.comp
      (hsmooth.contDiff_hessianOperator (m := 0) (by simp)).continuous
  rw [← lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable
    (Eventually.of_forall fun _ =>
      (hconv.isPositive_hessianOperator univ_mem hsmooth.contDiffAt).det_nonneg),
    lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le μ hK hne hb hconv hsmooth hu]
  exact hb.measure_lt_top.ne

/-- **The volume of a convex set as an integral of Hessian determinants.** If a `C²` convex function
`u` is at bounded distance from the support function of a nonempty bounded convex set `K`, then
`∫ det (D²u) dμ = μ K`. -/
theorem integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le (hK : Convex ℝ K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K) (hconv : ConvexOn ℝ univ u)
    (hsmooth : ContDiff ℝ 2 u) (hu : ∀ x, |u x - realSupportFunction K x| ≤ C) :
    ∫ x, (hessianOperator u x).det ∂μ = μ.real K := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ =>
      (hconv.isPositive_hessianOperator univ_mem hsmooth.contDiffAt).det_nonneg)
    (integrable_det_hessianOperator_of_abs_sub_realSupportFunction_le μ hK hne hb hconv hsmooth
      hu).aestronglyMeasurable,
    lintegral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le μ hK hne hb hconv hsmooth hu,
    Measure.real]

end TauCeti
