/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Riemannian
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus.ReturnDerivative
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.Riemannian.OneForm.PrescribedDual
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# The suspension field as the metric dual of the time form

Let `φ : M ≃ₘ⟮I, I⟯ M` be a diffeomorphism and `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` its
smooth mapping torus, with time form `dt` (`TauCeti.SmoothMappingTorus.timeForm`) and suspension
vector field `T = ∂_t` (`TauCeti.SmoothMappingTorus.timeVectorField`). Since `dt (T) = 1`, there
is a smooth Riemannian metric on `Y_φ` for which `T` is the metric dual `(dt)♯` of the time form,
when `M` is σ-compact and finite-dimensional
(`TauCeti.SmoothMappingTorus.exists_contMDiffRiemannianMetric_metricDual_timeForm`). When `φ` is
an isometry of a metric `g` on `M`, the metric `dt² + g`
(`TauCeti.SmoothMappingTorus.productMetric`) is one such metric
(`TauCeti.SmoothMappingTorus.metricDual_timeForm_productMetric`).

For every metric with `(dt)♯ = T`, the dynamics of the closed one-form `dt` is that of the
suspension. Its negative dual flow, the flow of `-(dt)♯`, is the suspension flow run backwards,
`[t, x] ↦ [t - s, x]` (`TauCeti.SmoothMappingTorus.flowOf_neg_metricDual_timeForm`). It lowers the
circle coordinate at unit speed, so `dt` drops by `s` along a trajectory of duration `s`
(`TauCeti.SmoothMappingTorus.proj_flowOf_neg_metricDual_timeForm`), and the dual has unit length
(`TauCeti.SmoothMappingTorus.norm_metricDual_timeForm`). Its time-`k` map returns each fibre to
itself by `φ ^ (-k)` (`TauCeti.SmoothMappingTorus.flowOf_neg_metricDual_timeForm_intCast_mk`): the
downward return map of the fibre over `[t]` is `φ⁻¹`. The closed orbits of the negative dual flow
are therefore those of the suspension flow, traversed downward: the flow returns `[t, x]` to itself
at time `s` exactly when `s` is a multiple of the least period of `x` under `φ`
(`TauCeti.SmoothMappingTorus.isFixedPt_flowOf_neg_metricDual_timeForm_mk_iff`).

## Main results

* `TauCeti.SmoothMappingTorus.exists_contMDiffRiemannianMetric_metricDual_timeForm`: a smooth
  metric with `(dt)♯ = T`.
* `TauCeti.SmoothMappingTorus.metricDual_timeForm_productMetric`: for an isometry, `dt² + g` is
  such a metric.
* `TauCeti.SmoothMappingTorus.flowOf_neg_timeVectorField`: the flow of `-T` is the suspension flow
  run backwards.
* `TauCeti.SmoothMappingTorus.flowOf_neg_metricDual_timeForm`: the negative dual flow of `dt` is
  the suspension flow run backwards.
* `TauCeti.SmoothMappingTorus.isFixedPt_flowOf_neg_metricDual_timeForm_mk_iff`: its periods at
  `[t, x]` are the multiples of the least period of `x`.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002), §1,
  Example 1.9 (the mapping torus of a diffeomorphism and the closed one-form `dt`).
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]

/-! ### Metrics for which the suspension field is the dual of the time form -/

/-- **The suspension field is the metric dual of the time form** for some smooth Riemannian metric
on the mapping torus of a diffeomorphism of a σ-compact finite-dimensional manifold. -/
theorem exists_contMDiffRiemannianMetric_metricDual_timeForm [SigmaCompactSpace M]
    (φ : M ≃ₘ⟮I, I⟯ M) :
    ∃ g : ContMDiffRiemannianMetric (𝓘(ℝ).prod I) ∞ (ℝ × E)
        (fun y : SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod I) y),
      letI : RiemannianBundle (fun y : SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod I) y) :=
        ⟨g.toRiemannianMetric⟩
      RoughForm.metricDual (timeForm φ).val = timeVectorField φ :=
  (timeForm φ).isSmoothForm.exists_contMDiffRiemannianMetric_metricDual_eq (n := ⊤)
    (contMDiff_timeVectorField φ) fun y ↦ by simp

/-- **For an isometry `Φ` of `(M, g)`, the suspension field is the dual of the time form for the
metric `dt² + g`** (`TauCeti.SmoothMappingTorus.productMetric`): at `[t, x]` it is the image of
the unit vector `(1, 0)`, which pairs with the image of `(b, v)` to `b`. -/
theorem metricDual_timeForm_productMetric [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (Φ : Isom I M) :
    letI : RiemannianBundle
        (fun y : SmoothMappingTorus Φ.toDiffeomorph ↦ TangentSpace (𝓘(ℝ).prod I) y) :=
      ⟨(productMetric Φ).toRiemannianMetric⟩
    RoughForm.metricDual (timeForm Φ.toDiffeomorph).val = timeVectorField Φ.toDiffeomorph := by
  let : RiemannianBundle
      (fun y : SmoothMappingTorus Φ.toDiffeomorph ↦ TangentSpace (𝓘(ℝ).prod I) y) :=
    ⟨(productMetric Φ).toRiemannianMetric⟩
  funext y
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective Φ.toDiffeomorph y
  rw [uncurry_apply_pair]
  refine (RoughForm.eq_metricDual_iff.2 fun w ↦ ?_).symm
  -- Every tangent vector of the mapping torus is the image of a tangent vector `(b, v)` of
  -- `ℝ × M`, since the quotient map is a local diffeomorphism.
  obtain ⟨w, rfl⟩ := ((isLocalDiffeomorph_uncurry_mk (n := ∞) Φ.toDiffeomorph).isInvertible_mfderiv
    (by simp) (t, x)).surjective w
  rw [timeVectorField_mk, timeForm_apply_mfderiv_uncurry_mk]
  refine ((productMetric Φ).inner_eq (mk Φ.toDiffeomorph t x) _ _).trans ?_
  rw [productMetric_inner_mfderiv_uncurry_mk, Manifold.inner_tangentSpace_prod,
    ContinuousLinearEquiv.apply_symm_apply, Manifold.inner_tangentSpace_vectorSpace]
  simp only [inner_zero_left, add_zero]
  -- The tangent vectors of `ℝ` are real numbers, and `fromTangentSpace` is the identity on them.
  exact (Real.inner_apply _ _).trans (one_mul _)

/-! ### The negative dual flow of the time form -/

variable (φ : M ≃ₘ⟮I, I⟯ M) [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
/-- **The flow of `-T` is the suspension flow run backwards**: `flowOf (-T) s [t, x] = [t - s, x]`.
-/
@[simp high]
theorem flowOf_neg_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    flowOf (-timeVectorField φ) s y = flow φ (-s) y := by
  simpa using flowOf_eq_of_isMIntegralCurve
    ((contMDiff_timeVectorField (n := 1) φ).neg_section) (isMIntegralCurve_flow φ y).comp_neg s

variable [RiemannianBundle (fun y : SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod I) y)]
  {φ}

/-- **The negative dual flow of the time form is the suspension flow run backwards**, for a metric
in which the suspension field is the dual of the time form. -/
theorem flowOf_neg_metricDual_timeForm
    (h : RoughForm.metricDual (timeForm φ).val = timeVectorField φ) (s : ℝ)
    (y : SmoothMappingTorus φ) :
    flowOf (-RoughForm.metricDual (timeForm φ).val) s y = flow φ (-s) y := by
  rw [h, flowOf_neg_timeVectorField]

/-- The negative dual flow of the time form moves `[t, x]` to `[t - s, x]` in time `s`. -/
theorem flowOf_neg_metricDual_timeForm_mk
    (h : RoughForm.metricDual (timeForm φ).val = timeVectorField φ) (s t : ℝ) (x : M) :
    flowOf (-RoughForm.metricDual (timeForm φ).val) s (mk φ t x) = mk φ (t - s) x := by
  rw [flowOf_neg_metricDual_timeForm h, flow_mk, sub_eq_add_neg]

/-- **The downward return map is `φ⁻¹`**: in integer time `k`, the negative dual flow of the time
form returns the fibre over `[t]` to itself by `φ ^ (-k)`. -/
theorem flowOf_neg_metricDual_timeForm_intCast_mk
    (h : RoughForm.metricDual (timeForm φ).val = timeVectorField φ) (k : ℤ) (t : ℝ) (x : M) :
    flowOf (-RoughForm.metricDual (timeForm φ).val) k (mk φ t x) = mk φ t ((φ ^ (-k)) x) := by
  rw [flowOf_neg_metricDual_timeForm h, ← Int.cast_neg, flow_intCast_mk]

/-- **The negative dual flow lowers the circle coordinate at unit speed**: along a trajectory of
duration `s`, the time form drops by `s`. -/
theorem proj_flowOf_neg_metricDual_timeForm
    (h : RoughForm.metricDual (timeForm φ).val = timeVectorField φ) (s : ℝ)
    (y : SmoothMappingTorus φ) :
    proj φ (flowOf (-RoughForm.metricDual (timeForm φ).val) s y) = proj φ y - s := by
  rw [flowOf_neg_metricDual_timeForm h, proj_flow, AddCircle.coe_neg, sub_eq_add_neg]

/-- **The closed orbits of the negative dual flow are the downward suspension orbits**: it returns
`[t, x]` to itself at time `s` exactly when `s` is an integer multiple of the least period of `x`
under `φ`. -/
theorem isFixedPt_flowOf_neg_metricDual_timeForm_mk_iff
    (h : RoughForm.metricDual (timeForm φ).val = timeVectorField φ) {s t : ℝ} {x : M} :
    IsFixedPt (flowOf (-RoughForm.metricDual (timeForm φ).val) s) (mk φ t x) ↔
      s ∈ AddSubgroup.zmultiples (minimalPeriod φ x : ℝ) := by
  rw [IsFixedPt, flowOf_neg_metricDual_timeForm h, ← IsFixedPt,
    isFixedPt_flow_mk_iff_mem_zmultiples, neg_mem_iff]

omit [I.Boundaryless] in
/-- For a metric in which the suspension field is the dual of the time form, the dual has unit
length. -/
theorem norm_metricDual_timeForm (h : RoughForm.metricDual (timeForm φ).val = timeVectorField φ)
    (y : SmoothMappingTorus φ) : ‖RoughForm.metricDual (timeForm φ).val y‖ = 1 := by
  have hsq := RoughForm.apply_metricDual (α := (timeForm φ).val) (x := y)
  rw [h, timeForm_timeVectorField, ← h] at hsq
  -- `‖(dt)♯‖² = dt (T) = 1`, and norms are nonnegative.
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq.symm

end SmoothMappingTorus

end TauCeti
