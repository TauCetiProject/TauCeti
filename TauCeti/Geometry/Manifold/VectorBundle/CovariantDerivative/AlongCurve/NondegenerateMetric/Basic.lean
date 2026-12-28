/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Compatibility with a nondegenerate metric along a curve

Let `g` be a symmetric nondegenerate metric on `M`, of any signature and of class `C^k` with
`k ≠ 0`, and let `∇` be a covariant derivative on `TM` compatible with `g`. This file proves the
product rule

`(d/dt) g(V, W) = g(D V / dt, W) + g(V, D W / dt)`

for tangent fields `V`, `W` along a curve, and its two standard consequences:

* along a curve, the pairing `g(V, W)` of two parallel fields is constant, so parallel transport
  preserves `g`;
* the pairing `g(γ', γ')` of the velocity of a geodesic of `∇` with itself is constant. For a
  Lorentzian metric this says that a geodesic is timelike, null or spacelike throughout.

These are stated for any connection compatible with `g`; in particular they hold for every
Levi-Civita connection of `g`, through
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.isMetricCompatible`. The
product rule is the specialization of `CovariantDerivative.hasDerivWithinAt_apply_alongCurveWithin`
to the pairing `g`.

## Main results

All results except the last live in the namespace
`TauCeti.Manifold.ContMDiffNondegenerateMetric`.

* `IsMetricCompatible.hasDerivWithinAt_apply_alongCurveWithin` and
  `IsMetricCompatible.hasDerivAt_apply_alongCurve`: the product rule within a parameter set and
  with unrestricted derivatives, with the differentiability and `derivWithin`/`deriv` forms
  `IsMetricCompatible.differentiableWithinAt_apply`,
  `IsMetricCompatible.derivWithin_apply_alongCurveWithin`,
  `IsMetricCompatible.differentiableAt_apply` and `IsMetricCompatible.deriv_apply_alongCurve`.
* `IsMetricCompatible.apply_eq_of_alongCurveWithin_eq_zero`: parallel fields along a curve have
  constant pairing on a preconnected parameter set.
* `CovariantDerivative.IsGeodesicOn.apply_curveVelocityWithin_self_eq`: a geodesic of the
  connection has constant `g(γ', γ')` on a preconnected parameter set.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3: covariant differentiation along curves, parallel translation and geodesics.
* `TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed`: the positive-definite argument
  for constant speed, followed here with `g` in place of the inner product.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {V W : ∀ r, TangentSpace I (γ r)}

/-- **The product rule along a curve** for a covariant derivative compatible with a nondegenerate
metric: for two tangent fields along a differentiable real curve whose coordinate readings are
differentiable within `s` at `t`, `(d/dt) g(V, W) = g(D V / dt, W) + g(V, D W / dt)` within `s`
at `t`. -/
theorem IsMetricCompatible.hasDerivWithinAt_apply_alongCurveWithin (h : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t) :
    HasDerivWithinAt (fun r ↦ g (γ r) (V r) (W r))
      (g (γ t) (alongCurveWithin cov γ V s t) (W t) +
        g (γ t) (V t) (alongCurveWithin cov γ W s t)) s t :=
  CovariantDerivative.hasDerivWithinAt_apply_alongCurveWithin
    (fun _ _ hY hZ ↦ g.mdifferentiableAt_apply hk hY hZ)
    (fun _ _ hY hZ v ↦ h.mvfderiv_eq hY hZ v)
    hγ hV hW

/-- The pairing `g(V, W)` of two tangent fields along a differentiable real curve, whose coordinate
readings are differentiable within `s` at `t`, is differentiable within `s` at `t`. -/
theorem IsMetricCompatible.differentiableWithinAt_apply (h : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t) :
    DifferentiableWithinAt ℝ (fun r ↦ g (γ r) (V r) (W r)) s t :=
  (h.hasDerivWithinAt_apply_alongCurveWithin hk hγ hV hW).differentiableWithinAt

/-- The product rule along a curve for a covariant derivative compatible with a nondegenerate
metric, as an identity for `derivWithin`. -/
theorem IsMetricCompatible.derivWithin_apply_alongCurveWithin (h : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t) :
    derivWithin (fun r ↦ g (γ r) (V r) (W r)) s t =
      g (γ t) (alongCurveWithin cov γ V s t) (W t) +
        g (γ t) (V t) (alongCurveWithin cov γ W s t) := by
  by_cases hu : UniqueDiffWithinAt ℝ s t
  · exact (h.hasDerivWithinAt_apply_alongCurveWithin hk hγ hV hW).derivWithin hu
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu,
      alongCurveWithin_of_not_uniqueDiffWithinAt cov γ _ hu]

/-- The product rule along a curve for a covariant derivative compatible with a nondegenerate
metric, with unrestricted derivatives: `(d/dt) g(V, W) = g(D V / dt, W) + g(V, D W / dt)`. -/
theorem IsMetricCompatible.hasDerivAt_apply_alongCurve (h : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) :
    HasDerivAt (fun r ↦ g (γ r) (V r) (W r))
      (g (γ t) (alongCurve cov γ V t) (W t) + g (γ t) (V t) (alongCurve cov γ W t)) t := by
  apply hasDerivWithinAt_univ.mp
  simpa only [alongCurveWithin_univ] using
    h.hasDerivWithinAt_apply_alongCurveWithin (s := Set.univ)
      hk hγ.mdifferentiableWithinAt hV.differentiableWithinAt hW.differentiableWithinAt

/-- The pairing `g(V, W)` of two tangent fields along a differentiable real curve, whose coordinate
readings are differentiable at `t`, is differentiable at `t`. -/
theorem IsMetricCompatible.differentiableAt_apply (h : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) :
    DifferentiableAt ℝ (fun r ↦ g (γ r) (V r) (W r)) t :=
  (h.hasDerivAt_apply_alongCurve hk hγ hV hW).differentiableAt

/-- The product rule along a curve for a covariant derivative compatible with a nondegenerate
metric, as an identity for `deriv`. -/
theorem IsMetricCompatible.deriv_apply_alongCurve (h : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) :
    deriv (fun r ↦ g (γ r) (V r) (W r)) t =
      g (γ t) (alongCurve cov γ V t) (W t) + g (γ t) (V t) (alongCurve cov γ W t) :=
  (h.hasDerivAt_apply_alongCurve hk hγ hV hW).deriv

/-- **Parallel transport preserves a compatible nondegenerate metric.** On a preconnected
parameter set `s`, two tangent fields along a differentiable curve that
have differentiable coordinate readings and are parallel, `D V / dt = D W / dt = 0` on `s`, have
the same pairing `g(V, W)` at every two parameters of `s`. -/
theorem IsMetricCompatible.apply_eq_of_alongCurveWithin_eq_zero (h : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hconn : IsPreconnected s)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s)
    (hV : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t)
    (hV₀ : ∀ t ∈ s, alongCurveWithin cov γ V s t = 0)
    (hW₀ : ∀ t ∈ s, alongCurveWithin cov γ W s t = 0) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g (γ a) (V a) (W a) = g (γ b) (V b) (W b) := by
  have hderiv (t : ℝ) (ht : t ∈ s) :
      HasDerivWithinAt (fun r ↦ g (γ r) (V r) (W r)) 0 s t := by
    simpa only [hV₀ t ht, hW₀ t ht, map_zero, zero_apply, add_zero] using
      h.hasDerivWithinAt_apply_alongCurveWithin hk (hγ t ht) (hV t ht) (hW t ht)
  exact IsPreconnected.eq_of_hasDerivWithinAt_zero hconn hderiv ha hb

/-- **A geodesic of a compatible connection has constant `g(γ', γ')`.**  Along a geodesic of a
connection compatible with a nondegenerate metric `g` of any signature, on a preconnected parameter
set, the pairing of the velocity with itself takes the same value at every two parameters.  In
particular its sign is constant: for a Lorentzian metric a geodesic is timelike throughout, or
nowhere. -/
theorem _root_.CovariantDerivative.IsGeodesicOn.apply_curveVelocityWithin_self_eq
    (h : cov.IsGeodesicOn γ s) (hg : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hconn : IsPreconnected s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g (γ a) (curveVelocityWithin I γ s a) (curveVelocityWithin I γ s a) =
      g (γ b) (curveVelocityWithin I γ s b) (curveVelocityWithin I γ s b) := by
  have hcoord (t : ℝ) (ht : t ∈ s) :
      DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn h.contMDiffOn ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hpar (t : ℝ) (ht : t ∈ s) :
      alongCurveWithin cov γ (curveVelocityWithin I γ s) s t = 0 := by
    rw [← accelerationWithin_def, h.accelerationWithin_eq_zero t ht]
  exact hg.apply_eq_of_alongCurveWithin_eq_zero hk hconn h.mdifferentiableOn hcoord hcoord hpar hpar
    ha hb

end TauCeti.Manifold.ContMDiffNondegenerateMetric
