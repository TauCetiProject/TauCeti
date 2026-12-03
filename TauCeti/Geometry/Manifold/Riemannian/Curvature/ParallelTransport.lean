/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AlongCurve

/-!
# Parallel transport of Riemannian curvature

`CovariantDerivative.hasParallelCurvature_iff_forall_curvatureTensor_eq_of_alongCurve_eq_zero`
characterizes `CovariantDerivative.HasParallelCurvature` by endpoint comparison of parallel
fields. It uses the covariant product rule for curvature along curves and radial parallel
transport on normal balls.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, §3.3.2, equation (3.3.7),
  pp. 103–104 (parallel transport as the unique solution of the parallel-field equation).
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 7
  (local symmetry and the condition of parallel curvature).
-/

public section

open Bundle FiberBundle Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "∇" => leviCivitaConnection I M
local notation "R" => curvatureTensor (leviCivitaConnection I M)

/-- The Levi-Civita connection has parallel curvature exactly when parallel transport
intertwines curvature at the endpoints of every differentiable path. Transport is expressed
by parallel fields: if `Z` starts with the curvature of `U`, `V` and `W`, it ends with
their curvature as well. -/
theorem hasParallelCurvature_iff_forall_curvatureTensor_eq_of_alongCurve_eq_zero :
    ∇.HasParallelCurvature ↔
      ∀ {γ : ℝ → M} {a b : ℝ} {U V W Z : ∀ t, TangentSpace I (γ t)},
        (∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ) I.tangent
          (fun r ↦ TotalSpace.mk' E (γ r) (U r)) t ∧ alongCurve ∇ γ U t = 0) →
        (∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ) I.tangent
          (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t ∧ alongCurve ∇ γ V t = 0) →
        (∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ) I.tangent
          (fun r ↦ TotalSpace.mk' E (γ r) (W r)) t ∧ alongCurve ∇ γ W t = 0) →
        (∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ) I.tangent
          (fun r ↦ TotalSpace.mk' E (γ r) (Z r)) t ∧ alongCurve ∇ γ Z t = 0) →
        R (γ a) (U a) (V a) (W a) = Z a → R (γ b) (U b) (V b) (W b) = Z b := by
  constructor
  · intro h γ a b U V W Z hU hV hW hZ hinit
    exact h.curvatureTensor_eq_of_alongCurve_eq_zero
      (isMetricCompatible_leviCivitaConnection I (M := M)) isPreconnected_uIcc
      hU hV hW hZ left_mem_uIcc right_mem_uIcc hinit
  · intro h
    refine ∇.hasParallelCurvature_iff.mpr fun p ↦ ?_
    ext x u v w : 4
    -- Realize the test vector and the curvature inputs by radial parallel fields.
    obtain ⟨r, hr, hn⟩ := exists_isNormalDomain_ball (I := I) p
    have hx : Continuous (fun t : ℝ ↦ t • x) := continuous_id.smul continuous_const
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, t • x ∈ Metric.ball 0 r :=
      hx.continuousAt (by simpa only [zero_smul] using
        Metric.ball_mem_nhds (0 : TangentSpace I p) hr)
    obtain ⟨l, r', h0, hI, hs⟩ := exists_Icc_mem_subset_of_mem_nhds hnear
    let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • x)
    let e := stdOrthonormalBasis ℝ (TangentSpace I p)
    let P (z : TangentSpace I p) (t : ℝ) : TangentSpace I (γ t) :=
      hn.radialParallelLinearMap e x (h0.1.trans h0.2) hs t z
    have hp (z : TangentSpace I p) (t : ℝ) (ht : t ∈ Icc l r') :
        MDifferentiableAt 𝓘(ℝ) I.tangent (fun s ↦ TotalSpace.mk' E (γ s) (P z s)) t ∧
          alongCurve ∇ γ (P z) t = 0 :=
      hn.mdifferentiableAt_radialParallelLinearMap_apply_and_alongCurve_eq_zero
        e x (h0.1.trans h0.2) hs z ht
    have hγ0 : γ 0 = p := by simp only [γ, zero_smul, riemannianExp_zero]
    have hP0 (z : TangentSpace I p) : P z 0 = z :=
      hn.radialParallelLinearMap_apply_zero e x _ hs z
    have heq : ∀ᶠ t in 𝓝 (0 : ℝ),
        R (γ t) (P u t) (P v t) (P w t) = P (R p u v w) t := by
      filter_upwards [hI] with t ht
      have hi z y (hy : y ∈ uIcc 0 t) := hp z y (uIcc_subset_Icc h0 ht hy)
      exact h (γ := γ) (U := P u) (V := P v) (W := P w) (Z := P (R p u v w))
        (hi u) (hi v) (hi w) (hi (R p u v w))
        (by simp only [hP0]
            -- Compare in `E`: each `TangentSpace I q` is definitionally `E`.
            exact congrArg (fun q ↦ (R q u v w : E)) hγ0)
    have hd := alongCurve_congr ∇ γ (fun t ↦ R (γ t) (P u t) (P v t) (P w t)) heq
    rw [(hp (R p u v w) 0 h0).2] at hd
    have hprod := ∇.alongCurve_curvatureTensor_eq_of_alongCurve_eq_zero
      (hp u 0 h0).1 (hp v 0 h0).1 (hp w 0 h0).1 (hp u 0 h0).2 (hp v 0 h0).2 (hp w 0 h0).2
    have hvel : curveVelocity I γ 0 = x := curveVelocity_riemannianExp_smul_zero p x
    simp only [hprod, hP0, hvel] at hd
    simp only [LinearMap.zero_apply]
    -- Compare derivative values in `E`, again using `TangentSpace I q` definitionally.
    exact (congrArg (fun q ↦ (∇.derivCurvatureTensor ∇ q x u v w : E)) hγ0).symm.trans hd

end CovariantDerivative
