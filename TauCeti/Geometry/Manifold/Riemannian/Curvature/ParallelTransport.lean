/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AlongCurve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame

/-!
# Parallel curvature and parallel transport

The Levi-Civita curvature tensor of a Riemannian manifold is parallel, `∇R = 0`, exactly when
parallel transport preserves it. This file proves the two converse statements, and so the two
characterizations, in which the transports are taken along geodesics only:

* `R(U, V) W` is parallel along every geodesic whenever `U`, `V` and `W` are;
* the curvature pairing `⟪R(U, V) W, Z⟫` of four parallel fields is constant along every
  geodesic on a preconnected parameter set.

The forward implications hold along arbitrary differentiable curves and for an arbitrary
connection (`CovariantDerivative.HasParallelCurvature.alongCurveWithin_curvatureTensor_eq_zero`
and its metric consequence
`CovariantDerivative.HasParallelCurvature.inner_curvatureTensor_eq_of_alongCurveWithin_eq_zero`).
Hence a hypothesis about all differentiable curves implies the geodesic one, and the converse
proved here is the stronger one.

For the converse, the derivative of `R(U, V) W` along a curve is
`(∇_γ' R)(U, V) W` plus the terms with a covariant derivative of `U`, `V` or `W`.
Given a point `x`, a direction `v` and three vectors at `x`, take the geodesic leaving `x` with
velocity `v` and extend the vectors to parallel fields along it; then the remaining term is
`(∇_v R)` evaluated on the three vectors. In the scalar form the pairing with a fourth parallel
field is constant, so by metric compatibility its derivative `⟪(∇_v R)(u₁, u₂) u₃, u₄⟫`
vanishes for every `u₄`.

The file also characterizes parallel curvature by endpoint comparison along arbitrary
differentiable paths, using the covariant product rule for curvature along curves and radial
parallel transport on normal balls.

## Main results

* `TauCeti.Manifold.hasParallelCurvature_iff_forall_isGeodesicCurveOn_alongCurveWithin_eq_zero`:
  `∇R = 0` exactly when curvature applied to three parallel fields along any geodesic is
  parallel.
* `TauCeti.Manifold.hasParallelCurvature_iff_forall_isGeodesicCurveOn_inner_curvatureTensor_eq`:
  `∇R = 0` exactly when parallel transport along geodesics preserves the curvature pairing.
* `CovariantDerivative.hasParallelCurvature_iff_forall_curvatureTensor_eq_of_alongCurve_eq_zero`:
  `∇R = 0` exactly when parallel transport intertwines curvature at the endpoints of every
  differentiable path.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, third edition, §3.3.2,
  equation (3.3.7), pp. 103–104 (parallel transport as the unique solution of the
  parallel-field equation).
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapters 4 and 7
  (local symmetry and the condition of parallel curvature).
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Through every tangent vector `(x, v)` passes a geodesic on an open interval around `0`
along which every tangent vector at `x` extends to a parallel field. -/
private theorem exists_isGeodesicCurveOn_forall_exists_parallel (x : M)
    (v : TangentSpace I x) :
    ∃ (γ : ℝ → M) (c d : ℝ), (0 : ℝ) ∈ Ioo c d ∧ IsGeodesicCurveOnFrom I γ (Ioo c d) x v ∧
      ∀ w : TangentSpace I (γ 0), ∃ P : ∀ t, TangentSpace I (γ t), P 0 = w ∧
        ∀ t ∈ Ioo c d,
          DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ P (γ t)) (Ioo c d) t ∧
          alongCurveWithin (leviCivitaConnection I M) γ P (Ioo c d) t = 0 := by
  obtain ⟨a, b, -, ⟨ha, hb⟩, γ, hγ⟩ := exists_geodesicCurveOnFrom_Ioo (I := I) x v
  have hsub : Icc (a / 2) (b / 2) ⊆ interior (Ioo a b) := by
    rw [interior_Ioo]
    exact Icc_subset_Ioo (by linarith) (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (a / 2) (b / 2) := ⟨by linarith, by linarith⟩
  have hIoo : Ioo (a / 2) (b / 2) ⊆ Icc (a / 2) (b / 2) := Ioo_subset_Icc_self
  refine ⟨γ, a / 2, b / 2, ⟨by linarith, by linarith⟩,
    hγ.mono (uniqueDiffOn_Ioo _ _) (hIoo.trans (hsub.trans interior_subset))
      ⟨by linarith, by linarith⟩, fun w ↦ ?_⟩
  obtain ⟨P, hP0, hP⟩ := hγ.isGeodesicCurveOn.exists_parallel hsub h0 w
  refine ⟨P, hP0, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (differentiableAt_sectionCoord γ P ((hP t (hIoo ht)).1.mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))).differentiableWithinAt
  · rw [alongCurveWithin_of_mem_nhds _ _ _ (Ioo_mem_nhds ht.1 ht.2)]
    exact (hP t (hIoo ht)).2

/-- A value `(∇_v R)(u₁, u₂) u₃` of the covariant derivative of the curvature vanishes exactly
when `R(U, V) W` is parallel at `0` along a geodesic leaving the base point with velocity `v`,
where `U`, `V` and `W` are parallel fields extending `u₁`, `u₂` and `u₃` on an open interval
along which every tangent vector at `γ 0` extends to a parallel field. -/
private theorem exists_parallel_derivCurvatureTensor_eq_zero_iff (x : M)
    (v u₁ u₂ u₃ : TangentSpace I x) :
    ∃ (γ : ℝ → M) (c d : ℝ) (U V W : ∀ t, TangentSpace I (γ t)), (0 : ℝ) ∈ Ioo c d ∧
      IsGeodesicCurveOn I γ (Ioo c d) ∧
      (∀ w : TangentSpace I (γ 0), ∃ P : ∀ t, TangentSpace I (γ t), P 0 = w ∧
        ∀ t ∈ Ioo c d,
          DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ P (γ t)) (Ioo c d) t ∧
          alongCurveWithin (leviCivitaConnection I M) γ P (Ioo c d) t = 0) ∧
      (∀ t ∈ Ioo c d,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ U (γ t)) (Ioo c d) t ∧
        alongCurveWithin (leviCivitaConnection I M) γ U (Ioo c d) t = 0) ∧
      (∀ t ∈ Ioo c d,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) (Ioo c d) t ∧
        alongCurveWithin (leviCivitaConnection I M) γ V (Ioo c d) t = 0) ∧
      (∀ t ∈ Ioo c d,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Ioo c d) t ∧
        alongCurveWithin (leviCivitaConnection I M) γ W (Ioo c d) t = 0) ∧
      ((leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x v
          u₁ u₂ u₃ = 0 ↔
        alongCurveWithin (leviCivitaConnection I M) γ
          (fun r ↦ (leviCivitaConnection I M).curvatureTensor (γ r) (U r) (V r) (W r))
            (Ioo c d) 0 = 0) := by
  obtain ⟨γ, c, d, h0, hγ, hpar⟩ := exists_isGeodesicCurveOn_forall_exists_parallel x v
  have hx := hγ.base_eq
  subst hx
  have hv : curveVelocityWithin I γ (Ioo c d) 0 = v := eq_of_heq hγ.velocity_heq
  obtain ⟨U, hU0, hU⟩ := hpar u₁
  obtain ⟨V, hV0, hV⟩ := hpar u₂
  obtain ⟨W, hW0, hW⟩ := hpar u₃
  refine ⟨γ, c, d, U, V, W, h0, hγ.isGeodesicCurveOn, hpar, hU, hV, hW, ?_⟩
  rw [alongCurveWithin_curvatureTensor _ (uniqueDiffOn_Ioo c d 0 h0)
    (hγ.isGeodesicCurveOn.mdifferentiableOn 0 h0) (hU 0 h0).1 (hV 0 h0).1 (hW 0 h0).1,
    (hU 0 h0).2, (hV 0 h0).2, (hW 0 h0).2, hv, hU0, hV0, hW0]
  simp

/-- **Parallel curvature through geodesic transport.** The Levi-Civita curvature is parallel,
`∇R = 0`, exactly when along every geodesic `R(U, V) W` is parallel for all parallel fields
`U`, `V` and `W`. -/
theorem hasParallelCurvature_iff_forall_isGeodesicCurveOn_alongCurveWithin_eq_zero :
    (leviCivitaConnection I M).HasParallelCurvature ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsGeodesicCurveOn I γ s →
        ∀ ⦃U V W : ∀ t, TangentSpace I (γ t)⦄,
          (∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ U (γ t)) s t) →
          (∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t) →
          (∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t) →
          (∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ U s t = 0) →
          (∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ V s t = 0) →
          (∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ W s t = 0) →
          ∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ
            (fun r ↦ (leviCivitaConnection I M).curvatureTensor (γ r) (U r) (V r) (W r))
              s t = 0 := by
  refine ⟨fun h γ s hγ U V W hU hV hW hU₀ hV₀ hW₀ t ht ↦
    h.alongCurveWithin_curvatureTensor_eq_zero _ (hγ.uniqueDiffOn t ht)
      (hγ.mdifferentiableOn t ht) (hU t ht) (hV t ht) (hW t ht) (hU₀ t ht) (hV₀ t ht)
      (hW₀ t ht), fun h ↦ ?_⟩
  rw [hasParallelCurvature_iff]
  intro x
  ext v u₁ u₂ u₃
  obtain ⟨γ, c, d, U, V, W, h0, hγ, -, hU, hV, hW, hiff⟩ :=
    exists_parallel_derivCurvatureTensor_eq_zero_iff x v u₁ u₂ u₃
  simpa using hiff.2 (h hγ (fun t ht ↦ (hU t ht).1) (fun t ht ↦ (hV t ht).1)
    (fun t ht ↦ (hW t ht).1) (fun t ht ↦ (hU t ht).2) (fun t ht ↦ (hV t ht).2)
    (fun t ht ↦ (hW t ht).2) 0 h0)

/-- **Parallel curvature as invariance under geodesic transport.** The Levi-Civita curvature is
parallel, `∇R = 0`, exactly when parallel transport along geodesics preserves it: for every
geodesic on a preconnected parameter set and parallel fields `U`, `V`, `W` and `Z` along it,
the pairing `⟪R(U, V) W, Z⟫` takes the same value at any two parameters. -/
theorem hasParallelCurvature_iff_forall_isGeodesicCurveOn_inner_curvatureTensor_eq :
    (leviCivitaConnection I M).HasParallelCurvature ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsGeodesicCurveOn I γ s → IsPreconnected s →
        ∀ ⦃U V W Z : ∀ t, TangentSpace I (γ t)⦄,
          (∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ U (γ t)) s t) →
          (∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t) →
          (∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t) →
          (∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ Z (γ t)) s t) →
          (∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ U s t = 0) →
          (∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ V s t = 0) →
          (∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ W s t = 0) →
          (∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ Z s t = 0) →
          ∀ a ∈ s, ∀ b ∈ s,
            inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ a) (U a) (V a) (W a)) (Z a) =
              inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ b) (U b) (V b) (W b))
                (Z b) := by
  refine ⟨fun h γ s hγ hs U V W Z hU hV hW hZ hU₀ hV₀ hW₀ hZ₀ a ha b hb ↦
    h.inner_curvatureTensor_eq_of_alongCurveWithin_eq_zero _
      (isMetricCompatible_leviCivitaConnection I) hγ.uniqueDiffOn hs hγ.mdifferentiableOn
      hU hV hW hZ hU₀ hV₀ hW₀ hZ₀ ha hb, fun h ↦ ?_⟩
  rw [hasParallelCurvature_iff]
  intro x
  ext v u₁ u₂ u₃
  obtain ⟨γ, c, d, U, V, W, h0, hγ, hpar, hU, hV, hW, hiff⟩ :=
    exists_parallel_derivCurvatureTensor_eq_zero_iff x v u₁ u₂ u₃
  -- Pair `D(R(U, V) W)` at `0` with a parallel extension `Z` of itself. The pairing of
  -- `R(U, V) W` with `Z` is constant, so by metric compatibility this squared norm vanishes.
  obtain ⟨Z, hZ0, hZ⟩ := hpar (alongCurveWithin (leviCivitaConnection I M) γ
    (fun r ↦ (leviCivitaConnection I M).curvatureTensor (γ r) (U r) (V r) (W r)) (Ioo c d) 0)
  have hconst := h hγ isPreconnected_Ioo (fun t ht ↦ (hU t ht).1)
    (fun t ht ↦ (hV t ht).1) (fun t ht ↦ (hW t ht).1) (fun t ht ↦ (hZ t ht).1)
    (fun t ht ↦ (hU t ht).2) (fun t ht ↦ (hV t ht).2) (fun t ht ↦ (hW t ht).2)
    (fun t ht ↦ (hZ t ht).2) 0 h0
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have hzero :=
    hcov.inner_alongCurveWithin_add_inner_alongCurveWithin_eq_zero_of_eventuallyEq_const
      (hγ.mdifferentiableOn 0 h0)
      ((leviCivitaConnection I M).differentiableWithinAt_sectionCoord_curvatureTensor
        (hγ.mdifferentiableOn 0 h0) (hU 0 h0).1 (hV 0 h0).1 (hW 0 h0).1)
      (hZ 0 h0).1
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hconst t ht).symm)
  rw [(hZ 0 h0).2, hZ0, inner_zero_right, add_zero, inner_self_eq_zero] at hzero
  simpa using hiff.2 hzero

end TauCeti.Manifold

namespace CovariantDerivative

open FiberBundle Filter TauCeti.Manifold
open scoped Topology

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
