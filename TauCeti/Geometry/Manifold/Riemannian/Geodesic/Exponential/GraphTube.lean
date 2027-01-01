/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FiberwiseChart
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.FiberwiseDeriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.SmoothApprox.Graph
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.VectorBundle.Riemannian.Pullback

/-!
# The exponential map along a smooth map

Let `u : M → N` be a smooth map into a Riemannian manifold without boundary. Vectors tangent to `N`
at the points of `u`, the elements of the total space of the pullback bundle `u^* TN`, are sent by
the exponential map to points of `M × N` by `(x, v) ↦ (x, exp_{u x} v)`. This file shows that this
map is a diffeomorphism from the tube of radius `r` around the zero section onto an open
neighbourhood of the graph of `u`, if the tangent balls of radius `r` are normal domains at all
points of a neighbourhood of `u(M)`. Its inverse is `(x, y) ↦ (x, log_{u x} y)`, for the Riemannian
logarithm `TauCeti.Manifold.riemannianLog`. When `M` is compact such radii exist, by
`IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball`.

## Main definitions

* `TauCeti.Manifold.riemannianExpGraphTube`: this diffeomorphism.

## Main results

* `TauCeti.Manifold.riemannianExpGraphTube_apply`,
  `TauCeti.Manifold.riemannianExpGraphTube_symm_apply`: its values and those of its inverse.
* `TauCeti.Manifold.mem_riemannianExpGraphTube_source`,
  `TauCeti.Manifold.mem_riemannianExpGraphTube_target`: membership criteria for its source and
  target, with simpler forms `TauCeti.Manifold.mem_riemannianExpGraphTube_source_of_forall_mem` and
  `TauCeti.Manifold.mem_riemannianExpGraphTube_target_of_forall_mem` when `u(M) ⊆ U`.
* `TauCeti.Manifold.prodMk_mem_riemannianExpGraphTube_target`: the graph of `u` lies in its target.
* `TauCeti.Manifold.fiberwiseDeriv_riemannianExpGraphTube_zero`: its derivative along the fibres is
  the identity at the zero section.
* `TauCeti.Manifold.fiberwiseChartVertical_riemannianExpGraphTube_zero`: so is the vertical part of
  the inverse of its differential, for any connection on `u^* TN`.
* `TauCeti.Manifold.contMDiffAt_uncurry_riemannianExp_smul`: for a section `s` of `u^* TN`, the map
  `(t, y) ↦ exp_{u y} (t s y)` is as smooth as `s`.
* `ContinuousMap.exists_contMDiff_homotopic_mem_riemannianExpGraphTube_target`: every continuous
  map from a compact manifold has graph in the target of this diffeomorphism for some smooth map `u`
  homotopic to it.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]

variable {U : Set N} {r : ℝ}

/-- **The exponential map along a smooth map.** Let `u : M → N` be smooth and let the tangent balls
of radius `r` at the points of an open set `U` be normal domains. The map
`(x, v) ↦ (x, exp_{u x} v)` is a diffeomorphism from the set of the `(x, v)` in the total space of
the pullback bundle `u^* TN` with `u x ∈ U` and `‖v‖ < r` onto an open subset of `M × N`. When
`u(M) ⊆ U`, its source is the whole tube of radius `r`
(`mem_riemannianExpGraphTube_source_of_forall_mem`). -/
def riemannianExpGraphTube {u : C(M, N)} (hu : ContMDiff I J ∞ u) (hU : IsOpen U)
    (hr : ∀ q ∈ U, IsNormalDomain J N q (Metric.ball 0 r)) :
    PartialDiffeomorph (I.prod 𝓘(ℝ, E')) (I.prod J)
      (TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))) (M × N) ∞ where
  toFun z := (z.proj, riemannianExp J N (u z.proj) z.snd)
  invFun y := ⟨y.1, riemannianLog J N (u y.1) (Metric.ball 0 r) y.2⟩
  source := {z | u z.proj ∈ U ∧ ‖(z.snd : TangentSpace J (u z.proj))‖ < r}
  target := {y | u y.1 ∈ U ∧ y.2 ∈ riemannianExp J N (u y.1) '' Metric.ball 0 r}
  map_source' z hz := ⟨hz.1, mem_image_of_mem _ (mem_ball_zero_iff.2 hz.2)⟩
  map_target' _ hy := ⟨hy.1, mem_ball_zero_iff.1 (riemannianLog_mem hy.2)⟩
  left_inv' z hz := congrArg (TotalSpace.mk z.proj)
    ((hr _ hz.1).riemannianLog_riemannianExp (mem_ball_zero_iff.2 hz.2))
  right_inv' _ hy := Prod.ext rfl (riemannianExp_riemannianLog hy.2)
  open_source := by
    have : IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace J y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
    exact (hU.preimage u.continuous).norm_lt_bundle
      (E := (u : M → N) *ᵖ (TangentSpace J : N → Type _)) r
  open_target := (isOpen_setOf_mem_riemannianExp_image_ball hU
    (fun q hq ↦ (hr q hq).subset_expDomain) fun q hq ↦ (hr q hq).isLocalDiffeomorphOn).preimage
      ((u.continuous.comp continuous_fst).prodMk continuous_snd)
  contMDiffOn_toFun := by
    have h := contMDiffOn_riemannianExp_tangentBundle.comp
      (Bundle.Pullback.contMDiff_lift u hu).contMDiffOn
      (s := {z | u z.proj ∈ U ∧ ‖(z.snd : TangentSpace J (u z.proj))‖ < r})
      fun z hz ↦ (hr _ hz.1).subset_expDomain (mem_ball_zero_iff.2 hz.2)
    exact (contMDiff_proj _).contMDiffOn.prodMk h
  contMDiffOn_invFun y hy :=
    (Bundle.Pullback.contMDiffWithinAt_iff u hu.contMDiffAt).2
      ⟨contMDiff_fst.contMDiffAt.contMDiffWithinAt,
        (contMDiffOn_totalSpaceMk_riemannianLog hr).comp
          ((hu.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn (fun _ hy ↦ hy) y hy⟩

variable (hr : ∀ q ∈ U, IsNormalDomain J N q (Metric.ball 0 r)) {u : C(M, N)}
  (hu : ContMDiff I J ∞ u) (hU : IsOpen U)

/-- The value of the exponential map along `u` at `(x, v)` is `(x, exp_{u x} v)`. -/
@[simp]
theorem riemannianExpGraphTube_apply
    (z : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))) :
    riemannianExpGraphTube hu hU hr z = (z.proj, riemannianExp J N (u z.proj) z.snd) := (rfl)

/-- The value of the inverse of the exponential map along `u` at `(x, y)` is `(x, log_{u x} y)`, for
the Riemannian logarithm relative to the ball of radius `r`. -/
@[simp]
theorem riemannianExpGraphTube_symm_apply (y : M × N) :
    (riemannianExpGraphTube hu hU hr).toPartialEquiv.symm y =
      ⟨y.1, riemannianLog J N (u y.1) (Metric.ball 0 r) y.2⟩ := (rfl)

/-- The source of the exponential map along `u` consists of the vectors of norm less than `r` at the
points `x` with `u x ∈ U`. -/
@[simp]
theorem mem_riemannianExpGraphTube_source
    {z : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))} :
    z ∈ (riemannianExpGraphTube hu hU hr).source ↔
      u z.proj ∈ U ∧ ‖(z.snd : TangentSpace J (u z.proj))‖ < r :=
  Iff.rfl

/-- If `u(M) ⊆ U`, then the source of the exponential map along `u` is the tube of vectors of norm
less than `r`. -/
theorem mem_riemannianExpGraphTube_source_of_forall_mem (huU : ∀ x, u x ∈ U)
    {z : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))} :
    z ∈ (riemannianExpGraphTube hu hU hr).source ↔ ‖(z.snd : TangentSpace J (u z.proj))‖ < r :=
  (mem_riemannianExpGraphTube_source hr hu hU).trans (and_iff_right (huU _))

/-- The target of the exponential map along `u` consists of the pairs `(x, y)` such that `u x ∈ U`
and `y` lies in the image of the ball of radius `r` under `exp_{u x}`. -/
@[simp]
theorem mem_riemannianExpGraphTube_target {y : M × N} :
    y ∈ (riemannianExpGraphTube hu hU hr).target ↔
      u y.1 ∈ U ∧ y.2 ∈ riemannianExp J N (u y.1) '' Metric.ball 0 r :=
  Iff.rfl

/-- If `u(M) ⊆ U`, then the target of the exponential map along `u` consists of the pairs `(x, y)`
such that `y` lies in the image of the ball of radius `r` under `exp_{u x}`. -/
theorem mem_riemannianExpGraphTube_target_of_forall_mem (huU : ∀ x, u x ∈ U) {y : M × N} :
    y ∈ (riemannianExpGraphTube hu hU hr).target ↔
      y.2 ∈ riemannianExp J N (u y.1) '' Metric.ball 0 r :=
  (mem_riemannianExpGraphTube_target hr hu hU).trans (and_iff_right (huU _))

/-- The target of the exponential map along `u` contains the graph of `u`. -/
theorem prodMk_mem_riemannianExpGraphTube_target (huU : ∀ x, u x ∈ U) (hr₀ : 0 < r) (x : M) :
    (x, u x) ∈ (riemannianExpGraphTube hu hU hr).target :=
  (mem_riemannianExpGraphTube_target_of_forall_mem hr hu hU huU).2
    ⟨0, Metric.mem_ball_self hr₀, riemannianExp_zero _⟩

/-- The derivative of the exponential map along `u` in the fibre direction is the identity at the
zero section. -/
@[simp]
theorem fiberwiseDeriv_riemannianExpGraphTube_zero (hr₀ : 0 < r) {x : M} (hxU : u x ∈ U)
    (b : ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) x) :
    fiberwiseDeriv I J (riemannianExpGraphTube hu hU hr) ⟨x, 0⟩ b = b := by
  have h := mk_fiberwiseDeriv_eq (I := I) (I' := J)
    (Φ := riemannianExpGraphTube hu hU hr) (w := ⟨x, 0⟩)
    ((riemannianExpGraphTube hu hU hr).mdifferentiableAt (by simp)
      ((mem_riemannianExpGraphTube_source hr hu hU).2 ⟨hxU, by simpa using hr₀⟩)) b
  -- The curve in the fibre is the radial curve `t ↦ exp_{u x} (t • b)`.
  have hγ (γ : ℝ → N) (hγ : γ = fun t : ℝ ↦ riemannianExp J N (u x) (t • b)) :
      (mfderiv 𝓘(ℝ) J γ 0 (1 : ℝ) : E') = b := by
    subst hγ
    rw [← curveVelocity_apply]
    exact curveVelocity_riemannianExp_smul_zero (I := J) (u x) b
  exact (eq_of_heq (TotalSpace.mk.inj h).2).trans (hγ _ (funext fun t ↦ by
    rw [riemannianExpGraphTube_apply, zero_add]))

/-- For a section `s` of `u^* TN` the map `(t, y) ↦ exp_{u y} (t s y)` is as smooth as `s` at the
points `(t, x)` for which `t s x` lies in the tube on which the exponential map is a chart. -/
theorem contMDiffAt_uncurry_riemannianExp_smul {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω))
    {s : ∀ x, ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) x} {t : ℝ} {x : M}
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, E')) n (fun y ↦ TotalSpace.mk' E' y (s y)) x)
    (hw : TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace J : N → Type _)) x (t • s x) ∈
      (riemannianExpGraphTube hu hU hr).source) :
    ContMDiffAt (𝓘(ℝ).prod I) J n
      (Function.uncurry fun (t : ℝ) y ↦ riemannianExp J N (u y) (t • s y)) (t, x) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : ContMDiffVectorBundle n E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) I := .of_le hn
  have h₁ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E')) n
      (fun q : ℝ × M ↦ TotalSpace.mk' E' q.2 (q.1 • s q.2)) (t, x) :=
    contMDiffAt_fst.smul_totalSpace (hs.comp (t, x) contMDiffAt_snd)
  have h₂ := (riemannianExpGraphTube hu hU hr).contMDiffOn.contMDiffAt
    ((riemannianExpGraphTube hu hU hr).open_source.mem_nhds hw)
  refine (contMDiffAt_snd.comp (t, x) ((h₂.of_le hn).comp (t, x) h₁)).congr_of_eventuallyEq
    (.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, riemannianExpGraphTube_apply]
  rfl

variable [IsManifold I ∞ M]
  (cov : CovariantDerivative I E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)))

/-- The vertical part `P_w` of the inverse differential of the exponential map along `u` is the
identity at the points `w = (x, 0)` of the zero section, for any connection on `u^* TN`. -/
@[simp]
theorem fiberwiseChartVertical_riemannianExpGraphTube_zero (hr₀ : 0 < r) {x : M} (hxU : u x ∈ U)
    (b : TangentSpace J (u x)) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
      Bundle.Pullback.contMDiffVectorBundle hu
    cov.fiberwiseChartVertical J (riemannianExpGraphTube hu hU hr) ⟨x, 0⟩ b = b := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have h := cov.fiberwiseChartVertical_fiberwiseDeriv (I' := J)
    (Φ := riemannianExpGraphTube hu hU hr) (by simp)
    (fun _ _ ↦ by rw [riemannianExpGraphTube_apply]) (w := ⟨x, 0⟩)
    ((mem_riemannianExpGraphTube_source hr hu hU).2 ⟨hxU, by simpa using hr₀⟩) b
  exact (congrArg (fun c : E' ↦ (cov.fiberwiseChartVertical J
    (riemannianExpGraphTube hu hU hr) ⟨x, 0⟩ c : E'))
    (fiberwiseDeriv_riemannianExpGraphTube_zero hr hu hU hr₀ hxU b).symm).trans h

section Cover

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

variable (I J) in
/-- **The exponential charts cover.** Let `f` be a continuous map from a compact manifold to a
Riemannian manifold without boundary. There are a smooth map `u` homotopic to `f` and a radius `r`
such that the tangent balls of radius `r` at the points of a neighbourhood `U` of `u(M)` are normal
domains, and `f x` lies in the image of the ball of radius `r` under `exp_{u x}` for all `x`. -/
theorem _root_.ContinuousMap.exists_contMDiff_homotopic_mem_riemannianExpGraphTube_target
    (f : C(M, N)) :
    ∃ (u : C(M, N)) (hu : ContMDiff I J ∞ u) (U : Set N) (hU : IsOpen U) (r : ℝ)
      (hr : ∀ q ∈ U, IsNormalDomain J N q (Metric.ball 0 r)),
      f.Homotopic u ∧ (∀ x, u x ∈ U) ∧
        ∀ x, (x, f x) ∈ (riemannianExpGraphTube hu hU hr).target := by
  obtain ⟨r, hr₀, U, hU, hfU, hr⟩ := (isCompact_range
    f.continuous).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := J)
  -- The pairs `(x, y)` with `y ∈ U` and `f x ∈ exp_y (B(0, r))`.
  have hW : IsOpen {p : M × N | p.2 ∈ U ∧ f p.1 ∈ riemannianExp J N p.2 ''
      Metric.ball 0 r} :=
    (isOpen_setOf_mem_riemannianExp_image_ball hU (fun q hq ↦ (hr q hq).subset_expDomain)
      fun q hq ↦ (hr q hq).isLocalDiffeomorphOn).preimage
        (f := fun p : M × N ↦ (p.2, f p.1)) (by fun_prop)
  obtain ⟨u, hu, K, hK⟩ := f.exists_contMDiff_homotopy_forall_prodMk_mem I J ⊤ hW fun x ↦
    ⟨hfU (mem_range_self x), 0, Metric.mem_ball_self hr₀, riemannianExp_zero _⟩
  have huK (x : M) : u x ∈ U ∧ f x ∈ riemannianExp J N (u x) '' Metric.ball 0 r :=
    K.apply_one x ▸ hK 1 x
  exact ⟨u, hu, U, hU, r, hr, ⟨K⟩, fun x ↦ (huK x).1, fun x ↦
    (mem_riemannianExpGraphTube_target hr hu hU).2 (huK x)⟩

end Cover

end TauCeti.Manifold
