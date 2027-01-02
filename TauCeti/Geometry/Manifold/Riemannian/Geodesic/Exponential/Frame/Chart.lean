/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion.Uniform
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Topology.VectorBundle.Radius

/-!
# Exponential charts along a map

A manifold has no addition, so maps near a given map `u : Z → M` are written with the exponential
map. Let `τ z : F → T_{u z} M` be linear maps, in applications a frame along `u`. The
**exponential chart along `u` in the frame `τ`** is

`Φ z y = exp_{u z} (τ z y)`

(`TauCeti.Manifold.riemannianExpChart`), so that a map `v` near `u` is `v z = Φ z (ξ z)` for a
function `ξ` with values in the fixed vector space `F`. It satisfies `Φ z 0 = u z` and
`∂_y Φ z 0 = τ z`, and it is as smooth as the frame.

For a noncompact `Z`, such as a surface with cylindrical ends, one needs a radius which works for
all `z` at once. It exists when `u` has values in a compact set `K` and the frame is bounded above
and below, `a ‖v‖ ≤ ‖τ z v‖ ≤ b ‖v‖`. The theorem
`IsCompact.exists_pos_forall_injOn_riemannianExp_frame` gives the radius, depending only on `K`, `a`
and `b`, together with bounds on the derivative and a neighbourhood of the diagonal: if `x'` is so
close to `x` that `(x, x')` lies in it, then `x' = exp_x (T y)` for a unique small `y`.

## Main definitions and results

* `TauCeti.Manifold.riemannianExpChart`: the exponential chart along a map in a frame.
* `TauCeti.Manifold.hasMFDerivAt_riemannianExpChart`,
  `TauCeti.Manifold.mfderiv_riemannianExpChart`,
  `TauCeti.Manifold.totalSpaceMk_mfderiv_riemannianExpChart_zero`: its fibre derivative, which at
  `0` is the frame.
* `TauCeti.Manifold.contMDiffAt_riemannianExpChart`,
  `TauCeti.Manifold.contMDiffOn_riemannianExpChart`: joint smoothness.
* `IsCompact.exists_isOpen_forall_exists_mem_ball_riemannianExp_frame`: the values of the charts on
  a small ball include a uniform neighbourhood of the centre.
* `IsCompact.exists_pos_forall_mem_ball_riemannianExp_frame_mem`: the values of the charts on small
  balls are uniformly near the centre.
* `IsCompact.exists_pos_forall_injOn_riemannianExp_frame`: the uniform radius over a compact set of
  centres, for all frames with given bounds.

## References

* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys
  and Monographs 53, American Mathematical Society, 1997, Section 42 (charts on spaces of maps from
  a local addition).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Section 3.1 (the nonlinear operator near `u` in the coordinates `exp_u ξ`).
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : Type*} {u : Z → M} {τ : ∀ z, F →L[ℝ] TangentSpace I (u z)} {z : Z} {y : F}

variable (I u τ) in
/-- The **exponential chart along a map** `u : Z → M` in the frame `τ z : F → T_{u z} M`: the family
of maps `Φ z y = exp_{u z} (τ z y)`. Where `τ z y` is outside the domain of the exponential map it
takes the junk value `u z` of `TauCeti.Manifold.riemannianExp`. -/
def riemannianExpChart (z : Z) (y : F) : M :=
  riemannianExp I M (u z) (τ z y)

/-- The defining formula of the exponential chart along a map. -/
theorem riemannianExpChart_def (z : Z) (y : F) :
    riemannianExpChart I u τ z y = riemannianExp I M (u z) (τ z y) :=
  (rfl)

/-- The exponential chart along `u` is centred at `u`. -/
@[simp]
theorem riemannianExpChart_zero (z : Z) : riemannianExpChart I u τ z 0 = u z := by
  rw [riemannianExpChart_def, map_zero, riemannianExp_zero]

variable [I.Boundaryless] [T2Space M]

/-- Where `τ z y` lies in the domain of the exponential map, the exponential chart along `u` is
differentiable in the fibre variable, with derivative that of the exponential map at `τ z y`,
composed with the frame. -/
theorem hasMFDerivAt_riemannianExpChart (hy : τ z y ∈ expDomain I M (u z)) :
    HasMFDerivAt 𝓘(ℝ, F) I (riemannianExpChart I u τ z) y
      ((mfderiv 𝓘(ℝ, TangentSpace I (u z)) I (riemannianExp I M (u z)) (τ z y)).comp (τ z)) :=
  hasMFDerivAt_riemannianExp_comp_continuousLinearMap (τ z) hy

/-- The fibre derivative of the exponential chart along `u` is the derivative of the exponential map
at `τ z y`, composed with the frame. -/
theorem mfderiv_riemannianExpChart (hy : τ z y ∈ expDomain I M (u z)) :
    mfderiv 𝓘(ℝ, F) I (riemannianExpChart I u τ z) y =
      (mfderiv 𝓘(ℝ, TangentSpace I (u z)) I (riemannianExp I M (u z)) (τ z y)).comp (τ z) :=
  (hasMFDerivAt_riemannianExpChart hy).mfderiv

/-- At `0` the fibre derivative of the exponential chart along `u` is the frame. The equality is in
the tangent bundle, since the derivative takes values in the tangent space at `Φ z 0`, which equals
`u z` only propositionally. -/
theorem totalSpaceMk_mfderiv_riemannianExpChart_zero (z : Z) (v : F) :
    (⟨riemannianExpChart I u τ z 0, mfderiv 𝓘(ℝ, F) I (riemannianExpChart I u τ z) 0 v⟩ :
      TangentBundle I M) = ⟨u z, τ z v⟩ := by
  have h0 : τ z 0 ∈ expDomain I M (u z) := by
    rw [map_zero]
    exact zero_mem_expDomain (u z)
  have h : (mfderiv 𝓘(ℝ, F) I (riemannianExpChart I u τ z) 0 v : E) = τ z v := by
    rw [mfderiv_riemannianExpChart h0, map_zero]
    exact mfderiv_riemannianExp_apply_zero (u z) (τ z v)
  exact congrArg₂ (fun (x : M) (w : E) ↦ (⟨x, w⟩ : TangentBundle I M))
    (riemannianExpChart_zero z) h

section Regularity

variable {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z] {n : ℕ∞}

/-- The exponential chart along `u` is jointly as smooth at `(z, y)` as the frame `(z, y) ↦ τ z y`,
if the vector `τ z y` lies in the domain of the exponential map. -/
theorem contMDiffAt_riemannianExpChart
    (hτ : ContMDiffAt (IZ.prod 𝓘(ℝ, F)) I.tangent n
      (fun p : Z × F ↦ (⟨u p.1, τ p.1 p.2⟩ : TangentBundle I M)) (z, y))
    (hy : τ z y ∈ expDomain I M (u z)) :
    ContMDiffAt (IZ.prod 𝓘(ℝ, F)) I n (uncurry (riemannianExpChart I u τ)) (z, y) :=
  ((contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    (isOpen_setOfPred_mem_expDomain.mem_nhds hy)).of_le (mod_cast le_top)).comp (z, y) hτ

/-- The exponential chart along `u` is jointly as smooth as the frame `(z, y) ↦ τ z y`, where the
vectors `τ z y` lie in the domain of the exponential map. -/
theorem contMDiffOn_riemannianExpChart {s : Set (Z × F)}
    (hτ : ContMDiffOn (IZ.prod 𝓘(ℝ, F)) I.tangent n
      (fun p : Z × F ↦ (⟨u p.1, τ p.1 p.2⟩ : TangentBundle I M)) s)
    (hs : ∀ p ∈ s, τ p.1 p.2 ∈ expDomain I M (u p.1)) :
    ContMDiffOn (IZ.prod 𝓘(ℝ, F)) I n (uncurry (riemannianExpChart I u τ)) s :=
  (contMDiffOn_riemannianExp_tangentBundle.of_le (mod_cast le_top)).comp hτ hs

end Regularity

end TauCeti.Manifold

open TauCeti.Manifold in
/-- **Exponential charts reach a uniform neighbourhood of their centres.** Let `K` be a compact set
in a boundaryless Riemannian manifold and `a > 0`. For every `ε > 0` there is an open set `D` in
`M × M` containing the diagonal of `K` such that, for every `x ∈ K` and every linear isomorphism
`T : F ≃ T_x M` with `a ‖v‖ ≤ ‖T v‖`, the values of `y ↦ exp_x (T y)` on the open ball of radius `ε`
include every `x'` with `(x, x') ∈ D`. -/
theorem IsCompact.exists_isOpen_forall_exists_mem_ball_riemannianExp_frame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set M} (hK : IsCompact K) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ x ∈ K, (x, x) ∈ D) ∧
      ∀ x ∈ K, ∀ T : F ≃L[ℝ] TangentSpace I x, (∀ v, a * ‖v‖ ≤ ‖T v‖) →
        ∀ x', (x, x') ∈ D → ∃ y ∈ Metric.ball 0 ε, riemannianExp I M x (T y) = x' := by
  obtain ⟨r, hr, U, hU, hKU, hnormal⟩ :=
    hK.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I)
  have hδ : 0 < min (a * ε) r := lt_min (mul_pos ha hε) hr
  have hn (q : M) (hq : q ∈ U) : IsNormalDomain I M q (Metric.ball 0 (min (a * ε) r)) :=
    (hnormal q hq).ball (Metric.ball_subset_ball (min_le_right _ _)) hδ
  refine ⟨{x | x.1 ∈ U ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 (min (a * ε) r)},
    isOpen_setOf_mem_riemannianExp_image_ball hU (fun q hq ↦ (hn q hq).subset_expDomain)
      fun q hq ↦ (hn q hq).isLocalDiffeomorphOn,
    fun x hx ↦ ⟨hKU hx, (hn x (hKU hx)).self_mem_image⟩, fun x _ T hT x' ⟨_, w, hw, hwx⟩ ↦ ?_⟩
  refine ⟨T.symm w, mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left ?_ ha.le),
    (congrArg _ (T.apply_symm_apply w)).trans hwx⟩
  calc a * ‖T.symm w‖ ≤ ‖T (T.symm w)‖ := hT _
    _ = ‖w‖ := by rw [T.apply_symm_apply]
    _ < a * ε := (mem_ball_zero_iff.1 hw).trans_le (min_le_left _ _)

open TauCeti.Manifold in
/-- **Exponential charts stay near their centres, uniformly.** Let `K` be a compact set in a
boundaryless Riemannian manifold and `D` an open set in `M × M` containing the diagonal of `K`. For
every `b` there is `ε > 0` such that, for every `x ∈ K` and every linear map `T : F → T_x M` with
`‖T v‖ ≤ b ‖v‖`, the pair `(x, exp_x (T y))` lies in `D` for all `y` in the open ball of radius `ε`.
This is the converse of `IsCompact.exists_isOpen_forall_exists_mem_ball_riemannianExp_frame`. -/
theorem IsCompact.exists_pos_forall_mem_ball_riemannianExp_frame_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set M} (hK : IsCompact K) (b : ℝ) {D : Set (M × M)} (hD : IsOpen D)
    (hKD : ∀ x ∈ K, (x, x) ∈ D) :
    ∃ ε > 0, ∀ x ∈ K, ∀ T : F →L[ℝ] TangentSpace I x, (∀ v, ‖T v‖ ≤ b * ‖v‖) →
      ∀ y ∈ Metric.ball 0 ε, (x, riemannianExp I M x (T y)) ∈ D := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- The vectors `v` at `x` with `(x, exp_x v) ∈ D` form a neighbourhood of the zero section.
  have hcont : ContinuousOn (fun v : TangentBundle I M ↦ (v.proj, riemannianExp I M v.proj v.snd))
      {v | v.snd ∈ expDomain I M v.proj} :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousOn.prodMk
      contMDiffOn_riemannianExp_tangentBundle.continuousOn
  obtain ⟨r, hr, h⟩ := hK.exists_pos_forall_norm_le_subset_bundle
    (hcont.isOpen_inter_preimage isOpen_setOfPred_mem_expDomain hD) fun x hx ↦
      ⟨zero_mem_expDomain x,
        (congrArg (fun y ↦ (x, y) ∈ D) (riemannianExp_zero x)).mpr (hKD x hx)⟩
  have hb : 0 < |b| + 1 := by positivity
  refine ⟨r / (|b| + 1), div_pos hr hb, fun x hx T hT y hy ↦ (h x hx (T y) ?_).2⟩
  calc ‖T y‖ ≤ b * ‖y‖ := hT y
    _ ≤ (|b| + 1) * (r / (|b| + 1)) := by
        gcongr
        · linarith [le_abs_self b]
        · exact (mem_ball_zero_iff.1 hy).le
    _ = r := mul_div_cancel₀ _ hb.ne'

open TauCeti.Manifold in
/-- **A uniform radius for exponential charts in bounded frames.** Let `K` be a compact set in a
boundaryless Riemannian manifold and let `0 < a` and `b` be real numbers. There are a radius `r > 0`
and an open set `D` in `M × M` containing the diagonal of `K` such that, for every `x ∈ K` and every
linear isomorphism `T : F ≃ T_x M` with `a ‖v‖ ≤ ‖T v‖ ≤ b ‖v‖`, the map `y ↦ exp_x (T y)` has the
following properties:

* it is injective on the open ball of radius `r`;
* on the closed ball of radius `r`, the vectors `T y` lie in the domain of the exponential map, and
  the derivative of the map is invertible and bounded by `a / 2` from below and by `2 b` from above;
* its values on the open ball of radius `r` include every `x'` with `(x, x') ∈ D`. -/
theorem IsCompact.exists_pos_forall_injOn_riemannianExp_frame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set M} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ r > 0, ∃ D : Set (M × M), IsOpen D ∧ (∀ x ∈ K, (x, x) ∈ D) ∧
      ∀ x ∈ K, ∀ T : F ≃L[ℝ] TangentSpace I x, (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) →
        InjOn (fun y ↦ riemannianExp I M x (T y)) (Metric.ball 0 r) ∧
        (∀ y ∈ Metric.closedBall 0 r, T y ∈ expDomain I M x ∧
          (mfderiv 𝓘(ℝ, F) I (fun y ↦ riemannianExp I M x (T y)) y).IsInvertible ∧
          ∀ v : F, a / 2 * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, F) I (fun y ↦ riemannianExp I M x (T y)) y v‖ ∧
            ‖mfderiv 𝓘(ℝ, F) I (fun y ↦ riemannianExp I M x (T y)) y v‖ ≤ 2 * b * ‖v‖) ∧
        ∀ x', (x, x') ∈ D → ∃ y ∈ Metric.ball 0 r, riemannianExp I M x (T y) = x' := by
  obtain ⟨r₁, hr₁, U, -, hKU, hnormal⟩ :=
    hK.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I)
  obtain ⟨r₂, hr₂, hbound⟩ :=
    hK.exists_pos_forall_norm_mfderiv_riemannianExp_bounds (I := I) one_lt_two
  have hρ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hb : 0 < |b| + 1 := by positivity
  set r := min r₁ r₂ / 2 / (|b| + 1)
  have hr0 : 0 < r := div_pos (half_pos hρ) hb
  obtain ⟨D, hD, hKD, hDr⟩ :=
    hK.exists_isOpen_forall_exists_mem_ball_riemannianExp_frame (I := I) F ha hr0
  refine ⟨r, hr0, D, hD, hKD, fun x hx T hT ↦ ?_⟩
  -- The isomorphism `T` maps the closed ball of radius `r` into the open one of radius `min r₁ r₂`.
  have hTr (y : F) (hy : y ∈ Metric.closedBall 0 r) : ‖T y‖ < min r₁ r₂ :=
    calc ‖T y‖ ≤ b * ‖y‖ := (hT y).2
      _ ≤ (|b| + 1) * ‖y‖ := by gcongr; linarith [le_abs_self b]
      _ ≤ (|b| + 1) * r := by gcongr; exact mem_closedBall_zero_iff.1 hy
      _ = min r₁ r₂ / 2 := mul_div_cancel₀ _ hb.ne'
      _ < min r₁ r₂ := half_lt_self hρ
  have hT₁ (y : F) (hy : y ∈ Metric.closedBall 0 r) : T y ∈ Metric.ball 0 r₁ :=
    mem_ball_zero_iff.2 ((hTr y hy).trans_le (min_le_left _ _))
  refine ⟨fun y hy y' hy' h ↦ T.injective ((hnormal x (hKU hx)).injOn
      (hT₁ y (Metric.ball_subset_closedBall hy)) (hT₁ y' (Metric.ball_subset_closedBall hy')) h),
    fun y hy ↦ ?_, hDr x hx T fun v ↦ (hT v).1⟩
  obtain ⟨hdom, hexp⟩ := hbound x hx (T y) ((hTr y hy).trans_le (min_le_right _ _))
  have hd := (hasMFDerivAt_riemannianExp_comp_continuousLinearMap
    (T : F →L[ℝ] TangentSpace I x) hdom).mfderiv
  simp only [ContinuousLinearEquiv.coe_coe] at hd
  rw [hd]
  refine ⟨hdom, (((hnormal x (hKU hx)).isLocalDiffeomorphOn
    ⟨T y, hT₁ y hy⟩).isInvertible_mfderiv (by simp)).comp
      ContinuousLinearMap.isInvertible_equiv, fun v ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hexp (T v)
  obtain ⟨h3, h4⟩ := hT v
  exact ⟨le_trans (by linarith) h1, h2.trans (by linarith)⟩
