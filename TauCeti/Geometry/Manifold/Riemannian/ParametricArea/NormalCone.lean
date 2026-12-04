/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Polar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion

/-!
# Parametric area of normal cones over loops

The logarithm sends a loop in a normal neighborhood into a tangent ball. Its radial extension,
followed by the exponential, is a disk with the prescribed boundary values.

The cone area is bounded by `A² B R` times the loop length for differential bounds `A` and
`B` and normal radius `R`. The local estimate supplies uniform filling neighborhoods.
On compact manifolds it gives a uniform short-loop length threshold and an arbitrarily small
area budget for exact-boundary disks. These bounds supply small-loop width estimates.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 18.28.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Bundle Complex Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Real Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [EMetricSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The map on all of `ℂ` sending `t • z`, for `t ≥ 0` and `z` in the unit circle,
to `exp_p (t • log_U (γ z))`. The logarithm is the inverse of `exp_p` on `U`,
defined by `Set.invFunOn`. -/
def riemannianCone (p : M) (U : Set (TangentSpace I p)) (γ : sphere (0 : ℂ) 1 → M) : ℂ → M :=
  riemannianExp I M p ∘ sphereCone (riemannianLog I M p U ∘ γ)

/-- On the ray through a point of the unit circle, the disk follows the exponential ray. -/
theorem riemannianCone_smul_coe (p : M) (U : Set (TangentSpace I p))
    (γ : sphere (0 : ℂ) 1 → M) (z : sphere (0 : ℂ) 1) {t : ℝ} (ht : 0 ≤ t) :
    riemannianCone I p U γ (t • (z : ℂ)) =
      riemannianExp I M p (t • riemannianLog I M p U (γ z)) := by
  rw [riemannianCone, Function.comp_apply, sphereCone_smul_coe ht, Function.comp_apply]

/-- The cone restricts to the loop on the unit circle whenever the loop lies in
`riemannianExp I M p '' U`. -/
theorem riemannianCone_coe {p : M} {U : Set (TangentSpace I p)}
    {γ : sphere (0 : ℂ) 1 → M}
    (hγ : ∀ z, γ z ∈ riemannianExp I M p '' U) (z : sphere (0 : ℂ) 1) :
    riemannianCone I p U γ z = γ z := by
  rw [riemannianCone, Function.comp_apply, sphereCone_coe, Function.comp_apply]
  exact riemannianExp_riemannianLog (hγ z)

/-- When the exponential and the logarithmic boundary values have Lipschitz bounds, their cone
is a Lipschitz map on the closed unit disk. -/
theorem lipschitzOnWith_riemannianCone {p : M} {R : ℝ≥0} (hR : 0 < R)
    {γ : sphere (0 : ℂ) 1 → M}
    (hγ : ∀ z, γ z ∈ riemannianExp I M p '' ball 0 R)
    {K L : ℝ≥0} (hExp : LipschitzOnWith K (riemannianExp I M p) (ball 0 R))
    (hLog : LipschitzWith L (riemannianLog I M p (ball 0 R) ∘ γ)) :
    LipschitzOnWith (K * (R + 2 * L)) (riemannianCone I p (ball 0 R) γ) (closedBall 0 1) := by
  have hlog z := riemannianLog_mem (hγ z)
  have hbound z : ‖riemannianLog I M p (ball 0 R) (γ z)‖ ≤ R :=
    (mem_ball_zero_iff.mp (hlog z)).le
  exact hExp.comp (hLog.sphereCone hbound).lipschitzOnWith
    (mapsTo_sphereCone_closedBall (by exact_mod_cast hR) hlog)

/-- The exponential angular parametrization, with codomain written as the sphere subtype. -/
private def unitCircleParam (θ : ℝ) : sphere (0 : ℂ) 1 :=
  ⟨(Circle.exp θ : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩

/-- The sphere-subtype parametrization has the same complex value as the circle exponential. -/
private theorem unitCircleParam_eq (θ : ℝ) : unitCircleParam θ = Circle.exp θ :=
  Subtype.ext rfl

/-- Written in polar coordinates, the cone uses the exponential of the scaled logarithm. -/
private theorem riemannianCone_circleMap (p : M) (U : Set (TangentSpace I p))
    (γ : sphere (0 : ℂ) 1 → M) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    riemannianCone I p U γ (circleMap 0 r θ) =
      riemannianExp I M p (r • riemannianLog I M p U (γ (unitCircleParam θ))) := by
  rw [← riemannianCone_smul_coe p U γ (unitCircleParam θ) hr]
  congr 1
  simp [circleMap, unitCircleParam, Circle.coe_exp, real_smul]

variable [I.Boundaryless]

/-- At positive radius the radial speed is bounded by the exponential distortion times the
norm of the logarithmic boundary value. -/
private theorem norm_curveVelocity_riemannianCone_radial_le
    {p : M} {R : ℝ} (hn : IsNormalDomain I M p (ball 0 R))
    {γ : sphere (0 : ℂ) 1 → M} {θ r : ℝ} (hr : 0 < r)
    (hv : r • riemannianLog I M p (ball 0 R) (γ (unitCircleParam θ)) ∈ ball 0 R)
    {C : ℝ} (hExp : ∀ v ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ C * ‖w‖) :
    ‖curveVelocity I (fun s ↦ riemannianCone I p (ball 0 R) γ (circleMap 0 s θ)) r‖ ≤
      C * ‖riemannianLog I M p (ball 0 R) (γ (unitCircleParam θ))‖ := by
  let v := riemannianLog I M p (ball 0 R) (γ (unitCircleParam θ))
  have hExpDiff := (contMDiffAt_riemannianExp (hn.subset_expDomain hv)).mdifferentiableAt
    (by simp)
  have hRay := (hasDerivAt_id' r).smul_const v
  have hVel := hExpDiff.curveVelocity_comp_mfderiv (g := fun s ↦ s • v)
    (hRay.congr_deriv (one_smul ℝ v))
  have hEq : (fun s ↦ riemannianCone I p (ball 0 R) γ (circleMap 0 s θ))
      =ᶠ[𝓝 r] (riemannianExp I M p ∘ fun s : ℝ ↦ s • v) :=
    (eventually_gt_nhds hr).mono fun _ hs ↦ riemannianCone_circleMap _ _ _ hs.le _
  have hRayDiff := hExpDiff.comp r hRay.differentiableAt.mdifferentiableAt
  have hDeriv := (hasMFDerivAt_curveVelocity hRayDiff).congr_of_eventuallyEq hEq
  have hcastNorm (x y : M) (hxy : x = y) (w : TangentSpace I x) :
      ‖tangentSpaceCast I x y w‖ = ‖w‖ := by
    subst y
    rw [tangentSpaceCast_self]
  let c := fun s ↦ riemannianCone I p (ball 0 R) γ (circleMap 0 s θ)
  let q := riemannianExp I M p ∘ fun s : ℝ ↦ s • v
  let L : TangentSpace I (q r) →L[ℝ] TangentSpace I (c r) := tangentSpaceCast I (q r) (c r)
  let D : ℝ →L[ℝ] TangentSpace I (c r) := mfderiv 𝓘(ℝ, ℝ) I c r
  have hD : D = L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I q r)) := hDeriv.mfderiv
  have hV : curveVelocity I c r = L (curveVelocity I q r) :=
    (curveVelocity_apply (I := I) (γ := c) (t := r)).trans <|
      (DFunLike.congr_fun hD (1 : ℝ)).trans (congrArg L (one_smul ℝ _))
  calc
    ‖curveVelocity I c r‖ = ‖L (curveVelocity I q r)‖ := congrArg norm hV
    _ = ‖curveVelocity I q r‖ := hcastNorm _ _ hEq.eq_of_nhds.symm _
    _ ≤ C * ‖v‖ := (congrArg norm hVel).le.trans (hExp _ hv v)

/-- The angular speed is at most radius times the boundary speed multiplied by the
distortion bounds of the logarithm and exponential. -/
private theorem norm_curveVelocity_riemannianCone_angular_le
    {p : M} {R : ℝ} (hn : IsNormalDomain I M p (ball 0 R))
    {γ : sphere (0 : ℂ) 1 → M} {r θ : ℝ} (hr : 0 ≤ r)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ ∘ unitCircleParam) θ)
    (hq : γ (unitCircleParam θ) ∈ riemannianExp I M p '' ball 0 R)
    (hv : r • riemannianLog I M p (ball 0 R) (γ (unitCircleParam θ)) ∈ ball 0 R)
    {A B : ℝ} (hA : 0 ≤ A)
    (hExp : ∀ v ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ A * ‖w‖)
    (hLog : ∀ w : TangentSpace I (γ (unitCircleParam θ)),
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (ball 0 R))
        (γ (unitCircleParam θ)) w‖ ≤ B * ‖w‖) :
    ‖curveVelocity I (fun t ↦ riemannianCone I p (ball 0 R) γ (circleMap 0 r t)) θ‖ ≤
      A * r * B * ‖curveVelocity I (γ ∘ unitCircleParam) θ‖ := by
  let l := riemannianLog I M p (ball 0 R) ∘ γ ∘ unitCircleParam
  have hLogDiff := (hn.contMDiffOn_riemannianLog.contMDiffAt
    (hn.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) l θ := hLogDiff.comp θ hγ
  have hld : ‖deriv l θ‖ ≤ B * ‖curveVelocity I (γ ∘ unitCircleParam) θ‖ := by
    have he := (curveVelocity_eq_deriv (γ := l) (t := θ)).symm.trans
      (curveVelocity_map hLogDiff hγ)
    exact (congrArg (fun w : TangentSpace I p ↦ ‖w‖) he).le.trans (hLog _)
  have hExpDiff := (contMDiffAt_riemannianExp (hn.subset_expDomain hv)).mdifferentiableAt
    (by simp)
  have hCurve :
      (fun t ↦ riemannianCone I p (ball 0 R) γ (circleMap 0 r t)) =
        riemannianExp I M p ∘ fun t ↦ r • l t :=
    funext fun t ↦ riemannianCone_circleMap p _ γ hr t
  rw [congrArg (fun f : ℝ → M ↦ ‖curveVelocity I f θ‖) hCurve,
    hExpDiff.curveVelocity_comp_mfderiv (g := fun t ↦ r • l t)
    (hl.differentiableAt.hasDerivAt.const_smul r)]
  calc
    _ ≤ A * ‖r • deriv l θ‖ := hExp _ hv _
    _ = A * r * ‖deriv l θ‖ := by rw [norm_smul, Real.norm_of_nonneg hr, mul_assoc]
    _ ≤ A * r * (B * ‖curveVelocity I (γ ∘ unitCircleParam) θ‖) :=
      mul_le_mul_of_nonneg_left hld (mul_nonneg hA hr)
    _ = _ := by ring

attribute [local instance] finrank_real_complex_fact'

private theorem contMDiff_unitCircleParam : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 unitCircleParam := by
  rw [funext unitCircleParam_eq]
  exact contMDiff_circleExp

/-- A loop in a normal ball of radius `R` has a cone of area at most
`A² B R` times its length when the exponential and logarithm have differential
norm bounds `A` and `B`, respectively. -/
theorem parametricAreaOn_riemannianCone_le_mul_pathELength
    {p : M} {R : ℝ} (hR : 0 < R) (hn : IsNormalDomain I M p (ball 0 R))
    {γ : sphere (0 : ℂ) 1 → M} (hγ : ContMDiff (𝓡 1) I 1 γ)
    (hγU : ∀ z, γ z ∈ riemannianExp I M p '' ball 0 R)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hExp : ∀ v ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ A * ‖w‖)
    (hLog : ∀ q ∈ riemannianExp I M p '' ball 0 R, ∀ w : TangentSpace I q,
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (ball 0 R))
        q w‖ ≤ B * ‖w‖) :
    parametricAreaOn I (riemannianCone I p (ball 0 R) γ) (closedBall 0 1) ≤
      ENNReal.ofReal (A ^ 2 * B * R) *
        pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π := by
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  have hLoop := hγ.comp contMDiff_unitCircleParam
  let speed : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
    ‖curveVelocity I (γ ∘ unitCircleParam) t‖
  have hSpeed : Measurable speed := ENNReal.measurable_ofReal.comp
    (continuous_iff_continuousAt.mpr
      fun t ↦ (hLoop t).continuousAt_norm_curveVelocity).measurable
  have hBound := parametricAreaOn_closedBall_le_polar
    (I := I) (R := 1) (A := fun _ ↦ ENNReal.ofReal (A ^ 2 * B * R))
    (B := speed) (riemannianCone I p (ball 0 R) γ) measurable_const hSpeed
  refine (hBound fun r hr θ _ ↦ ?_).trans_eq ?_
  · have hq := hγU (unitCircleParam θ)
    let v := riemannianLog I M p (ball 0 R) (γ (unitCircleParam θ))
    have hv : ‖v‖ < R := mem_ball_zero_iff.mp (riemannianLog_mem hq)
    have hvr : r • v ∈ ball 0 R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg v) hr.2).trans_lt hv
    have hRad := norm_curveVelocity_riemannianCone_radial_le hn hr.1 hvr hExp
    have hAng := norm_curveVelocity_riemannianCone_angular_le hn hr.1.le
      ((hLoop θ).mdifferentiableAt one_ne_zero) hq hvr hA hExp (hLog _ hq)
    have hRad' := hRad.trans (mul_le_mul_of_nonneg_left hv.le hA)
    have hAng' := hAng.trans (show A * r * B * _ ≤ A * 1 * B * _ by gcongr; exact hr.2)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (A * R) * (A * 1 * B * ‖curveVelocity I (γ ∘ unitCircleParam) θ‖) :=
        mul_le_mul hRad' hAng' (norm_nonneg _) (mul_nonneg hA hR.le)
      _ = _ := by ring
  · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one, speed, ofReal_norm]
    have hAngularLoop : γ ∘ unitCircleParam = fun t ↦ γ (Circle.exp t) :=
      funext fun t ↦ congrArg γ (unitCircleParam_eq t)
    rw [hAngularLoop]

variable [IsRiemannianManifold I M]

/-- Every point has a neighborhood on which first-order smooth loops admit exact-boundary
Lipschitz disks with area bounded by a common coefficient times loop length. -/
theorem exists_isOpen_lipschitzDisk_parametricAreaOn_le (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ C : ℝ≥0,
      ∀ γ : sphere (0 : ℂ) 1 → M, ContMDiff (𝓡 1) I 1 γ → (∀ z, γ z ∈ U) →
        ∃ (f : ℂ → M) (L : ℝ≥0), LipschitzOnWith L f (closedBall 0 1) ∧
          (∀ z : sphere (0 : ℂ) 1, f z = γ z) ∧
          parametricAreaOn I f (closedBall 0 1) ≤
            (C : ℝ≥0∞) * pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π := by
  obtain ⟨R, hR, hn, hExp, hLog⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p (c := 2) (by norm_num)
  let ρ : ℝ≥0 := ⟨R, hR.le⟩
  let U := riemannianExp I M p '' ball (0 : TangentSpace I p) R
  have hU : IsOpen U := hn.isOpen_image
  have hp : p ∈ U := ⟨0, mem_ball_self hR, riemannianExp_zero p⟩
  refine ⟨U, hU, hp, 8 * ρ, fun γ hγ hγU ↦ ?_⟩
  let l := riemannianLog I M p (ball 0 R) ∘ γ
  have hl : ContMDiff (𝓡 1) 𝓘(ℝ, TangentSpace I p) 1 l := fun z ↦
    ((hn.contMDiffOn_riemannianLog.contMDiffAt (hU.mem_nhds (hγU z))).of_le (by simp)).comp z
      (hγ z)
  obtain ⟨L, hL⟩ := hl.exists_lipschitzWith_of_circle
  have hE : LipschitzOnWith 2 (riemannianExp I M p) (ball 0 R) := by
    intro v hv w hw
    have hs := (convex_ball (0 : TangentSpace I p) R).segment_subset hv hw
    have h := IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (I := I) (f := riemannianExp I M p)
      (fun y hy ↦ (contMDiffAt_riemannianExp (hn.subset_expDomain (hs hy))).of_le (by simp))
      (fun y hy ↦ (hExp y (hs hy) (w - v)).2)
    simpa [edist_dist, dist_eq_norm, norm_sub_rev, ENNReal.ofReal_mul] using h
  refine ⟨riemannianCone I p (ball 0 R) γ, 2 * (ρ + 2 * L),
    lipschitzOnWith_riemannianCone (R := ρ) hR hγU hE hL, riemannianCone_coe hγU, ?_⟩
  have h := parametricAreaOn_riemannianCone_le_mul_pathELength hR hn hγ hγU
    (A := 2) (B := 2) (by norm_num) (by norm_num)
    (fun v hv w ↦ (hExp v hv w).2) (fun q hq w ↦ (hLog q hq w).2)
  have hC : ((8 * ρ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2 * 2 * R) := by
    calc
      _ = ENNReal.ofReal ((8 * ρ : ℝ≥0) : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ = _ := by
        congr 1
        have hρ : (ρ : ℝ) = R := Subtype.coe_mk _ _
        rw [NNReal.coe_mul, hρ]
        norm_num
  rwa [hC]

/-- On a compact Riemannian manifold there is a positive length threshold and a uniform
linear area bound for exact-boundary Lipschitz disks spanning first-order smooth loops. -/
theorem exists_lipschitzDisk_parametricAreaOn_le_of_short_loop [CompactSpace M] :
    ∃ (δ : ℝ≥0∞) (C : ℝ≥0), 0 < δ ∧
      ∀ γ : sphere (0 : ℂ) 1 → M, ContMDiff (𝓡 1) I 1 γ →
        pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π < δ →
        ∃ (f : ℂ → M) (L : ℝ≥0), LipschitzOnWith L f (closedBall 0 1) ∧
          (∀ z : sphere (0 : ℂ) 1, f z = γ z) ∧
          parametricAreaOn I f (closedBall 0 1) ≤
            (C : ℝ≥0∞) * pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π := by
  classical
  choose U hU hp C hfill using
    fun p : M ↦ exists_isOpen_lipschitzDisk_parametricAreaOn_le (I := I) p
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun p _ ↦ mem_iUnion.2 ⟨p, hp p⟩)
  have hcover : (univ : Set M) ⊆ ⋃ p : s, U p := fun p h ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs h)
    obtain ⟨his, hip⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, his⟩, hip⟩
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_emetric isCompact_univ
    (fun i : s ↦ hU i) hcover
  refine ⟨δ, ∑ i ∈ s, C i, hδ, fun γ hγ hlen ↦ ?_⟩
  let q := γ ∘ unitCircleParam
  have hq : ContMDiff 𝓘(ℝ, ℝ) I 1 q := hγ.comp contMDiff_unitCircleParam
  obtain ⟨i, hi⟩ := hδU (q (-π)) (mem_univ _)
  have hγU (z : sphere (0 : ℂ) 1) : γ z ∈ U i := by
    let θ := Complex.arg (z : ℂ)
    have hθ₀ : -π ≤ θ := (neg_pi_lt_arg _).le
    have hθ₁ : θ ≤ π := arg_le_pi _
    have hz : unitCircleParam θ = z := by
      rw [unitCircleParam_eq]
      exact Circle.exp_arg (z : Circle)
    have hpath : pathELength I q (-π) θ ≤ pathELength I q (-π) π := by
      rw [← pathELength_add hθ₀ hθ₁]
      exact le_self_add
    have hed := (IsRiemannianManifold.edist_le_pathELength hq.contMDiffOn hθ₀).trans hpath
    have heq : q θ = γ z := congrArg γ hz
    have hnear : edist (γ z) (q (-π)) < δ := by
      rw [← heq, edist_comm]
      exact hed.trans_lt (by simpa only [q, Function.comp_def, unitCircleParam_eq] using hlen)
    exact hi hnear
  obtain ⟨f, L, hf, htrace, harea⟩ := hfill i γ hγ hγU
  refine ⟨f, L, hf, htrace, harea.trans ?_⟩
  gcongr
  exact Finset.single_le_sum (fun _ _ ↦ zero_le) i.property

/-- Given a positive area budget, every sufficiently short first-order smooth loop
in a compact Riemannian manifold has a Lipschitz spanning disk below that budget. -/
theorem exists_lipschitzDisk_parametricAreaOn_lt_of_short_loop [CompactSpace M]
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ γ : sphere (0 : ℂ) 1 → M, ContMDiff (𝓡 1) I 1 γ →
        pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π < δ →
        ∃ (f : ℂ → M) (L : ℝ≥0), LipschitzOnWith L f (closedBall 0 1) ∧
          (∀ z : sphere (0 : ℂ) 1, f z = γ z) ∧
          parametricAreaOn I f (closedBall 0 1) < ε := by
  obtain ⟨d, C, hd, hfill⟩ :=
    exists_lipschitzDisk_parametricAreaOn_le_of_short_loop (I := I) (M := M)
  let k : ℝ≥0∞ := (C : ℝ≥0∞) + 1
  have hk₀ : k ≠ 0 := by positivity
  have hkfin : k ≠ ⊤ := by simp [k]
  have hkC : (C : ℝ≥0∞) ≤ k := le_self_add
  have hdiv : 0 < ε / k := ENNReal.div_pos hε.ne' hkfin
  refine ⟨min d (ε / k), lt_min hd hdiv, fun γ hγ hγlen ↦ ?_⟩
  obtain ⟨f, L, hf, htrace, harea⟩ := hfill γ hγ (hγlen.trans_le (min_le_left _ _))
  refine ⟨f, L, hf, htrace, harea.trans_lt ?_⟩
  calc
    _ ≤ k * pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π := by gcongr
    _ < ε := by
      rw [mul_comm]
      exact (ENNReal.lt_div_iff_mul_lt (.inl hk₀) (.inl hkfin)).1
        (hγlen.trans_le (min_le_right _ _))

end TauCeti.Manifold
