/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Polar
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Topology.EMetricSpace.Lipschitz.Compact

/-!
# Parametric area of Riemannian exponential cones over loops

The logarithm sends a loop in a normal neighborhood into a tangent ball. Its radial extension,
followed by the exponential, is a disk with the prescribed boundary values.

The cone area is bounded by `A² B R` times the loop length for differential bounds `A` and
`B` and normal radius `R`. The local estimate supplies uniform filling neighborhoods.
On compact manifolds it gives a uniform short-loop length threshold for attaining any positive
filling-area budget. These bounds supply small-loop width estimates.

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
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Topological

variable [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The map on all of `ℂ` sending `t • z`, for `t ≥ 0` and `z` in the unit circle,
to `exp_p (t • log_U (γ z))`. On `exp_p '' U`, `log_U` is the preimage in `U`
chosen by `Set.invFunOn`. When `U` is a normal domain, this gives a two-sided
inverse between `U` and `exp_p '' U`. -/
def riemannianExpCone (p : M) (U : Set (TangentSpace I p)) (γ : sphere (0 : ℂ) 1 → M) : ℂ → M :=
  riemannianExp I M p ∘ sphereCone (riemannianLog I M p U ∘ γ)

/-- The Riemannian exponential cone composes the exponential with the radial cone of the
logarithm. -/
theorem riemannianExpCone_def (p : M) (U : Set (TangentSpace I p))
    (γ : sphere (0 : ℂ) 1 → M) :
    riemannianExpCone I p U γ = riemannianExp I M p ∘ sphereCone (riemannianLog I M p U ∘ γ) :=
  (rfl)

/-- On the ray through a point of the unit circle, the disk follows the exponential ray. -/
theorem riemannianExpCone_smul_coe (p : M) (U : Set (TangentSpace I p))
    (γ : sphere (0 : ℂ) 1 → M) (z : sphere (0 : ℂ) 1) {t : ℝ} (ht : 0 ≤ t) :
    riemannianExpCone I p U γ (t • (z : ℂ)) =
      riemannianExp I M p (t • riemannianLog I M p U (γ z)) := by
  rw [riemannianExpCone_def, Function.comp_apply, sphereCone_smul_coe ht, Function.comp_apply]

/-- At a point of the unit circle whose image is in the exponential image of `U`, the
cone agrees with the loop. -/
@[simp]
theorem riemannianExpCone_coe {p : M} {U : Set (TangentSpace I p)}
    {γ : sphere (0 : ℂ) 1 → M}
    (z : sphere (0 : ℂ) 1) (hz : γ z ∈ riemannianExp I M p '' U) :
    riemannianExpCone I p U γ z = γ z := by
  rw [riemannianExpCone_def, Function.comp_apply, sphereCone_coe, Function.comp_apply]
  exact riemannianExp_riemannianLog hz

/-- Written in polar coordinates, the cone uses the exponential of the scaled logarithm. -/
private theorem riemannianExpCone_circleMap (p : M) (U : Set (TangentSpace I p))
    (γ : sphere (0 : ℂ) 1 → M) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    riemannianExpCone I p U γ (circleMap 0 r θ) =
      riemannianExp I M p (r • riemannianLog I M p U (γ (Circle.exp θ))) := by
  rw [← riemannianExpCone_smul_coe p U γ (Circle.exp θ) hr]
  congr 1
  simp [circleMap, Circle.coe_exp, real_smul]

end

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] in
/-- The centre of the cone maps to the base point of the exponential. -/
@[simp]
theorem riemannianExpCone_zero (p : M) (U : Set (TangentSpace I p))
    (γ : sphere (0 : ℂ) 1 → M) :
    riemannianExpCone I p U γ 0 = p := by
  rw [riemannianExpCone_def, Function.comp_apply, sphereCone_zero, riemannianExp_zero]

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [I.Boundaryless] [T2Space M]

/-- At positive radius the radial speed is bounded by the exponential distortion times the
norm of the logarithmic boundary value. -/
private theorem norm_curveVelocity_riemannianExpCone_radial_le
    {p : M} {R : ℝ} (hn : IsNormalDomain I M p (ball 0 R))
    {γ : sphere (0 : ℂ) 1 → M} {θ r : ℝ} (hr : 0 < r)
    (hv : r • riemannianLog I M p (ball 0 R) (γ (Circle.exp θ)) ∈ ball 0 R)
    {C : ℝ} (hExp : ∀ v ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ C * ‖w‖) :
    ‖curveVelocity I (fun s ↦ riemannianExpCone I p (ball 0 R) γ (circleMap 0 s θ)) r‖ ≤
      C * ‖riemannianLog I M p (ball 0 R) (γ (Circle.exp θ))‖ := by
  let v := riemannianLog I M p (ball 0 R) (γ (Circle.exp θ))
  have hExpDiff := (contMDiffAt_riemannianExp (hn.subset_expDomain hv)).mdifferentiableAt
    (by simp)
  have hRay := (hasDerivAt_id' r).smul_const v
  have hVel := hExpDiff.curveVelocity_comp_mfderiv (g := fun s ↦ s • v)
    (hRay.congr_deriv (one_smul ℝ v))
  have hEq : (fun s ↦ riemannianExpCone I p (ball 0 R) γ (circleMap 0 s θ))
      =ᶠ[𝓝 r] (riemannianExp I M p ∘ fun s : ℝ ↦ s • v) :=
    (eventually_gt_nhds hr).mono fun _ hs ↦ riemannianExpCone_circleMap _ _ _ hs.le _
  rw [hEq.norm_curveVelocity_eq (I := I), hVel]
  exact hExp _ hv v

/-- The angular speed is at most radius times the boundary speed multiplied by the
distortion bounds of the logarithm and exponential. -/
private theorem norm_curveVelocity_riemannianExpCone_angular_le
    {p : M} {R : ℝ} (hn : IsNormalDomain I M p (ball 0 R))
    {γ : sphere (0 : ℂ) 1 → M} {r θ : ℝ} (hr : 0 ≤ r)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ ∘ Circle.exp) θ)
    (hq : γ (Circle.exp θ) ∈ riemannianExp I M p '' ball 0 R)
    (hv : r • riemannianLog I M p (ball 0 R) (γ (Circle.exp θ)) ∈ ball 0 R)
    {A B : ℝ} (hA : 0 ≤ A)
    (hExp : ∀ v ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ A * ‖w‖)
    (hLog : ∀ w : TangentSpace I (γ (Circle.exp θ)),
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (ball 0 R))
        (γ (Circle.exp θ)) w‖ ≤ B * ‖w‖) :
    ‖curveVelocity I (fun t ↦ riemannianExpCone I p (ball 0 R) γ (circleMap 0 r t)) θ‖ ≤
      A * r * B * ‖curveVelocity I (γ ∘ Circle.exp) θ‖ := by
  let l := riemannianLog I M p (ball 0 R) ∘ γ ∘ Circle.exp
  have hLogDiff := (hn.contMDiffOn_riemannianLog.contMDiffAt
    (hn.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) l θ := hLogDiff.comp θ hγ
  have hld : ‖deriv l θ‖ ≤ B * ‖curveVelocity I (γ ∘ Circle.exp) θ‖ := by
    have he := (curveVelocity_eq_deriv (γ := l) (t := θ)).symm.trans
      (curveVelocity_map hLogDiff hγ)
    exact (congrArg (fun w : TangentSpace I p ↦ ‖w‖) he).le.trans (hLog _)
  have hExpDiff := (contMDiffAt_riemannianExp (hn.subset_expDomain hv)).mdifferentiableAt
    (by simp)
  have hCurve :
      (fun t ↦ riemannianExpCone I p (ball 0 R) γ (circleMap 0 r t)) =
        riemannianExp I M p ∘ fun t ↦ r • l t :=
    funext fun t ↦ riemannianExpCone_circleMap p _ γ hr t
  rw [congrArg (fun f : ℝ → M ↦ ‖curveVelocity I f θ‖) hCurve,
    hExpDiff.curveVelocity_comp_mfderiv (g := fun t ↦ r • l t)
    (hl.differentiableAt.hasDerivAt.const_smul r)]
  calc
    _ ≤ A * ‖r • deriv l θ‖ := hExp _ hv _
    _ = A * r * ‖deriv l θ‖ := by rw [norm_smul, Real.norm_of_nonneg hr, mul_assoc]
    _ ≤ A * r * (B * ‖curveVelocity I (γ ∘ Circle.exp) θ‖) :=
      mul_le_mul_of_nonneg_left hld (mul_nonneg hA hr)
    _ = _ := by ring

attribute [local instance] finrank_real_complex_fact'

/-- A loop in a normal ball of radius `R` has a cone of area at most
`A² B R` times its length when the exponential and logarithm have differential
norm bounds `A` and `B`, respectively. -/
theorem parametricAreaOn_riemannianExpCone_le_mul_pathELength
    {p : M} {R : ℝ} (hR : 0 < R) (hn : IsNormalDomain I M p (ball 0 R))
    {γ : sphere (0 : ℂ) 1 → M} (hγ : ContMDiff (𝓡 1) I 1 γ)
    (hγU : ∀ z, γ z ∈ riemannianExp I M p '' ball 0 R)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hExp : ∀ v ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ A * ‖w‖)
    (hLog : ∀ q ∈ riemannianExp I M p '' ball 0 R, ∀ w : TangentSpace I q,
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (ball 0 R))
        q w‖ ≤ B * ‖w‖) :
    parametricAreaOn I (riemannianExpCone I p (ball 0 R) γ) (closedBall 0 1) ≤
      ENNReal.ofReal (A ^ 2 * B * R) *
        pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π := by
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  have hLoop := hγ.comp (contMDiff_circleExp (m := 1))
  let speed : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
    ‖curveVelocity I (fun θ ↦ γ (Circle.exp θ)) t‖
  have hSpeed : Measurable speed := ENNReal.measurable_ofReal.comp
    (continuous_iff_continuousAt.mpr
      fun t ↦ (hLoop t).continuousAt_norm_curveVelocity).measurable
  have hBound := parametricAreaOn_closedBall_le_polar
    (I := I) (R := 1) (A := fun _ ↦ ENNReal.ofReal (A ^ 2 * B * R))
    (B := speed) (riemannianExpCone I p (ball 0 R) γ) measurable_const hSpeed
  refine (hBound fun r hr θ _ ↦ ?_).trans_eq ?_
  · have hq := hγU (Circle.exp θ)
    let v := riemannianLog I M p (ball 0 R) (γ (Circle.exp θ))
    have hv : ‖v‖ < R := mem_ball_zero_iff.mp (riemannianLog_mem hq)
    have hvr : r • v ∈ ball 0 R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg v) hr.2).trans_lt hv
    have hRad := norm_curveVelocity_riemannianExpCone_radial_le hn hr.1 hvr hExp
    have hAng := norm_curveVelocity_riemannianExpCone_angular_le hn hr.1.le
      ((hLoop θ).mdifferentiableAt one_ne_zero) hq hvr hA hExp (hLog _ hq)
    have hparam : γ ∘ Circle.exp = fun t ↦ γ (Circle.exp t) := (rfl)
    rw [hparam] at hAng
    have hRad' := hRad.trans (mul_le_mul_of_nonneg_left hv.le hA)
    have hAng' := hAng.trans (show A * r * B * _ ≤ A * 1 * B * _ by gcongr; exact hr.2)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (A * R) * (A * 1 * B * ‖curveVelocity I (fun t ↦ γ (Circle.exp t)) θ‖) :=
        mul_le_mul hRad' hAng' (norm_nonneg _) (mul_nonneg hA hR.le)
      _ = _ := by ring
  · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one, speed, ofReal_norm]

end Topological

section Metric

variable [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- When the exponential and the logarithmic boundary values have Lipschitz bounds, their cone
is a Lipschitz map on the closed unit disk. -/
theorem lipschitzOnWith_riemannianExpCone {p : M} {R : ℝ≥0} (hR : 0 < R)
    {γ : sphere (0 : ℂ) 1 → M}
    (hγ : ∀ z, γ z ∈ riemannianExp I M p '' ball 0 R)
    {K L : ℝ≥0} (hExp : LipschitzOnWith K (riemannianExp I M p) (ball 0 R))
    (hLog : LipschitzWith L (riemannianLog I M p (ball 0 R) ∘ γ)) :
    LipschitzOnWith (K * (R + 2 * L)) (riemannianExpCone I p (ball 0 R) γ) (closedBall 0 1) := by
  have hlog z := riemannianLog_mem (hγ z)
  have hbound z : ‖riemannianLog I M p (ball 0 R) (γ z)‖ ≤ R :=
    (mem_ball_zero_iff.mp (hlog z)).le
  rw [riemannianExpCone_def]
  exact hExp.comp (hLog.sphereCone hbound).lipschitzOnWith
    (mapsTo_sphereCone_closedBall (by exact_mod_cast hR) hlog)

end Metric

attribute [local instance] finrank_real_complex_fact'

section Qualitative

variable [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A loop in the image of a normal domain admits its exponential cone as a Lipschitz
filling when its logarithmic boundary map is Lipschitz. -/
theorem isLipschitzFilling_riemannianExpCone_of_lipschitzWith_riemannianLog_comp {p : M}
    {U : Set (TangentSpace I p)} (hn : IsNormalDomain I M p U) {γ : Circle → M}
    {L : ℝ≥0} (hL : LipschitzWith L (riemannianLog I M p U ∘ γ))
    (hγU : ∀ z, γ z ∈ riemannianExp I M p '' U) :
    IsLipschitzFilling γ (riemannianExpCone I p U γ) := by
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (V :=
      fun x : M ↦ TangentSpace I x)
  let logLoop : sphere (0 : ℂ) 1 → TangentSpace I p := riemannianLog I M p U ∘ γ
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuous.continuousOn
  let ρ : ℝ≥0 := ⟨max R 0, le_max_right _ _⟩
  let c := sphereCone logLoop
  have hc : LipschitzWith (ρ + 2 * L) c :=
    hL.sphereCone fun z ↦ (hR z (mem_univ z)).trans (le_max_left _ _)
  have hcball : MapsTo c (closedBall 0 1) U :=
    mapsTo_sphereCone_closedBall_of_starConvex hn.zero_mem hn.starConvex
      fun z ↦ riemannianLog_mem (hγU z)
  have hlocal : LocallyLipschitzOn (c '' closedBall 0 1) (riemannianExp I M p) := by
    rintro v ⟨z, hz, rfl⟩
    have hv := (hn.isLocalDiffeomorphOn ⟨c z, hcball hz⟩).contMDiffAt
    obtain ⟨r, hr, K, hK⟩ :=
      IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt (hv.of_le (by simp))
    exact ⟨K, ball (c z) r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr), hK⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact_isPreconnected
    (isCompact_closedBall _ _ |>.image hc.continuous)
    ((isPreconnected_closedBall (x := (0 : ℂ)) (r := 1)).image c hc.continuous.continuousOn)
  have hcone := hK.comp hc.lipschitzOnWith (mapsTo_image c (closedBall 0 1))
  exact ⟨⟨K * (ρ + 2 * L), hcone⟩, fun z ↦ riemannianExpCone_coe z (hγU z)⟩

/-- A `C¹` loop in the image of a normal domain admits its exponential cone as a Lipschitz
filling. The exponential is Lipschitz on the compact image of the logarithmic cone. -/
theorem isLipschitzFilling_riemannianExpCone {p : M} {U : Set (TangentSpace I p)}
    (hn : IsNormalDomain I M p U) {γ : Circle → M} (hγ : ContMDiff (𝓡 1) I 1 γ)
    (hγU : ∀ z, γ z ∈ riemannianExp I M p '' U) :
    IsLipschitzFilling γ (riemannianExpCone I p U γ) := by
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (V :=
      fun x : M ↦ TangentSpace I x)
  have hl : ContMDiff (𝓡 1) 𝓘(ℝ, TangentSpace I p) 1 (riemannianLog I M p U ∘ γ) := fun z ↦
    ((hn.contMDiffOn_riemannianLog.contMDiffAt (hn.isOpen_image.mem_nhds (hγU z))).of_le
      (by simp)).comp z (hγ z)
  obtain ⟨L, hL⟩ := hl.exists_lipschitzWith_of_sphere
  exact isLipschitzFilling_riemannianExpCone_of_lipschitzWith_riemannianLog_comp hn hL hγU

end Qualitative

variable [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [IsRiemannianManifold I M]

/-- Every point has a neighborhood on which first-order smooth loops admit exact-boundary
Lipschitz disks with area bounded by a common coefficient times loop length. -/
theorem exists_isOpen_isLipschitzFilling_parametricAreaOn_le (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ C : ℝ≥0,
      ∀ γ : sphere (0 : ℂ) 1 → M, ContMDiff (𝓡 1) I 1 γ → (∀ z, γ z ∈ U) →
        ∃ f, IsLipschitzFilling γ f ∧
          parametricAreaOn I f (closedBall 0 1) ≤
            (C : ℝ≥0∞) * pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π := by
  obtain ⟨R, hR, hn, hExp, hLog⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p (c := 2) (by norm_num)
  let ρ : ℝ≥0 := ⟨R, hR.le⟩
  let U := riemannianExp I M p '' ball (0 : TangentSpace I p) R
  have hU : IsOpen U := hn.isOpen_image
  have hp : p ∈ U := ⟨0, mem_ball_self hR, riemannianExp_zero p⟩
  refine ⟨U, hU, hp, 8 * ρ, fun γ hγ hγU ↦ ?_⟩
  refine ⟨riemannianExpCone I p (ball 0 R) γ, isLipschitzFilling_riemannianExpCone hn hγ hγU, ?_⟩
  have h := parametricAreaOn_riemannianExpCone_le_mul_pathELength hR hn hγ hγU
    (A := 2) (B := 2) (by norm_num) (by norm_num)
    (fun v hv w ↦ (hExp v hv w).2) (fun q hq w ↦ (hLog q hq w).2)
  have hC : ((8 * ρ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2 * 2 * R) := by
    calc
      _ = ENNReal.ofReal ((8 * ρ : ℝ≥0) : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ = _ := by
        congr 1
        have hρ : (ρ : ℝ) = R := rfl
        rw [NNReal.coe_mul, hρ]
        norm_num
  rwa [hC]

/-- On a compact Riemannian manifold there is a positive length threshold and a uniform
linear area bound for exact-boundary Lipschitz disks spanning first-order smooth loops. -/
theorem exists_isLipschitzFilling_parametricAreaOn_le_of_short_loop [CompactSpace M] :
    ∃ (δ : ℝ≥0∞) (C : ℝ≥0), 0 < δ ∧
      ∀ γ : sphere (0 : ℂ) 1 → M, ContMDiff (𝓡 1) I 1 γ →
        pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π < δ →
        ∃ f, IsLipschitzFilling γ f ∧
          parametricAreaOn I f (closedBall 0 1) ≤
            (C : ℝ≥0∞) * pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π := by
  classical
  choose U hU hp C hfill using
    fun p : M ↦ exists_isOpen_isLipschitzFilling_parametricAreaOn_le (I := I) p
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun p _ ↦ mem_iUnion.2 ⟨p, hp p⟩)
  have hcover : (univ : Set M) ⊆ ⋃ p : s, U p := fun p h ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs h)
    obtain ⟨his, hip⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, his⟩, hip⟩
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_emetric isCompact_univ
    (fun i : s ↦ hU i) hcover
  refine ⟨δ, ∑ i ∈ s, C i, hδ, fun γ hγ hlen ↦ ?_⟩
  let q := fun t ↦ γ (Circle.exp t)
  have hq : ContMDiff 𝓘(ℝ, ℝ) I 1 q := hγ.comp (contMDiff_circleExp (m := 1))
  obtain ⟨i, hi⟩ := hδU (q (-π)) (mem_univ _)
  have hγU (z : sphere (0 : ℂ) 1) : γ z ∈ U i := by
    let θ := Complex.arg (z : ℂ)
    have hθ₀ : -π ≤ θ := (neg_pi_lt_arg _).le
    have hθ₁ : θ ≤ π := arg_le_pi _
    have hz : Circle.exp θ = z := Circle.exp_arg z
    have hpath : pathELength I q (-π) θ ≤ pathELength I q (-π) π := by
      rw [← pathELength_add hθ₀ hθ₁]
      exact le_self_add
    have hed := (IsRiemannianManifold.edist_le_pathELength hq.contMDiffOn hθ₀).trans hpath
    have heq : q θ = γ z := congrArg γ hz
    have hnear : edist (γ z) (q (-π)) < δ := by
      rw [← heq, edist_comm]
      exact hed.trans_lt (by simpa only [q] using hlen)
    exact hi hnear
  obtain ⟨f, hf, harea⟩ := hfill i γ hγ hγU
  refine ⟨f, hf, harea.trans ?_⟩
  gcongr
  exact Finset.single_le_sum (fun _ _ ↦ zero_le) i.property

/-- Given a positive area budget, every sufficiently short first-order smooth loop in a compact
Riemannian manifold has filling area below that budget. -/
theorem exists_fillingArea_lt_of_short_loop [CompactSpace M]
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ γ : sphere (0 : ℂ) 1 → M, ContMDiff (𝓡 1) I 1 γ →
        pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π < δ → fillingArea I γ < ε := by
  obtain ⟨d, C, hd, hfill⟩ :=
    exists_isLipschitzFilling_parametricAreaOn_le_of_short_loop (I := I) (M := M)
  let k : ℝ≥0∞ := (C : ℝ≥0∞) + 1
  have hk₀ : k ≠ 0 := by positivity
  have hkfin : k ≠ ⊤ := by simp [k]
  have hkC : (C : ℝ≥0∞) ≤ k := le_self_add
  have hdiv : 0 < ε / k := ENNReal.div_pos hε.ne' hkfin
  refine ⟨min d (ε / k), lt_min hd hdiv, fun γ hγ hγlen ↦ ?_⟩
  obtain ⟨f, hf, harea⟩ := hfill γ hγ (hγlen.trans_le (min_le_left _ _))
  refine fillingArea_lt_iff.2 ⟨f, hf, harea.trans_lt ?_⟩
  calc
    _ ≤ k * pathELength I (fun t ↦ γ (Circle.exp t)) (-π) π := by gcongr
    _ < ε := by
      rw [mul_comm]
      exact (ENNReal.lt_div_iff_mul_lt (.inl hk₀) (.inl hkfin)).1
        (hγlen.trans_le (min_le_right _ _))

end TauCeti.Manifold
