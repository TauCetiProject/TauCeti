/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Curve.Shortening
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Signed component evolution for curve shortening

The speed correction in curve shortening gives a reaction term in the evolution
of the unit tangent's component along a fixed parallel field. On a product with
a fixed circle metric this component is the signed ramp slope.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 19.11.
* J. Morgan and G. Tian, *Correction to Section 19.2 of Ricci Flow and the Poincare Conjecture*,
  [arXiv:1512.00699](https://arxiv.org/abs/1512.00699).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions),
  [`Slope/Evolution.lean`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/CurveShortening/Slope/Evolution.lean).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {c : ℝ → ℝ → M} {t x : ℝ}

section Frozen

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {γ : ℝ → M} {B : ∀ p : M, TangentSpace I p}

omit [T2Space M] in
private theorem deriv_unitTangentComponent
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ x) (hv : curveVelocity I γ x ≠ 0)
    (hB : MDifferentiableAt I I.tangent (T% B) (γ x))
    (hpar : ∀ v, leviCivitaConnection I M B (γ x) v = 0) :
    ‖curveVelocity I γ x‖⁻¹ *
      deriv (fun y ↦ inner ℝ (‖curveVelocity I γ y‖⁻¹ • curveVelocity I γ y) (B (γ y))) x =
      inner ℝ (curveCurvatureVector I γ x) (B (γ x)) := by
  have hcoord := hγ.differentiableAt_sectionCoord_curveVelocity
  have hnorm := hγ.differentiableAt_norm_curveVelocity_of_ne_zero hv
  have hunit : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
      (fun y ↦ ‖curveVelocity I γ y‖⁻¹ • curveVelocity I γ y) (γ x)) x := by
    -- `sectionCoord_smul` uses a function scalar multiple in the fixed trivialization.
    change DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
      ((fun y ↦ ‖curveVelocity I γ y‖⁻¹) • curveVelocity I γ) (γ x)) x
    rw [sectionCoord_smul]
    exact (hnorm.inv (norm_ne_zero_iff.mpr hv)).smul hcoord
  rw [((isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_of_parallel
    (hγ.mdifferentiableAt two_ne_zero) hB (hpar _) hunit).deriv,
    curveCurvatureVector_eq_inv_norm_curveVelocity_smul_alongCurve hγ hv, real_inner_smul_left]

end Frozen

omit [T2Space M] in
private theorem inv_speed_mul_deriv_curveTangentComponent
    {B : ∀ p : M, TangentSpace I p}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (c t) x) (hv : curveVelocity I (c t) x ≠ 0)
    (hB : MDifferentiableAt I I.tangent (T% B) (c t x))
    (hpar : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ v, leviCivitaConnection I M B (c t x) v = 0) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    (movingCurveSpeed g c t x)⁻¹ * deriv (curveTangentComponent g B c t) x =
      inner ℝ (curveCurvatureVector I (c t) x) (B (c t x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  have hu : curveTangentComponent g B c t =
      fun z ↦ inner ℝ (‖curveVelocity I (c t) z‖⁻¹ • curveVelocity I (c t) z) (B (c t z)) := by
    funext z
    rw [curveTangentComponent_eq_inner_div, real_inner_smul_left, div_eq_inv_mul]
  rw [hu, movingCurveSpeed_eq_norm]
  exact deriv_unitTangentComponent hc hv hB hpar

omit [T2Space M] in
private theorem eventually_inv_speed_mul_deriv_curveTangentComponent
    {B : ∀ p : M, TangentSpace I p}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (Function.uncurry c) (t, x))
    (hvel : curveVelocity I (c t) x ≠ 0)
    (hB : ∀ᶠ p in 𝓝 (c t x), MDifferentiableAt I I.tangent (T% B) p)
    (hpar : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ᶠ p in 𝓝 (c t x), ∀ v, leviCivitaConnection I M B p v = 0) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    ∀ᶠ y in 𝓝 x, (movingCurveSpeed g c t y)⁻¹ * deriv (curveTangentComponent g B c t) y =
      inner ℝ (curveCurvatureVector I (c t) y) (B (c t y)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (c t) x :=
    hc.comp x (contDiff_prodMk_right t).contMDiff.contMDiffAt
  have hnorm := hγ.differentiableAt_norm_curveVelocity_of_ne_zero hvel
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hγ,
    hnorm.continuousAt.eventually_ne (norm_ne_zero_iff.mpr hvel),
    hγ.continuousAt.eventually hB, hγ.continuousAt.eventually hpar] with y hy hn hBy hpy
  exact inv_speed_mul_deriv_curveTangentComponent hy (norm_ne_zero_iff.mp hn) hBy hpy

omit [T2Space M] in
/-- The reciprocal speed and the spatial derivative of the signed component are spatially
differentiable along a regular curve shortening with a parallel component field. -/
theorem differentiableAt_inv_movingCurveSpeed_and_deriv_curveTangentComponent
    {B : ∀ p : M, TangentSpace I p}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (Function.uncurry c) (t, x))
    (hvel : curveVelocity I (c t) x ≠ 0)
    (hB : ∀ᶠ p in 𝓝 (c t x), MDifferentiableAt I I.tangent (T% B) p)
    (hpar : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ᶠ p in 𝓝 (c t x), ∀ v, leviCivitaConnection I M B p v = 0)
    (hshort : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ᶠ y in 𝓝 x, curveVelocity I (fun s ↦ c s y) t = curveCurvatureVector I (c t) y) :
    DifferentiableAt ℝ (fun y ↦ (movingCurveSpeed g c t y)⁻¹) x ∧
      DifferentiableAt ℝ (deriv (curveTangentComponent g B c t)) x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  let σ := movingCurveSpeed g c t
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (c t) x :=
    hc.comp x (contDiff_prodMk_right t).contMDiff.contMDiffAt
  have hσ (y : ℝ) : σ y = ‖curveVelocity I (c t) y‖ := movingCurveSpeed_eq_norm
  have hn : σ x ≠ 0 := (movingCurveSpeed_pos hvel).ne'
  have hσd : DifferentiableAt ℝ σ x := funext hσ ▸
    hγ.differentiableAt_norm_curveVelocity_of_ne_zero hvel
  refine ⟨hσd.inv hn, ?_⟩
  have hK := differentiableAt_sectionCoord_curveCurvatureVector_of_curveShortening hc hshort
  have hp := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_of_parallel
    (hγ.mdifferentiableAt two_ne_zero) hB.self_of_nhds (hpar.self_of_nhds _) hK
  apply (hσd.mul hp.differentiableAt).congr_of_eventuallyEq
  filter_upwards [eventually_inv_speed_mul_deriv_curveTangentComponent hc hvel hB hpar,
    hσd.continuousAt.eventually_ne hn] with y hy hny
  -- The nonzero speed cancels the reciprocal in the frozen-metric arclength derivative.
  rw [Pi.mul_apply]
  exact (inv_mul_eq_iff_eq_mul₀ hny).mp hy

omit [T2Space M] in
private theorem hasDerivAt_velocity_pairing_of_curveShortening
    {B : ∀ p : M, TangentSpace I p}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (Function.uncurry c) (t, x))
    (hvel : curveVelocity I (c t) x ≠ 0)
    (hB : ∀ᶠ p in 𝓝 (c t x), MDifferentiableAt I I.tangent (T% B) p)
    (hfreeze : ∀ᶠ s in 𝓝 t, ∀ p v, (g s).inner p v (B p) = (g t).inner p v (B p))
    (hpar : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ᶠ p in 𝓝 (c t x), ∀ v, leviCivitaConnection I M B p v = 0)
    (hshort : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ᶠ y in 𝓝 x, curveVelocity I (fun s ↦ c s y) t = curveCurvatureVector I (c t) y) :
    HasDerivAt (fun s ↦ (g s).inner (c s x) (curveVelocity I (c s) x) (B (c s x)))
      (deriv (fun y ↦ (movingCurveSpeed g c t y)⁻¹ * deriv (curveTangentComponent g B c t) y) x)
      t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  let γ := c t
  let δ := fun s ↦ c s x
  let v := fun s y ↦ curveVelocity I (c s) y
  let K := curveCurvatureVector I γ
  let D := leviCivitaConnection I M
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ x :=
    hc.comp x (contDiff_prodMk_right t).contMDiff.contMDiffAt
  have hδ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 δ t :=
    hc.comp t (contDiff_prodMk_left x).contMDiff.contMDiffAt
  have hux := eventually_inv_speed_mul_deriv_curveTangentComponent hc hvel hB hpar
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ x)
  have hV := hc.differentiableAt_sectionCoord_curveVelocity_snd hbase
  have hK := differentiableAt_sectionCoord_curveCurvatureVector_of_curveShortening hc hshort
  have hSpace := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_of_parallel
    (hγ.mdifferentiableAt two_ne_zero) hB.self_of_nhds (hpar.self_of_nhds _) hK
  have hTime := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_of_parallel
    (hδ.mdifferentiableAt two_ne_zero) hB.self_of_nhds (hpar.self_of_nhds _) hV
  -- Torsion freeness interchanges space and time in the velocity derivative.
  have hsmooth : minSmoothness ℝ 2 = 2 := minSmoothness_of_isRCLikeNormedField
  let : IsManifold I (minSmoothness ℝ 2) M := hsmooth.symm ▸ inferInstanceAs (IsManifold I 2 M)
  have hcomm := alongCurve_curveVelocity_comm (f := c) D
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
    (hsmooth.symm ▸ hc)
  have hcov : alongCurve D δ (fun s ↦ v s x) t = alongCurve D γ K x := by
    refine hcomm.symm.trans ?_
    exact alongCurve_congr D γ _ hshort
  -- Unfold the fixed-metric velocity pairing before rewriting its covariant derivative.
  change HasDerivAt (fun s ↦ inner ℝ (v s x) (B (δ s)))
    (inner ℝ (alongCurve D δ (fun s ↦ v s x) t) (B (δ t))) t at hTime
  rw [hcov] at hTime
  rw [(hSpace.congr_of_eventuallyEq hux).deriv]
  exact hTime.congr_of_eventuallyEq (hfreeze.mono fun s hs ↦ hs _ _)

private theorem hasDerivAt_div_of_speed_reaction {α σ : ℝ → ℝ} {A k R : ℝ}
    (hα : HasDerivAt α A t) (hσ : HasDerivAt σ (-(k * σ t + R / σ t)) t) (hn : σ t ≠ 0) :
    HasDerivAt (fun s ↦ α s / σ s)
      ((σ t)⁻¹ * A + (k + R / (σ t) ^ 2) * (α t / σ t)) t := by
  apply (hα.div hσ hn).congr_deriv
  field_simp [hn]
  ring

/-- Along a regular curve shortening whose metric satisfies the Ricci equation on the velocity
pair, the signed unit tangent component evolves by arclength diffusion and the speed reaction.
The pairing with the ambient field is fixed in time and that field is parallel at the time in
question. The reaction is squared curvature plus Ricci curvature of the unit tangent, here
written with the unnormalized curve velocity divided by squared speed. -/
theorem hasDerivAt_curveTangentComponent_of_curveShortening
    {B : ∀ p : M, TangentSpace I p}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (Function.uncurry c) (t, x))
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t, c t x))
    (hvel : curveVelocity I (c t) x ≠ 0)
    (hB : ∀ᶠ p in 𝓝 (c t x), MDifferentiableAt I I.tangent (T% B) p)
    (hfreeze : ∀ᶠ s in 𝓝 t, ∀ p v, (g s).inner p v (B p) = (g t).inner p v (B p))
    (hpar : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ᶠ p in 𝓝 (c t x), ∀ v, leviCivitaConnection I M B p v = 0)
    (hshort : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ∀ᶠ y in 𝓝 x, curveVelocity I (fun s ↦ c s y) t = curveCurvatureVector I (c t) y)
    (hflow : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      HasDerivAt (fun s ↦ (g s).inner (c t x) (curveVelocity I (c t) x) (curveVelocity I (c t) x))
        (-2 * (leviCivitaConnection I M).ricciTensor (c t x)
          (curveVelocity I (c t) x) (curveVelocity I (c t) x)) t) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun s ↦ curveTangentComponent g B c s x)
      ((movingCurveSpeed g c t x)⁻¹ *
        deriv (fun y ↦ (movingCurveSpeed g c t y)⁻¹ * deriv (curveTangentComponent g B c t) y) x +
        curveShorteningSpeedReaction g c t x * curveTangentComponent g B c t x) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  let v := fun s y ↦ curveVelocity I (c s) y
  let K := curveCurvatureVector I (c t)
  let D := leviCivitaConnection I M
  let σ := movingCurveSpeed g c
  have hσn (y : ℝ) : σ t y = ‖v t y‖ := movingCurveSpeed_eq_norm
  have hNum := hasDerivAt_velocity_pairing_of_curveShortening hc hvel hB hfreeze hpar hshort
  have hSpeed := hasDerivAt_speed_of_curveShortening hc hg hvel hshort hflow
  have hn : σ t x ≠ 0 := (movingCurveSpeed_pos hvel).ne'
  let R := D.ricciTensor (c t x) (v t x) (v t x)
  let k := ‖K x‖ ^ 2
  -- Express both scalar derivatives using the same speed before applying the quotient rule.
  have hSpeed' : HasDerivAt (fun s ↦ σ s x) (-(k * ‖v t x‖ + R / ‖v t x‖)) t :=
    hSpeed.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ movingCurveSpeed_def)
  rw [← hσn] at hSpeed'
  have hquot := hasDerivAt_div_of_speed_reaction hNum hSpeed' hn
  rw [curveTangentComponent_def, curveShorteningSpeedReaction_def]
  exact hquot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ curveTangentComponent_def B)

end TauCeti.Manifold
