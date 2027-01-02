/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.CurvatureVector
public import TauCeti.Geometry.Manifold.Riemannian.Curve.MetricVariation
public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Length.MovingMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Speed and length evolution under curve shortening in Ricci flow

The instantaneous length variation of a regular curve moving by its curvature vector in
a Ricci flow is minus the integral of its squared curvature and unit-tangent Ricci curvature
with respect to arclength.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.2.
* J. Morgan and G. Tian, *Correction to Section 19.2 of Ricci Flow and the Poincare Conjecture*,
  [arXiv:1512.00699](https://arxiv.org/abs/1512.00699).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {c : ℝ → ℝ → M} {t u : ℝ}

omit [T2Space M] in
/-- The curvature vector along a `C²` shortening has differentiable spatial coordinates where
the shortening equation holds locally in the spatial parameter. -/
theorem differentiableAt_sectionCoord_curveCurvatureVector_of_curveShortening
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (Function.uncurry c) (t, u))
    (hshort : ∀ᶠ x in 𝓝 u, curveVelocity I (fun s ↦ c s x) t = curveCurvatureVector I (c t) x) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (c t) (curveCurvatureVector I (c t)) (c t u)) u :=
  (hc.differentiableAt_sectionCoord_curveVelocity_fst
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t u))).congr_of_eventuallyEq
    (hshort.mono fun _ hx ↦ by rw [sectionCoord_apply, sectionCoord_apply, hx])

/-- The relative rate of speed decay is squared curvature plus the Ricci curvature of the unit
tangent, written using the unnormalized velocity and squared speed. -/
noncomputable def curveShorteningSpeedReaction
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (c : ℝ → ℝ → M) (t u : ℝ) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  ‖curveCurvatureVector I (c t) u‖ ^ 2 +
    (leviCivitaConnection I M).ricciTensor (c t u) (curveVelocity I (c t) u)
      (curveVelocity I (c t) u) / (movingCurveSpeed g c t u) ^ 2

/-- The reaction is squared curvature plus the Ricci pairing divided by squared speed. -/
theorem curveShorteningSpeedReaction_def :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    curveShorteningSpeedReaction g c t u = ‖curveCurvatureVector I (c t) u‖ ^ 2 +
      (leviCivitaConnection I M).ricciTensor (c t u) (curveVelocity I (c t) u)
        (curveVelocity I (c t) u) / (movingCurveSpeed g c t u) ^ 2 := (rfl)

/-- Along curve shortening in a Ricci flow, the speed derivative is the negative of the sum of
squared curvature times speed and `Ric(v,v) / ‖v‖` for velocity `v`. The latter is the Ricci
curvature of the unit tangent times speed. The flow equations hold at the indicated time, with
the curve equation holding locally in the curve parameter. -/
theorem hasDerivAt_speed_of_curveShortening
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ c z.1 z.2) (t, u))
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t, c t u))
    (hvel : curveVelocity I (c t) u ≠ 0)
    (hshort : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g t).toRiemannianMetric⟩
      ∀ᶠ x in 𝓝 u, curveVelocity I (fun s ↦ c s x) t = curveCurvatureVector I (c t) x)
    (hflow : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g t).toRiemannianMetric⟩
      HasDerivAt (fun s ↦ (g s).inner (c t u) (curveVelocity I (c t) u) (curveVelocity I (c t) u))
        (-2 * (leviCivitaConnection I M).ricciTensor (c t u)
          (curveVelocity I (c t) u) (curveVelocity I (c t) u)) t) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun s ↦ Real.sqrt ((g s).inner (c s u)
      (curveVelocity I (c s) u) (curveVelocity I (c s) u)))
      (-(‖curveCurvatureVector I (c t) u‖ ^ 2 * ‖curveVelocity I (c t) u‖ +
        (leviCivitaConnection I M).ricciTensor (c t u)
          (curveVelocity I (c t) u) (curveVelocity I (c t) u) / ‖curveVelocity I (c t) u‖)) t := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
  let D := leviCivitaConnection I M
  let v := curveVelocity I (c t) u
  have hslice : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (c t) u :=
    hc.comp u (contDiff_prodMk_right t).contMDiff.contMDiffAt
  have hK := differentiableAt_sectionCoord_curveCurvatureVector_of_curveShortening hc hshort
  have hpair : Inner.inner ℝ
      (alongCurve D (c t) (fun x ↦ curveVelocity I (fun s ↦ c s x) t) u) v =
        -(‖v‖ ^ 2 * ‖curveCurvatureVector I (c t) u‖ ^ 2) := by
    rw [alongCurve_congr D _ _ hshort]
    exact inner_alongCurve_curveCurvatureVector_curveVelocity hslice hvel hK
  have hnorm : Real.sqrt ((g t).inner (c t u) v v) = ‖v‖ := by
    rw [← (g t).norm_sq, Real.sqrt_sq (norm_nonneg v)]
  apply ((hasDerivAt_movingMetric_speed_sq (by simp) hc hg hflow).sqrt
    ((g t).pos _ _ hvel).ne').congr_deriv
  rw [hpair, hnorm]
  have hv : ‖curveVelocity I (c t) u‖ ≠ 0 := norm_ne_zero_iff.2 hvel
  dsimp only [v]
  field_simp [hv]
  ring

/-- The arclength of a regular curve moving by its curvature vector in a Ricci flow
has the integrated squared-curvature and Ricci derivative. -/
theorem hasDerivAt_toReal_pathELength_of_curveShortening {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ x ∈ Icc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ c z.1 z.2) (t, x))
    (hg : ∀ x ∈ Icc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (t, c t x))
    (hvel : ∀ x ∈ Icc a b, curveVelocity I (c t) x ≠ 0)
    (hshort : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g t).toRiemannianMetric⟩
      ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x,
        curveVelocity I (fun s ↦ c s y) t = curveCurvatureVector I (c t) y)
    (hflow : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g t).toRiemannianMetric⟩
      ∀ x ∈ Icc a b,
        HasDerivAt (fun s ↦ (g s).inner (c t x) (curveVelocity I (c t) x) (curveVelocity I (c t) x))
          (-2 * (leviCivitaConnection I M).ricciTensor (c t x)
            (curveVelocity I (c t) x) (curveVelocity I (c t) x)) t) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun s ↦ (Manifold.pathELength I
      (TauCeti.WithMetric.toWithMetric (g s) ∘ c s) a b).toReal)
      (∫ x in a..b, -(‖curveCurvatureVector I (c t) x‖ ^ 2 * ‖curveVelocity I (c t) x‖ +
        (leviCivitaConnection I M).ricciTensor (c t x)
          (curveVelocity I (c t) x) (curveVelocity I (c t) x) / ‖curveVelocity I (c t) x‖)) t :=
  hasDerivAt_toReal_pathELength_movingMetric hab hc hg hvel fun x hx ↦
    hasDerivAt_speed_of_curveShortening (hc x hx) (hg x hx) (hvel x hx) (hshort x hx) (hflow x hx)

end TauCeti.Manifold
