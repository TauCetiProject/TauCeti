/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Ramp graphs in a product with a round circle

The angular lift of a loop gives a periodic curve in the product of a round circle
and the target manifold. At points where the spatial loop is differentiable, the
squared speed of the lift is the spatial squared speed plus the square of the
circle radius. The metric is the product of the radius-scaled round metric and the
given metric on the target. These graphs are the ramps in the curve-shortening argument.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 19.17.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle
open scoped ContDiff InnerProductSpace Manifold TauCeti.RoundCircle

namespace TauCeti.Manifold

variable {M : Type*}

/-- The real angular lift of the product graph. -/
def circleRampCurve (γ : Circle → M) (t : ℝ) : Circle × M :=
  Function.prod id γ (Circle.exp t)

/-- The angular lift evaluates the circle exponential and the loop at its image. -/
@[simp]
theorem circleRampCurve_apply (γ : Circle → M) (t : ℝ) :
    circleRampCurve γ t = (Circle.exp t, γ (Circle.exp t)) :=
  (rfl)

/-- The product graph closes after one angular period. -/
theorem periodic_circleRampCurve (γ : Circle → M) :
    Function.Periodic (circleRampCurve γ) (2 * Real.pi) :=
  Function.Periodic.comp Circle.periodic_exp (Function.prod id γ)

variable [TopologicalSpace M]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {n : ℕ∞ω} {γ : Circle → M}

/-- A manifold-differentiable loop gives an angular product curve of the same regularity. -/
theorem contMDiff_circleRampCurve (hγ : ContMDiff (𝓡 1) I n γ) :
    ContMDiff 𝓘(ℝ) ((𝓡 1).prod I) n (circleRampCurve γ) := by
  rw [funext (circleRampCurve_apply γ)]
  exact (contMDiff_circleExp (m := n)).prodMk (hγ.comp (contMDiff_circleExp (m := n)))

/-- A loop has exactly the regularity of its lifted graph, since the circle exponential is a
surjective local diffeomorphism. -/
theorem contMDiff_circleRampCurve_iff :
    ContMDiff 𝓘(ℝ) ((𝓡 1).prod I) n (circleRampCurve γ) ↔ ContMDiff (𝓡 1) I n γ := by
  refine ⟨fun h ↦ ?_, contMDiff_circleRampCurve⟩
  have hexp : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) n Circle.exp := TauCeti.isLocalDiffeomorphAt_circleExp
  apply (hexp.contMDiff_comp_iff Circle.exp_surjective le_rfl).mp
  rw [funext (circleRampCurve_apply γ)] at h
  exact contMDiff_snd.comp h

/-- The product velocity has the unit angular velocity and the spatial loop velocity
as its two components. -/
theorem tangentSpaceProdEquiv_curveVelocity_circleRampCurve
    {t : ℝ} (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp t)) :
    tangentSpaceProdEquiv (circleRampCurve γ t)
      (curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) t) =
      (curveVelocity (𝓡 1) Circle.exp t, curveVelocity I (γ ∘ Circle.exp) t) := by
  have hc := (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero t
  have hγc := hγ.comp t hc
  have hprod : circleRampCurve γ = fun s ↦ (Circle.exp s, (γ ∘ Circle.exp) s) :=
    funext (circleRampCurve_apply γ)
  rw [curveVelocity_apply, tangentSpaceProdEquiv_apply, hprod, curveVelocity_apply,
    curveVelocity_apply]
  exact congrArg (fun L ↦ L (1 : ℝ)) (mfderiv_prodMk hc hγc)

/-- The angular graph is immersed even at a stationary point of the spatial loop. -/
theorem curveVelocity_circleRampCurve_ne_zero {t : ℝ}
    (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp t)) :
    curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) t ≠ 0 := by
  intro h
  have hc := tangentSpaceProdEquiv_curveVelocity_circleRampCurve hγ
  rw [h, map_zero] at hc
  have hv : curveVelocity (𝓡 1) Circle.exp t =
      (0 : TangentSpace (𝓡 1) (Circle.exp t)) := (congrArg Prod.fst hc).symm
  have hn := norm_curveVelocity_circleExp t
  rw [hv, norm_zero] at hn
  exact zero_ne_one hn

variable [IsManifold I 1 M]

/-- The product of the smooth circle metric of radius `r` and a supplied spatial metric.
Its regularity is the minimum of the spatial metric's order and `∞`. -/
def circleRampMetric
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {r : ℝ} (hr : 0 < r) :
    ContMDiffRiemannianMetric ((𝓡 1).prod I) (min n ∞) (EuclideanSpace ℝ (Fin 1) × E)
      (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
  ((sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).ofLE (min_le_right _ _)).prodTangentSpace
    (g.ofLE (min_le_left _ _))

/-- The ramp metric pairs the two tangent components in their respective factor metrics. -/
theorem circleRampMetric_inner
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {r : ℝ} (hr : 0 < r) (x : Circle × M) (v w : TangentSpace ((𝓡 1).prod I) x) :
    (circleRampMetric g hr).inner x v w =
      (sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).inner x.1
        (tangentSpaceProdEquiv x v).1 (tangentSpaceProdEquiv x w).1 +
      g.inner x.2 (tangentSpaceProdEquiv x v).2 (tangentSpaceProdEquiv x w).2 := by
  let gC : ContMDiffRiemannianMetric (𝓡 1) (min n ∞) (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : Circle → Type _) :=
    (sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).ofLE (min_le_right _ _)
  exact (gC.prodTangentSpace_inner (g.ofLE (min_le_left _ _)) x v w).trans (by
    simp only [gC, ContMDiffRiemannianMetric.ofLE_inner]
    -- The circle and unit sphere use the same charts through the scoped instance.
    rfl)

/-- The Riemannian bundle induced by the ramp product metric. -/
abbrev circleRampBundle
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {r : ℝ} (hr : 0 < r) :
    RiemannianBundle (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
  ⟨(circleRampMetric g hr).toRiemannianMetric⟩

/-- The ramp bundle is the product of the scaled round circle and the spatial bundle. -/
theorem circleRampBundle_eq_riemannianBundleProd
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {r : ℝ} (hr : 0 < r) :
    letI : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
      ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    circleRampBundle g hr = instRiemannianBundleProd (I := 𝓡 1) (J := I) := by
  let gCircle := sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr
  let : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) := ⟨gCircle.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hmetric : (circleRampMetric g hr).toRiemannianMetric =
      gCircle.toRiemannianMetric.prodTangentSpace g.toRiemannianMetric :=
    RiemannianMetric.ext fun x v w ↦ (circleRampMetric_inner g hr x v w).trans
      (RiemannianMetric.prodTangentSpace_inner
        gCircle.toRiemannianMetric g.toRiemannianMetric x v w).symm
  exact congrArg RiemannianBundle.mk
    (hmetric.trans (riemannianBundleProd_g (I := 𝓡 1) (J := I) (M := Circle) (N := M)).symm)

/-- Squared speed in the scaled product equals spatial squared speed plus the square of
the circle radius. -/
theorem circleRampMetric_inner_curveVelocity
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {r t : ℝ} (hr : 0 < r) (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp t)) :
    let v := curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) t
    let w := curveVelocity I (γ ∘ Circle.exp) t
    (circleRampMetric g hr).inner (circleRampCurve γ t) v v =
      r ^ 2 + g.inner (γ (Circle.exp t)) w w := by
  dsimp only
  rw [circleRampMetric_inner,
    tangentSpaceProdEquiv_curveVelocity_circleRampCurve hγ]
  -- The product tangent vectors are indexed by the two projections of the graph point.
  -- These base points reduce to the arguments of the factor velocities.
  change (sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).inner (Circle.exp t)
    (curveVelocity (𝓡 1) Circle.exp t) (curveVelocity (𝓡 1) Circle.exp t) +
    g.inner (γ (Circle.exp t)) _ _ = _
  rw [sphereRoundMetricOfRadius_inner_curveVelocity_circleExp]

/-- The speed of a ramp is the Euclidean combination of its angular and spatial speeds. -/
theorem norm_curveVelocity_circleRampCurve
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {r t : ℝ} (hr : 0 < r) (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp t)) :
    (letI := circleRampBundle g hr
     ‖curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) t‖) =
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
     √(r ^ 2 + ‖curveVelocity I (γ ∘ Circle.exp) t‖ ^ 2)) := by
  let _ := circleRampBundle g hr
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let v := curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) t
  let w := curveVelocity I (γ ∘ Circle.exp) t
  -- Read the two norms in the product and spatial metrics installed above.
  change ‖v‖ = √(r ^ 2 + ‖w‖ ^ 2)
  have h := (circleRampMetric g hr).norm_sq (circleRampCurve γ t) v
  rw [circleRampMetric_inner_curveVelocity g hr hγ] at h
  have hw := g.norm_sq (γ (Circle.exp t)) w
  exact (Real.sqrt_sq (norm_nonneg v)).symm.trans (congrArg Real.sqrt (h.trans (by rw [hw])))

end TauCeti.Manifold
