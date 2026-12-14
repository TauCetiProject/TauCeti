/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Rescaling
public import TauCeti.Geometry.RicciFlow.Spacetime.SurvivingPath
import TauCeti.Geometry.Manifold.ContMDiff.AddSmul
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Parabolic rescaling of surviving product paths

Parabolic rescaling transports the time window and the complete parameter interval of a
surviving backward path, including intervals starting at positive backward time.
The spatial endpoints are unchanged and the action is multiplied by the square root
of the scale. Restriction commutes with the transport.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6 and Definition 14.8.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

namespace ProductBackwardPath

variable {J : Set ℝ} {T a b c d t₀ Q : ℝ} (q : ProductBackwardPath g J T a b)

private theorem mapsTo_parabolicRescale_clock (q : ProductBackwardPath g J T a b)
    (t₀ : ℝ) (hQ : 0 < Q) :
    MapsTo (fun s ↦ Q * (T - t₀) - s) (Icc (Q * a) (Q * b))
      ((fun t ↦ Q * (t - t₀)) '' J) := by
  have hwindow : MapsTo (fun s ↦ (T - t₀) - s) (Icc a b) ((fun t ↦ t - t₀) '' J) := by
    refine ((Set.mapsTo_image (fun t ↦ t - t₀) J).comp q.mapsTo_clock).congr ?_
    intro s _
    simp only [Function.comp_apply]
    ring
  have hclock : Function.Semiconj (fun t ↦ Q * t) (fun s ↦ (T - t₀) - s)
      (fun s ↦ Q * (T - t₀) - s) := by
    intro s
    dsimp
    ring
  simpa only [Set.image_mul_left_Icc' hQ, Set.image_image, Function.comp_apply] using
    hclock.mapsTo_image hwindow

/-- Rescale a surviving backward path and carry its time window by the same affine clock. -/
def parabolicRescale (t₀ : ℝ) (hQ : 0 < Q) :
    ProductBackwardPath (TauCeti.Manifold.parabolicRescale g t₀ hQ)
      ((fun t ↦ Q * (t - t₀)) '' J) (Q * (T - t₀)) (Q * a) (Q * b) := by
  have hab : Q * a ≤ Q * b := mul_le_mul_of_nonneg_left q.ordered hQ.le
  have hsmooth : ContMDiffOn 𝓘(ℝ) I 1 (fun s ↦ q.spatialCurve (s / Q))
      (Icc (Q * a) (Q * b)) := by
    have hγ := q.contMDiffOn_spatialCurve
    rw [← uIcc_of_le q.ordered] at hγ
    rw [← uIcc_of_le hab]
    simpa only [div_eq_mul_inv, mul_comm Q⁻¹, inv_mul_cancel_left₀ hQ.ne']
      using (ContMDiffOn.comp_const_mul_uIcc
        (a := Q * a) (b := Q * b) (c := Q⁻¹) (by
          simpa only [inv_mul_cancel_left₀ hQ.ne'] using hγ))
  have hInt := q.intervalIntegrable_backwardReducedActionDensity_spatialCurve
  exact lift (fun s ↦ q.spatialCurve (s / Q)) hab
    (q.mapsTo_parabolicRescale_clock t₀ hQ) hsmooth
    (hInt.backwardReducedActionDensity_parabolicRescale t₀ hQ)

/-- The stored rescaled spatial path evaluates at the inverse-scaled parameter. -/
@[simp]
theorem parabolicRescale_spatial (t₀ : ℝ) (hQ : 0 < Q) (u : Icc (Q * a) (Q * b)) :
    (q.parabolicRescale t₀ hQ).spatial u = q.spatialCurve (u / Q) := by
  unfold parabolicRescale
  exact lift_spatial _ _ _ _ _ u

private theorem parabolicRescale_spatialCurve_eqOn (t₀ : ℝ) (hQ : 0 < Q) :
    EqOn (q.parabolicRescale t₀ hQ).spatialCurve (fun u ↦ q.spatialCurve (u / Q))
      (Icc (Q * a) (Q * b)) := by
  intro u hu
  rw [spatialCurve_apply _ hu]
  exact q.parabolicRescale_spatial t₀ hQ ⟨u, hu⟩

/-- The endpoint-extended spatial curve reparametrizes by division at every real parameter. -/
theorem parabolicRescale_spatialCurve_eq (t₀ : ℝ) (hQ : 0 < Q) :
    (q.parabolicRescale t₀ hQ).spatialCurve = fun u ↦ q.spatialCurve (u / Q) := by
  funext u
  let r := q.parabolicRescale t₀ hQ
  let v := Set.projIcc (Q * a) (Q * b) r.ordered u
  let w := Set.projIcc a b q.ordered (u / Q)
  have hproj : (v : ℝ) / Q = (w : ℝ) := by
    dsimp only [v, w]
    simp only [Set.coe_projIcc, ← max_div_div_right hQ.le, ← min_div_div_right hQ.le,
      mul_div_cancel_left₀ _ hQ.ne']
  calc
    r.spatialCurve u = r.spatialCurve v := (r.spatialCurve_projIcc u).symm
    _ = q.spatialCurve ((v : ℝ) / Q) := q.parabolicRescale_spatialCurve_eqOn t₀ hQ v.property
    _ = q.spatialCurve (u / Q) := by
      rw [hproj]
      exact q.spatialCurve_projIcc (u / Q)

/-- The rescaled spatial curve at a rescaled parameter equals the original spatial curve. -/
theorem parabolicRescale_spatialCurve (t₀ : ℝ) (hQ : 0 < Q) (s : ℝ) :
    (q.parabolicRescale t₀ hQ).spatialCurve (Q * s) = q.spatialCurve s := by
  simp only [q.parabolicRescale_spatialCurve_eq t₀ hQ, mul_div_cancel_left₀ _ hQ.ne']

/-- At each corresponding parameter, the rescaled curve keeps the spatial value and
applies the affine rescaling to its time coordinate. -/
theorem parabolicRescale_curve (t₀ : ℝ) (hQ : 0 < Q) (s : ℝ) :
    (q.parabolicRescale t₀ hQ).curve (Q * s) =
      (Q * ((q.curve s).1 - t₀), (q.curve s).2) := by
  apply Prod.ext
  · simp only [curve_fst]
    ring
  · simpa only [curve_snd] using q.parabolicRescale_spatialCurve t₀ hQ s

/-- At every parameter, the spatial representative of horizontal velocity scales by
the reciprocal of the parabolic scale. -/
theorem productHorizontalEquiv_productHorizontalVelocity_parabolicRescale
    (t₀ : ℝ) (hQ : 0 < Q) (s : ℝ) :
    productHorizontalEquiv I ((q.parabolicRescale t₀ hQ).curve (Q * s))
      (productHorizontalVelocity I (q.parabolicRescale t₀ hQ).curve (Q * s)) =
      Q⁻¹ • productHorizontalEquiv I (q.curve s) (productHorizontalVelocity I q.curve s) := by
  rw [(q.parabolicRescale t₀ hQ).productHorizontalEquiv_productHorizontalVelocity_curve,
    q.productHorizontalEquiv_productHorizontalVelocity_curve]
  -- Both tangent fibres are represented in the spatial model space.
  have hscaled : (curveVelocity I (fun u ↦ q.spatialCurve (u / Q)) (Q * s) : E) =
      Q⁻¹ • curveVelocity I q.spatialCurve s := by
    rw [curveVelocity_comp_div, mul_div_cancel_left₀ _ hQ.ne']
  exact (q.parabolicRescale_spatialCurve_eq t₀ hQ).symm ▸ hscaled

/-- The action on the rescaled surviving path is multiplied by the square root of the scale. -/
@[simp]
theorem productBackwardAction_parabolicRescale_curve (t₀ : ℝ) (hQ : 0 < Q) :
    productBackwardAction (TauCeti.Manifold.parabolicRescale g t₀ hQ)
      (q.parabolicRescale t₀ hQ).curve (Q * a) (Q * b) =
      Real.sqrt Q * productBackwardAction g q.curve a b := by
  rw [q.productBackwardAction_curve]
  unfold parabolicRescale
  rw [productBackwardAction_lift_curve]
  exact backwardReducedAction_parabolicRescale t₀ T hQ q.spatialCurve a b

/-- Rescaling commutes with restriction to a smaller closed interval. -/
@[simp]
theorem parabolicRescale_restrict (t₀ : ℝ) (hQ : 0 < Q) (hcd : c ≤ d)
    (hsub : Icc c d ⊆ Icc a b) :
    (q.restrict hcd hsub).parabolicRescale t₀ hQ =
      (q.parabolicRescale t₀ hQ).restrict (mul_le_mul_of_nonneg_left hcd hQ.le) (by
        simpa only [Set.image_mul_left_Icc' hQ] using
          Set.image_mono (f := fun s : ℝ ↦ Q * s) hsub) := by
  ext s
  have hs : (s : ℝ) / Q ∈ Icc c d := by
    have hmem : (s : ℝ) / Q ∈ (fun u : ℝ ↦ Q * u) ⁻¹' Icc (Q * c) (Q * d) := by
      rw [Set.mem_preimage, mul_div_cancel₀ _ hQ.ne']
      exact s.property
    simpa only [Set.preimage_const_mul_Icc₀ _ _ hQ, mul_div_cancel_left₀ _ hQ.ne'] using hmem
  rw [parabolicRescale_spatial, restrict_spatial, q.parabolicRescale_spatialCurve_eq t₀ hQ]
  exact q.restrict_spatialCurve_eqOn hcd hsub hs

end ProductBackwardPath

end TauCeti.Manifold
