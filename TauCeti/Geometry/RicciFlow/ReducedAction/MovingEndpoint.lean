/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod

/-!
# First variation with a moving terminal time

When the upper square-time parameter `c` varies, the central momentum pairs with the
actual terminal-point velocity and the derivative of `c` multiplies potential minus
kinetic energy. This formula supplies boundary terms
when differentiating the action along smooth families of reduced-distance minimizers.
Under the contracted forward Ricci equation, vanishing of the reduced Euler covector on the
open segment leaves only these endpoint terms.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : ℝ → ℝ → M} {a b T : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

variable
  (hF : ∀ s ∈ uIcc a b,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s))
  (hg : ∀ s ∈ uIcc a b,
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
  (hR : ∀ s ∈ uIcc a b,
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s))

include hF hg hR in
private theorem hasDerivAt_movingEndpoint_terminalVelocity_aux
    {c : ℝ → ℝ} {c' e : ℝ} (hc : HasDerivAt c c' 0) (hc0 : c 0 = b)
    (hd : HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a b)
      ((g (T - b ^ 2)).inner (F 0 b) (variationField I F b) (curveVelocity I (F 0) b) -
        (g (T - a ^ 2)).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) - e) 0) :
    let t := c 0
    let v := curveVelocity I (F 0) t
    let G := (g (T - t ^ 2)).inner (F 0 t)
    HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a (c u))
      (G (curveVelocity I (fun u ↦ F u (c u)) 0) v -
        (g (T - a ^ 2)).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) +
        c' * (2 * t ^ 2 * (g (T - t ^ 2)).scalarCurvature (F 0 t) - G v v / 2) - e) 0 := by
  have hL (s : ℝ) (hs : s ∈ uIcc a b) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ regularizedReducedActionDensity g T (F p.1) p.2)
        (0, s) :=
    (hF s hs).contDiffAt_regularizedReducedActionDensity (hg s hs) (hR s hs)
  obtain ⟨S, V, hSo, hVo, hzero, hseg, hcont⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp)
      (fun s hs ↦ (hL s hs).contMDiffAt)
  have hi : ∀ᶠ u in 𝓝 (0 : ℝ),
      IntervalIntegrable (regularizedReducedActionDensity g T (F u)) volume a b := by
    filter_upwards [hSo.mem_nhds hzero] with u hu
    exact (hcont.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨hu, hseg hs⟩)).intervalIntegrable
  have hdiff := (hF b right_mem_uIcc).mdifferentiableAt (by norm_num)
  simp only [regularizedReducedAction_eq_movingMetricAction] at hd ⊢
  exact hc.hasDerivAt_movingMetricAction_movingEndpoint_terminalVelocity
      (g := fun s ↦ g (T - s ^ 2))
      (U := fun s x ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x) hc0 hdiff (hSo.prod hVo)
      ⟨hzero, hseg right_mem_uIcc⟩
      (by simpa only [regularizedReducedActionDensity_def] using hcont.continuousOn)
      (by simpa only [regularizedReducedActionDensity_def] using hi) hd

include hF hg hR in
/-- The first variation pairs the central curve's terminal momentum with the actual
terminal-point velocity, and its initial momentum with the initial variation field.
Potential minus kinetic energy multiplies the signed derivative of the terminal square-time
parameter `c`. The interior metric Euler pairing contributes for arbitrary central curves. -/
theorem hasDerivAt_regularizedReducedAction_movingEndpoint
    {c : ℝ → ℝ} {c' : ℝ} (hc : HasDerivAt c c' 0) (hc0 : c 0 = b) :
    let t := c 0
    let v := curveVelocity I (F 0) t
    let G := (g (T - t ^ 2)).inner (F 0 t)
    HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a (c u))
      (G (curveVelocity I (fun u ↦ F u (c u)) 0) v -
        (g (T - a ^ 2)).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) +
        c' * (2 * t ^ 2 * (g (T - t ^ 2)).scalarCurvature (F 0 t) - G v v / 2) -
        ∫ s in a..b, regularizedReducedMetricEulerPairing I g T (F 0) s (variationField I F s))
      0 :=
  hasDerivAt_movingEndpoint_terminalVelocity_aux hF hg hR hc hc0
    (hasDerivAt_regularizedReducedAction_metricPairing hF hg hR)

include hF hg hR in
/-- Under the contracted forward Ricci equation and with the Euler covector vanishing in the
open segment, only the endpoint terms remain. The coefficient of the signed derivative of
the terminal square-time parameter `c` is potential minus kinetic energy. -/
theorem
    hasDerivAt_regularizedReducedAction_movingEndpoint_of_regularizedReducedEulerCovector_eq_zero
    {c : ℝ → ℝ} {c' : ℝ} (hc : HasDerivAt c c' 0) (hc0 : c 0 = b)
    (hflow : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2))
    (hEuler : ∀ s ∈ uIoo a b, regularizedReducedEulerCovector I g T (F 0) s = 0) :
    let t := c 0
    let v := curveVelocity I (F 0) t
    let G := (g (T - t ^ 2)).inner (F 0 t)
    HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a (c u))
      (G (curveVelocity I (fun u ↦ F u (c u)) 0) v -
        (g (T - a ^ 2)).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) +
        c' * (2 * t ^ 2 * (g (T - t ^ 2)).scalarCurvature (F 0 t) - G v v / 2)) 0 := by
  have hd := hasDerivAt_regularizedReducedAction hF hg hR hflow
  have hzero : (∫ s in a..b, regularizedReducedEulerCovector I g T (F 0) s
      (variationField I F s)) = 0 := by
    refine (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [hEuler s hs, LinearMap.zero_apply]
  simpa only [sub_zero] using
    hasDerivAt_movingEndpoint_terminalVelocity_aux hF hg hR (e := 0) hc hc0
      (by simpa only [hzero] using hd)

end TauCeti.Manifold
