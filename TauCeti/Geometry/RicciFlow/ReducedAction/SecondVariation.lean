/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.RicciFlow.ReducedAction.IndexTrace

/-!
# Intrinsic terms in the second variation of the regularized reduced action

The slice metric supplies the acceleration pairing at the endpoints and the index density
along the variation surface.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
-/

public noncomputable section

open Bundle CovariantDerivative Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- The boundary pairing for the square-time action pairs the variation acceleration at a time
slice with the velocity of the curve in that slice. -/
def regularizedReducedActionAccelerationPairing (T : ℝ) (F : ℝ → ℝ → M) (r s : ℝ) : ℝ :=
  let m := g (T - s ^ 2)
  m.inner (F r s) (m.toNondegenerateMetric.leviCivitaConnection.acceleration
    (fun a ↦ F a s) r) (curveVelocity I (F r) s)

/-- The endpoint pairing evaluates the acceleration of the variation in the slice metric. -/
theorem regularizedReducedActionAccelerationPairing_apply (T : ℝ) (F : ℝ → ℝ → M) (r s : ℝ) :
    let m := g (T - s ^ 2)
    regularizedReducedActionAccelerationPairing g T F r s =
      m.inner (F r s) (m.toNondegenerateMetric.leviCivitaConnection.acceleration
        (fun a ↦ F a s) r) (curveVelocity I (F r) s) := by
  unfold regularizedReducedActionAccelerationPairing
  rfl

/-- A locally fixed endpoint contributes no acceleration pairing to the second variation. -/
theorem regularizedReducedActionAccelerationPairing_eq_zero_of_eventuallyEq_const
    {T : ℝ} {F : ℝ → ℝ → M} {r s : ℝ} {y : M}
    (h : (fun a ↦ F a s) =ᶠ[𝓝 r] fun _ ↦ y) :
    regularizedReducedActionAccelerationPairing g T F r s = 0 := by
  rw [regularizedReducedActionAccelerationPairing_apply,
    CovariantDerivative.acceleration_eq_zero_of_eventuallyEq_const _ h, map_zero]
  rfl

variable [T2Space M]

/-- The intrinsic second-variation density of the square-time action on a variation surface. -/
def regularizedReducedActionIndexDensity (T : ℝ) (F : ℝ → ℝ → M) (r s : ℝ) : ℝ :=
  let m := g (T - s ^ 2)
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨m.toRiemannianMetric⟩
  let cov := m.toNondegenerateMetric.leviCivitaConnection
  let v := fun t ↦ curveVelocity I (fun a ↦ F a t) r
  cov.reducedActionIndexDensity s (F r s) (curveVelocity I (F r) s) (v s)
    (cov.alongCurve (F r) v s)

/-- Evaluate the index density using the velocity and the covariant rate of the variation. -/
theorem regularizedReducedActionIndexDensity_apply (T : ℝ) (F : ℝ → ℝ → M) (r s : ℝ) :
    let m := g (T - s ^ 2)
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨m.toRiemannianMetric⟩
    let cov := m.toNondegenerateMetric.leviCivitaConnection
    let v := fun t ↦ curveVelocity I (fun a ↦ F a t) r
    regularizedReducedActionIndexDensity g T F r s =
      cov.reducedActionIndexDensity s (F r s) (curveVelocity I (F r) s) (v s)
        (cov.alongCurve (F r) v s) := (rfl)

end TauCeti.Manifold
