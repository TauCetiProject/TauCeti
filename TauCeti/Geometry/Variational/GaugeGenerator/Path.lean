/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Action
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Variational.GaugeGenerator.Interval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Abel

/-!
# Pairing momentum with the velocity of a finite gauge action

Evaluate a connection on the velocity of a spatial path. The spatial derivative of a
parameter is the differential on this same velocity. For a commutator bracket the full
generator pairs the momentum with the infinitesimal motion induced by the gauge group
of the trivial bundle. The path may have distinct endpoints.
-/

public section

noncomputable section

open MeasureTheory unitInterval
open scoped Manifold ContDiff

namespace TauCeti.GaugeGenerator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  (γ : C^1⟮𝓘(ℝ, ℝ), ℝ; J, M⟯)

section Form

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold J 1 M]
  (A : SmoothForm J M F 1)

/-- Spatial component of a one-form on the parameter line. -/
def connectionAlong : C(ℝ, F) :=
  ⟨fun x ↦ A.val (γ x) fun _ ↦ Manifold.curveVelocity J γ x,
    (A.isSmoothForm.of_le (by simp)).continuous_apply_curveVelocity γ.contMDiff⟩

theorem connectionAlong_apply (x : ℝ) :
    connectionAlong γ A x = A.val (γ x) fun _ ↦ Manifold.curveVelocity J γ x :=
  (rfl)

end Form

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [IsManifold J 2 M]
  [ContMDiffRing 𝓘(ℝ, 𝔸) ∞ 𝔸] [CompleteSpace 𝔸]
  (ξ : C^∞⟮J, M; 𝓘(ℝ, 𝔸), 𝔸⟯) (A : SmoothForm J M 𝔸 1)

theorem hasDerivAt_gaugeAlong (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ connectionAlong γ (mgaugeAction (gaugeExp (t • ξ)) A) x)
      (Lie.continuousCommutator ℝ (ξ (γ x)) (connectionAlong γ A x) - deriv (ξ ∘ γ) x) 0 := by
  rw [Manifold.deriv_comp_curve ((ξ.contMDiff (γ x)).mdifferentiableAt (by simp))
    ((γ.contMDiff x).mdifferentiableAt one_ne_zero), Lie.continuousCommutator_apply]
  simp only [connectionAlong_apply]
  apply (hasDerivAt_mgaugeAction_gaugeExp_smul_apply A ξ (γ x)
    (fun _ ↦ Manifold.curveVelocity J γ x)).congr_deriv
  rw [gaugeCovariantDeriv_ofFunction_val]
  abel

/-- The two endpoint terms from the spatial derivative are both retained. -/
theorem bulk_add_surface_eq_integral_gaugeVelocity
    (p dp : C(ℝ, StrongDual ℝ 𝔸)) (hp : ∀ x ∈ I, HasDerivAt p (dp x) x) :
    let α := ξ.toContinuousMap.comp γ.toContinuousMap
    bulk (Lie.continuousCommutator ℝ) α (connectionAlong γ A) p dp +
        surface (α.restrict I) (onInterval (connectionAlong γ A) p) =
      ∫ x in (0 : ℝ)..1, p x (deriv
        (fun t : ℝ ↦ connectionAlong γ (mgaugeAction (gaugeExp (t • ξ)) A) x) 0) := by
  intro α
  have h : ContDiff ℝ 1 (ξ ∘ γ) :=
    contMDiff_iff_contDiff.mp ((ξ.contMDiff.of_le (by simp)).comp γ.contMDiff)
  let dα : C(ℝ, 𝔸) := ⟨deriv (ξ ∘ γ), h.continuous_deriv_one⟩
  have ha (x : ℝ) (_ : x ∈ I) : HasDerivAt α (dα x) x :=
    (h.differentiable one_ne_zero x).hasDerivAt
  rw [bulk_add_surface _ _ _ _ _ _ ha hp, current_onInterval]
  simp_rw [fun x ↦ (hasDerivAt_gaugeAlong γ ξ A x).deriv]
  rfl

end TauCeti.GaugeGenerator
