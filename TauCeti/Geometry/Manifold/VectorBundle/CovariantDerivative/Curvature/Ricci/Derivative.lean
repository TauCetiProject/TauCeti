/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# The covariant derivative of Ricci curvature

The derivative of the Ricci tensor is the covariant derivative of its bilinear field.
This file records the direction-last convention, evaluation on differentiable sections,
and the relation to the induced bilinear connection.

## References

* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The covariant derivative of Ricci curvature, with the direction of differentiation last:
`derivRicciTensor x u v w = (∇_w Ric)(u, v)`. -/
def derivRicciTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.derivBilinearTensor (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x

/-- The covariant derivative of Ricci curvature uses the native bilinear-tensor derivative. -/
theorem derivRicciTensor_def (x : M) :
    cov.derivRicciTensor x =
      cov.derivBilinearTensor (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x :=
  (rfl)

/-- The induced bilinear connection agrees with the native derivative of Ricci,
whose differentiation direction is last. -/
@[simp] theorem bilinear_ricciTensor_apply {y : M} (w u v : TangentSpace I y) :
    cov.bilinear (fun z ↦ (cov.ricciTensor z).toContinuousBilinearMap) y w u v =
      cov.derivRicciTensor y u v w := by
  rw [derivRicciTensor_def]
  exact cov.bilinear_apply (cov.contMDiff_ricciTensor.mdifferentiableAt (by simp)) w u v

/-- On vector fields differentiable at `x`, the derivative of Ricci curvature is the
directional derivative of its evaluation minus the two connection corrections. -/
theorem derivRicciTensor_apply {σ τ : Π y : M, TangentSpace I y} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (v : TangentSpace I x) :
    cov.derivRicciTensor x (σ x) (τ x) v =
      mvfderiv I (fun y ↦ cov.ricciTensor y (σ y) (τ y)) x v -
        cov.ricciTensor x (cov σ x v) (τ x) - cov.ricciTensor x (σ x) (cov τ x v) := by
  rw [derivRicciTensor_def]
  exact cov.derivBilinearTensor_apply
    (fun _ _ h₁ h₂ ↦ cov.mdifferentiableAt_ricciTensor_apply h₁ h₂) hσ hτ v

/-- Evaluation of the first Ricci derivative on sections differentiable at `x` is
differentiable at `x`. -/
theorem mdifferentiableAt_derivRicciTensor_apply
    {U V W : ∀ y : M, TangentSpace I y} {x : M}
    (hW : MDiffAt (T% W) x) (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    MDiffAt (fun y ↦ cov.derivRicciTensor y (U y) (V y) (W y)) x := by
  simpa only [bilinear_ricciTensor_apply] using
    cov.mdifferentiableAt_bilinear_apply
      (cov.contMDiff_ricciTensor.contMDiffAt.of_le (by simp)) hW hU hV

end CovariantDerivative
