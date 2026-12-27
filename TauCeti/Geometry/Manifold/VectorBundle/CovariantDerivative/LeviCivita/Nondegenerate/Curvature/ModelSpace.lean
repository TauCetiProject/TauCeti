/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace

/-!
# Constant nondegenerate metrics have vanishing curvature

On a finite-dimensional vector space `F`, a torsion-free covariant derivative compatible with a
metric that has the same value `B` at every point is the Fréchet derivative, so constant vector
fields are parallel and its curvature tensor vanishes. The form `B` may have any signature.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsLeviCivitaConnection.curvatureTensor_eq_zero_of_forall_apply_eq`: the curvature tensor of a
  constant metric vanishes.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3 (semi-Euclidean spaces are flat).
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) k}
  {cov : CovariantDerivative 𝓘(ℝ, F) F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)}

/-- **Constant metrics have vanishing curvature.** If `g` has the value `B` at every point of the
vector space `F`, the curvature tensor of a smooth Levi-Civita connection of `g` vanishes. -/
theorem IsLeviCivitaConnection.curvatureTensor_eq_zero_of_forall_apply_eq
    [ContMDiffCovariantDerivative cov ∞] (h : g.IsLeviCivitaConnection cov)
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : ∀ (y : F) (v w : TangentSpace 𝓘(ℝ, F) y), g y v w = B v w)
    (x : F) : cov.curvatureTensor x = 0 := by
  refine cov.curvatureTensor_eq_zero_of_forall_exists_parallel fun w ↦ ?_
  -- The constant field with value `w` is parallel.
  let C : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ tangentSpaceCastModel 𝓘(ℝ, F) x w
  refine ⟨C, contMDiff_vectorSpace_iff_contDiff.2 contDiff_const, rfl, .of_forall fun y ↦ ?_⟩
  have hC : fderiv ℝ C y = 0 := fderiv_const_apply _
  ext v
  rw [h.isMetricCompatible.eq_fderiv_of_forall_apply_eq h.isTorsionFree hB (V := C)
    (differentiableAt_const _), hC]
  rfl

end TauCeti.Manifold.ContMDiffNondegenerateMetric
