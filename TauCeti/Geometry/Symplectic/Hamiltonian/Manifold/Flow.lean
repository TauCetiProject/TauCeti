/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Symplectic.Manifold.StronglyNondegenerate

/-!
# Hamiltonian flows on symplectic manifolds

Let `σ` be a smooth two-form on a smooth Hausdorff manifold `M` and `F : M → ℝ` a `C²` function with
Hamiltonian vector field `X_F`. Assume that the flat maps of `σ` are invertible, as they are for a
nondegenerate form on a finite-dimensional manifold. Since `X_{ε F} = ε X_F`, the Hamiltonian flow
of `ε F` is the flow of `X_F` with its time scaled by `ε`. The comparison holds between any two
times and does not need `X_F` to be complete. Both results below are stated in this setting.

## Main results

* `TauCeti.SmoothTwoForm.timeDependentFlowOf_hamiltonianVectorField_smul_of_isInvertible`: if the
  flat maps of `σ` are invertible, the flow of `ε F` from time `s` to time `t` is the
  time-`(t - s) * ε` map of `X_F`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.timeDependentFlowOf_hamiltonianVectorField_smul`: the case
  of a nondegenerate form on a finite-dimensional manifold.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {σ : SmoothTwoForm I M} {F : M → ℝ}

/-- **The flow of `ε F` is a rescaled flow of `X_F`.** On a smooth Hausdorff manifold modelled
on a normed space, if every flat map of `σ` is invertible and `F` is `C²`, then for all `ε s t`,
flowing the autonomous Hamiltonian `ε F` from time `s` to time `t` is the time-`(t - s) * ε` map of
the Hamiltonian vector field of `F`. The field need not be complete. -/
theorem timeDependentFlowOf_hamiltonianVectorField_smul_of_isInvertible
    (hσ : ∀ x, (σ.flat x).IsInvertible) (hF : ContMDiff I 𝓘(ℝ) 2 F) (ε s t : ℝ) :
    timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) s t =
      flowOf (σ.hamiltonianVectorField F) ((t - s) * ε) := by
  have hεF : σ.hamiltonianVectorField (ε • F) = ε • σ.hamiltonianVectorField F :=
    funext fun x ↦ by rw [hamiltonianVectorField_const_smul, Pi.smul_apply]
  rw [hεF]
  funext x
  -- An invertible flat map makes the model space complete.
  have : CompleteSpace E := σ.completeSpace_of_isInvertible_flat (hσ x)
  exact congrFun ((contMDiff_hamiltonianVectorField_of_isInvertible hσ (n := 1) (by simp)
    (hF.of_le (by norm_num))).timeDependentFlowOf_const_smul ε s t) x

/-- **The flow of `ε F` is a rescaled flow of `X_F`.** For a nondegenerate two-form on a smooth
Hausdorff manifold modelled on a finite-dimensional space, a `C²` function `F` and all `ε s t`,
flowing the autonomous Hamiltonian `ε F` from time `s` to time `t` is the time-`(t - s) * ε` map of
the Hamiltonian vector field of `F`. The field need not be complete. -/
theorem IsNondegenerate.timeDependentFlowOf_hamiltonianVectorField_smul [FiniteDimensional ℝ E]
    (h : σ.IsNondegenerate) (hF : ContMDiff I 𝓘(ℝ) 2 F) (ε s t : ℝ) :
    timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) s t =
      flowOf (σ.hamiltonianVectorField F) ((t - s) * ε) :=
  timeDependentFlowOf_hamiltonianVectorField_smul_of_isInvertible h.isInvertible_flat hF ε s t

end TauCeti.SmoothTwoForm
