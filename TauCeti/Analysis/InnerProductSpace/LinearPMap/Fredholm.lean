/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green

import TauCeti.Analysis.Fredholm.SemiFredholm

/-!
# Self-adjoint operators that are Fredholm on their graph space

A closed operator `D` on a Hilbert space is a bounded operator `D.graphSnd` on its graph space
(`LinearPMap.graphSnd`). For self-adjoint `D` the cokernel of this bounded operator is the kernel
of `D`, since the range of `D` is the orthogonal complement of `ker D` once it is closed. So
`D.graphSnd` is Fredholm exactly when `D` has closed range and finite-dimensional kernel
(`IsSelfAdjoint.isFredholm_graphSnd_iff`), in particular when `D` has compact resolvent
(`IsSelfAdjoint.isFredholm_graphSnd_of_hasCompactResolvent`), as for a self-adjoint elliptic
operator on a closed manifold.

## Main declarations

* `IsSelfAdjoint.isFredholm_graphSnd_iff`: a self-adjoint operator is Fredholm on its graph space
  exactly when it has closed range and finite-dimensional kernel.
* `IsSelfAdjoint.isFredholm_graphSnd_of_hasCompactResolvent`: a self-adjoint operator with
  compact resolvent is Fredholm on its graph space.
-/

public section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {D : E →ₗ.[𝕜] E}

/-- **A self-adjoint operator is Fredholm on its graph space exactly when it has closed range and
finite-dimensional kernel**, that is, its bounded realization `D.graphSnd` is a Fredholm operator
exactly then. -/
theorem IsSelfAdjoint.isFredholm_graphSnd_iff (hD : IsSelfAdjoint D) :
    D.graphSnd.IsFredholm ↔
      FiniteDimensional 𝕜 D.ker ∧ IsClosed (LinearMap.range D.toFun : Set E) := by
  have : CompleteSpace D.graphSpace := hD.isClosed.completeSpace_graphSpace
  refine ⟨fun hF ↦ ⟨?_, ?_⟩, fun ⟨hker, hR⟩ ↦ ?_⟩
  · have := hF.finite_ker
    exact D.kerGraphSndEquiv.toLinearEquiv.finiteDimensional
  · simpa only [← D.range_graphSnd] using hF.isClosed_range
  · refine ContinuousLinearMap.IsFredholm.of_finite_ker_of_isClosed_range_of_finite_orthogonal _
      D.kerGraphSndEquiv.toLinearEquiv.symm.finiteDimensional ?_ ?_
    · rwa [D.range_graphSnd]
    · rwa [D.range_graphSnd, hD.orthogonal_range_eq_ker]

/-- **A self-adjoint operator with compact resolvent is Fredholm** as a bounded operator on its
graph space. -/
theorem IsSelfAdjoint.isFredholm_graphSnd_of_hasCompactResolvent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) : A.graphSnd.IsFredholm :=
  hA.isFredholm_graphSnd_iff.2 ⟨h.finiteDimensional_ker, hA.isClosed_range h⟩
