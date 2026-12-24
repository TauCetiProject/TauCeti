/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentiability of finite-basis coordinates

A differentiable map into a finite-dimensional normed space remains differentiable after applying
any coordinate functional of a finite basis.
-/

public noncomputable section

open scoped Manifold

namespace Module.Basis

variable {𝕜 ι E H M V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Every coordinate of a differentiable map into a finite-basis normed space is differentiable. -/
theorem mdifferentiable_coord [Finite ι] (b : Basis ι 𝕜 V) {F : M → V}
    (hF : MDifferentiable I 𝓘(𝕜, V) F) (i : ι) :
    MDifferentiable I 𝓘(𝕜, 𝕜) (b.coord i ∘ F) := by
  let := b.finiteDimensional_of_finite
  exact ((b.coord i).toContinuousLinearMap.contMDiff (n := 1)).mdifferentiable
    one_ne_zero |>.comp hF

end Module.Basis
