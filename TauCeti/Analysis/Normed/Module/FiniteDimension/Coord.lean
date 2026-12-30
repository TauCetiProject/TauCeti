/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.RealField

/-!
# Continuity of the coordinates in a finite basis

Over a normed field which is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`, the coordinate functionals
of a finite basis of a Hausdorff topological vector space are continuous
(`Module.Basis.continuous_coord`). Such a field is complete and nontrivially normed, so no such
assumption is made.
-/

public section

namespace Module.Basis

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {G : Type*} [AddCommGroup G]
  [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G] [T2Space G]
  {ι : Type*}

/-- Each coordinate functional of a finite basis is continuous. -/
theorem continuous_coord [Finite ι] (b : Basis ι 𝕜 G) (l : ι) : Continuous (b.coord l) := by
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  have : CompleteSpace 𝕜 := NormedAlgebra.Real.completeSpace 𝕜
  have : FiniteDimensional 𝕜 G := .of_basis b
  exact (b.coord l).continuous_of_finiteDimensional

end Module.Basis
