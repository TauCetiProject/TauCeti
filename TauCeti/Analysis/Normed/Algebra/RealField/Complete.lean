/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.RealField
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Completeness of a normed field over the reals

An embedding into the complex numbers gives finite real dimension. This lets
integral pairings use completeness of their scalar field without a separate
hypothesis or a global instance.
-/

public section

namespace NormedAlgebra.Real

/-- A normed field that is a normed real algebra is complete. -/
theorem completeSpace (F : Type*) [NormedField F] [NormedAlgebra ℝ F] : CompleteSpace F := by
  obtain ⟨ι, -⟩ := exists_algHom_complex_norm_eq F
  have : FiniteDimensional ℝ F := FiniteDimensional.of_injective ι.toLinearMap ι.injective
  exact FiniteDimensional.completeSpace ℝ F

end NormedAlgebra.Real
