/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Algebra.RealField
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Completeness of normed fields with a real normed-space structure

The real scalar action commutes with field multiplication. It therefore supplies the normed
algebra structure needed to apply the real Gelfand–Mazur completeness theorem.
-/

public section

namespace NormedAlgebra.Real

/-- A normed field equipped with a real normed-space structure is complete. -/
theorem completeSpace_of_normedSpace (F : Type*) [NormedField F] [NormedSpace ℝ F] :
    CompleteSpace F := by
  have := NonUnitalNonAssocRing.isScalarTower_real F
  have := NonUnitalNonAssocRing.smulCommClass_real F
  let : NormedAlgebra ℝ F :=
    { Algebra.ofModule smul_mul_assoc mul_smul_comm with
      norm_smul_le := _root_.norm_smul_le }
  exact completeSpace F

end NormedAlgebra.Real
