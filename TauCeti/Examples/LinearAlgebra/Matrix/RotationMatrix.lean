/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# The generator of the plane rotations

The real matrix `!![0, 1; -1, 0]` (`TauCeti.Examples.rotationMatrix`) generates the rotations of the
plane: `exp (θ • !![0, 1; -1, 0])` is a rotation by
`Matrix.SpecialLinearGroup.exp_smul_eq_coe_rotation`. Its complex eigenvalues are `±i`
(`TauCeti.Examples.spectrum_rotationMatrix`), on the imaginary axis. Examples in several files use
it to show that a hypothesis on symmetry or on the real parts of the eigenvalues is needed.
-/

public section

open Matrix Complex

namespace TauCeti.Examples

/-- The generator `!![0, 1; -1, 0]` of the rotations of the plane. -/
abbrev rotationMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The complex eigenvalues of the rotation generator `!![0, 1; -1, 0]` are `± i`. -/
theorem spectrum_rotationMatrix :
    spectrum ℂ (rotationMatrix.map (algebraMap ℝ ℂ)) = {I, -I} :=
  spectrum_eq_pair_fin_two (by simp [trace_fin_two]) (by simp [det_fin_two])

end TauCeti.Examples
