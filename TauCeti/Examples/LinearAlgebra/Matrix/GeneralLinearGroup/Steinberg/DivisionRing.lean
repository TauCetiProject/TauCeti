/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Quaternion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DivisionRing

/-!
# Checks for the Steinberg kernel of a division ring

* The containment in the monomial subgroup needs no commutativity: it holds in rank three over the
  rational quaternions `ℍ[ℚ]`, a skew field.
* `St₃(ℚ)` is a central extension of its image in `GL₃(ℚ)`.
-/

open TauCeti TauCeti.IndexedSteinbergGroup
open scoped Quaternion

/-- The containment holds over the skew field `ℍ[ℚ]` of rational quaternions. -/
example : (toGL (ι := Fin 3) (R := ℍ[ℚ])).ker ≤ monomialSubgroup (Fin 3) ℍ[ℚ] :=
  ker_toGL_le_monomialSubgroup (by simp)

/-- The quaternions `i` and `j` do not commute, so `ℍ[ℚ]` is not a field. -/
example : (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := by
  intro h
  have := congrArg QuaternionAlgebra.imK h
  norm_num [Quaternion.imK_mul] at this

/-- `St₃(ℚ)` is a central extension of its image in `GL₃(ℚ)`. -/
example :
    (toGL (ι := Fin 3) (R := ℚ)).ker ≤ Subgroup.center (IndexedSteinbergGroup (Fin 3) ℚ) :=
  ker_toGL_le_center (by simp)
