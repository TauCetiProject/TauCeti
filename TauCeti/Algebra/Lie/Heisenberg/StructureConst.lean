/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Basis.StructureConst
public import TauCeti.Algebra.Lie.Heisenberg.Basic
import Mathlib.Tactic.FinCases

/-!
# Structure constants of the Heisenberg Lie algebra

In the standard basis `x, y, z` of the Heisenberg Lie algebra (`TauCeti.heisenbergBasis`), the
only nonzero brackets of basis vectors are `⁅x, y⁆ = z` and `⁅y, x⁆ = -z`. So the structure
constants (`Module.Basis.lieStructureConst`) are `c x y z = 1`, `c y x z = -1` and `0` otherwise:
they are integers of absolute value at most `1`, and lie in `D⁻¹ℤ` with numerators at most `1` for
`D = 1`.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **The structure constants of the Heisenberg Lie algebra** in its standard basis `x, y, z`:
`c x y z = 1`, `c y x z = -1`, and all others vanish. -/
theorem lieStructureConst_heisenbergBasis (i j l : Fin 3) :
    (heisenbergBasis R).lieStructureConst i j l =
      if i = 0 ∧ j = 1 ∧ l = 2 then 1 else if i = 1 ∧ j = 0 ∧ l = 2 then -1 else 0 := by
  have hz : (heisenbergBasis R).repr (heisenbergZ R) = Finsupp.single 2 1 := by
    rw [← heisenbergBasis_two, Module.Basis.repr_self]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [Module.Basis.lieStructureConst_def, lie_heisenbergX_heisenbergY,
      lie_heisenbergY_heisenbergX, heisenbergZ_lie, lie_heisenbergZ, hz]

end TauCeti
