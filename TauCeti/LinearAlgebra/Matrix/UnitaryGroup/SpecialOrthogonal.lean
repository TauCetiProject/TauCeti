/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Map

/-!
# Real special orthogonal matrices as unitary matrices

Read over `ℂ`, a real orthogonal matrix is unitary, and a real special orthogonal matrix is
special unitary. These are the inclusions `SO(n) → U(n)` and `SO(n) → SU(n)`, as monoid homs; the
first is the restriction to `SO(n)` of `Matrix.unitaryMap` for `ℝ → ℂ`. Their ranges are the
subgroups by which one forms the homogeneous spaces `U(n)/SO(n)` and `SU(n)/SO(n)`, the oriented
Lagrangian Grassmannian of `ℂⁿ` and its planes of phase one.

## Main definitions

* `Matrix.specialOrthogonalGroup.toUnitaryGroup`: the inclusion `SO(n) →* U(n)`.
* `Matrix.specialOrthogonalGroup.toSpecialUnitaryGroup`: the inclusion `SO(n) →* SU(n)`.
-/

public section

namespace Matrix.specialOrthogonalGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real special orthogonal matrix, read over `ℂ`, is unitary: the inclusion
`SO(n) →* U(n)`. -/
noncomputable def toUnitaryGroup : specialOrthogonalGroup n ℝ →* unitaryGroup n ℂ :=
  (unitaryMap (algebraMap ℝ ℂ) fun _ ↦ by simp).comp
    (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)

/-- The inclusion `SO(n) → U(n)` reads the entries of a real matrix as complex numbers. -/
@[simp]
theorem coe_toUnitaryGroup (R : specialOrthogonalGroup n ℝ) :
    (toUnitaryGroup R : Matrix n n ℂ) = (R : Matrix n n ℝ).map (algebraMap ℝ ℂ) := by
  simp [toUnitaryGroup, coe_unitaryMap]

/-- A real special orthogonal matrix, read over `ℂ`, is special unitary: the inclusion
`SO(n) →* SU(n)`. -/
noncomputable def toSpecialUnitaryGroup : specialOrthogonalGroup n ℝ →* specialUnitaryGroup n ℂ :=
  ((unitaryGroup n ℂ).subtype.comp toUnitaryGroup).codRestrict _ fun R ↦
    mem_specialUnitaryGroup_iff.2 ⟨(toUnitaryGroup R).property, by
      rw [MonoidHom.comp_apply, Submonoid.coe_subtype, coe_toUnitaryGroup,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        (mem_specialUnitaryGroup_iff.1 R.property).2, map_one]⟩

/-- The inclusion `SO(n) → SU(n)` reads the entries of a real matrix as complex numbers. -/
@[simp]
theorem coe_toSpecialUnitaryGroup (R : specialOrthogonalGroup n ℝ) :
    (toSpecialUnitaryGroup R : Matrix n n ℂ) = (R : Matrix n n ℝ).map (algebraMap ℝ ℂ) :=
  coe_toUnitaryGroup R

end Matrix.specialOrthogonalGroup
