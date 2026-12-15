/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Quaternion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DivisionRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.FiniteField

/-!
# Checks for the Steinberg kernel of a division ring

* Over a finite field, `K₂` lies in the diagonal subgroup, and every diagonal element of `K₂` is
  trivial because every Steinberg symbol is. So `K₂(𝔽_q)` is trivial and the stable map
  `St(𝔽_q) → GL(𝔽_q)` is injective (Milnor, Corollaries 9.9 and 9.13).
* The containment in the monomial subgroup needs no commutativity: it holds in rank three over the
  rational quaternions `ℍ[ℚ]`, a skew field.
* `St₃(ℚ)` is a central extension of its image in `GL₃(ℚ)`.
-/

open TauCeti TauCeti.IndexedSteinbergGroup
open scoped Quaternion

/-- `K₂` of a finite field is trivial. -/
example (F : Type*) [Field F] [Finite F] (x : AlgebraicK2 F) : x = 1 :=
  AlgebraicK2.eq_one_of_mem_diagonalSubgroup_of_finite
    (SteinbergGroup.ker_toStableGL_le_diagonalSubgroup x.property)

/-- The stable map `St(𝔽_q) → GL(𝔽_q)` is injective. -/
example (F : Type*) [Field F] [Finite F] : Function.Injective (SteinbergGroup.toStableGL F) :=
  (SteinbergGroup.toStableGL_injective_iff_ker_le_diagonalSubgroup_of_finite F).2
    SteinbergGroup.ker_toStableGL_le_diagonalSubgroup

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
