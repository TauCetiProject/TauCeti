/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.RepresentationTheory.Smooth.Transpose

/-!
# Examples for the transpose right action

The right representation `v • g = ρ (gᵀ) v` attached to a smooth representation `ρ` of `GL n R`
is neither the contragredient nor a twist by inverse transpose. A diagonal matrix acts on the
right exactly as it acts on the left (inverse transpose would act by the inverse diagonal
matrix), and the upper unipotent matrix `[[1, b], [0, 1]]` acts on the right as the lower
unipotent matrix `[[1, 0], [b, 1]]` acts on the left. Converting to a right representation and
back gives the original action, with no determinant factor.
-/

public section

open CategoryTheory MulOpposite Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Examples.SmoothRepTranspose

variable {A : Type} [Semiring A] {R : Type} [CommRing R] [TopologicalSpace R]

/-- A diagonal matrix acts on the right as it acts on the left. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (V : SmoothRep.{0} A (GL ι R)) (t : ι → Rˣ) :
    ((SmoothRep.transposeEquiv A ι R).functor.obj V).obj.ρ (op (GeneralLinearGroup.diagonal t)) =
      V.obj.ρ (GeneralLinearGroup.diagonal t) := by
  rw [SmoothRep.transposeEquiv_functor_obj_ρ_op]
  congr 1
  ext : 1
  simp [GeneralLinearGroup.coe_diagonal_apply]

/-- The upper unipotent matrix `[[1, b], [0, 1]]` acts on the right as the lower unipotent matrix
`[[1, 0], [b, 1]]` acts on the left. -/
example (V : SmoothRep.{0} A (GL (Fin 2) R)) (b : R) :
    ((SmoothRep.transposeEquiv A (Fin 2) R).functor.obj V).obj.ρ (op (upperRightHom b)) =
      V.obj.ρ ⟨!![1, 0; b, 1], !![1, 0; -b, 1], by simp [one_fin_two], by simp [one_fin_two]⟩ := by
  rw [SmoothRep.transposeEquiv_functor_obj_ρ_op]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperRightHom_apply]

/-- Converting a smooth representation to a right representation and back gives back the
original action. -/
example {n : Type} [Fintype n] [DecidableEq n] (V : SmoothRep.{0} A (GL n R)) (g : GL n R) :
    ((SmoothRep.transposeEquiv A n R).inverse.obj
      ((SmoothRep.transposeEquiv A n R).functor.obj V)).obj.ρ g = V.obj.ρ g := by
  rw [SmoothRep.transposeEquiv_inverse_obj_ρ, ← op_unop (transposeMulEquiv n g),
    SmoothRep.transposeEquiv_functor_obj_ρ_op]
  exact congrArg V.obj.ρ (Units.ext (by simp))

end TauCeti.Examples.SmoothRepTranspose
