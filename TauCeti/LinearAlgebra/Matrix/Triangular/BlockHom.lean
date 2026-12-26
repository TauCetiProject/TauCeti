/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The block triangular homomorphism of an element

For an element `s` of an `R`-algebra `A`, the map `(x, y) ↦ !![x, 0; s x - y s, y]` is a
homomorphism of algebras `A × A →ₐ[R] Matrix (Fin 2) (Fin 2) A`
(`TauCeti.blockTriangularHom`). It is the diagonal embedding followed by conjugation with the
unipotent matrix `!![1, 0; s, 1]`. Its lower left entry measures how far `s` is from intertwining
`x` and `y`, so applying a functional calculus to `!![a, 0; s a - b s, b]` compares the values of
that calculus at `a` and at `b`.

## Main definitions

* `TauCeti.blockTriangularHom`: the homomorphism `(x, y) ↦ !![x, 0; s x - y s, y]`.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- The algebra homomorphism `(x, y) ↦ !![x, 0; s x - y s, y]`, the conjugate of the diagonal
embedding by the unipotent matrix `!![1, 0; s, 1]`. -/
def blockTriangularHom (s : A) : A × A →ₐ[R] Matrix (Fin 2) (Fin 2) A :=
  AlgHom.ofLinearMap
    { toFun := fun x ↦ !![x.1, 0; s * x.1 - x.2 * s, x.2]
      map_add' := fun x y ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mul_add, add_mul, add_sub_add_comm]
      map_smul' := fun c x ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [smul_sub] }
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun x y ↦ by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_sub, sub_mul, mul_assoc])

@[simp]
theorem blockTriangularHom_apply (s : A) (x : A × A) :
    blockTriangularHom R s x = !![x.1, 0; s * x.1 - x.2 * s, x.2] := (rfl)

end TauCeti
