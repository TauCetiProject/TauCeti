/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Right comodule algebra laws

`IsRightComoduleAlgebra` expresses that a given `Comodule` coaction respects the algebra
structure on its domain and the tensor-product algebra structure on its codomain.
`Comodule.isRightComoduleAlgebra_trivial` verifies the laws for `Comodule.trivial`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R C A : Type*} [CommSemiring R] [Semiring C] [Semiring A] [Algebra R A]

/-- A fixed right coaction `ρ : Comodule R C A` preserves the unit and multiplication
of the `R`-algebra `A`, with products computed in `A ⊗[R] C`. The algebra and coalgebra
structures on `C` need not form a bialgebra to state these laws. -/
structure IsRightComoduleAlgebra [Algebra R C] [Coalgebra R C] (ρ : Comodule R C A) : Prop where
  /-- The coaction takes the unit to the unit of the tensor-product algebra. -/
  coact_one : ρ.coact 1 = 1
  /-- The coaction preserves products in the tensor-product algebra. -/
  coact_mul (a b : A) : ρ.coact (a * b) = ρ.coact a * ρ.coact b

/-- Over an `R`-bialgebra `C`, the trivial right coaction on an `R`-algebra `A` is unital
and multiplicative. -/
theorem Comodule.isRightComoduleAlgebra_trivial [Bialgebra R C] :
    IsRightComoduleAlgebra (Comodule.trivial (R := R) (C := C) (M := A)) := by
  let includeLeft : A →ₐ[R] A ⊗[R] C := Algebra.TensorProduct.includeLeft
  have hcoact : (Comodule.trivial (R := R) (C := C) (M := A)).coact =
      includeLeft.toLinearMap := by
    ext a
    simp [includeLeft]
  constructor
  · rw [hcoact]
    exact map_one includeLeft
  · intro a b
    rw [hcoact]
    exact map_mul includeLeft a b

end TauCeti
