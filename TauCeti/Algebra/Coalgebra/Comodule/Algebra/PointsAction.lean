/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Algebra
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Points act on comodule algebras by algebra maps

Let `B` be an `R`-algebra with a right `C`-coaction that is unital and multiplicative
(`IsRightComoduleAlgebra`). An `A`-point `g : C →ₐ[R] A` acts on the scalar extension `A ⊗[R] B`
by `endOfPoint B g`, which pushes the coaction coefficients through `g`. Since the coaction is an
algebra homomorphism, so is this action: it is the `A`-linear extension (`AlgHom.liftEquiv`) of
the composite of `coactAlgHom`, of `g` on the second factor, and of the swap of factors. For a
comodule algebra over the coordinate ring of an affine monoid scheme, this says that the points
act on the algebra by algebra endomorphisms.

## Main declarations

* `TauCeti.IsRightComoduleAlgebra.endOfPointAlgHom`: the point action on the scalar extension of a
  comodule algebra, as an `A`-algebra homomorphism.
* `TauCeti.IsRightComoduleAlgebra.toLinearMap_endOfPointAlgHom`: its underlying linear map is
  `endOfPoint`.
* `TauCeti.IsRightComoduleAlgebra.endOfPoint_one` and
  `TauCeti.IsRightComoduleAlgebra.endOfPoint_mul`: points fix the unit and act multiplicatively.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace IsRightComoduleAlgebra

variable {R C B A : Type*} [CommSemiring R] [Semiring C] [Algebra R C] [Coalgebra R C]
  [Semiring B] [Algebra R B] [ρ : Comodule R C B] [CommSemiring A] [Algebra R A]

/-- The action of an `A`-point `g` on the scalar extension `A ⊗[R] B` of a comodule algebra, as an
`A`-algebra homomorphism. Its underlying linear map is `endOfPoint`
(`IsRightComoduleAlgebra.toLinearMap_endOfPointAlgHom`). -/
noncomputable def endOfPointAlgHom (h : IsRightComoduleAlgebra ρ) (g : C →ₐ[R] A) :
    A ⊗[R] B →ₐ[A] A ⊗[R] B :=
  AlgHom.liftEquiv R A B (A ⊗[R] B)
    ((Algebra.TensorProduct.comm R B A).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R B) g).comp h.coactAlgHom))

/-- The algebra homomorphism `h.endOfPointAlgHom g` is the action `endOfPoint` of the point `g`. -/
@[simp]
theorem toLinearMap_endOfPointAlgHom (h : IsRightComoduleAlgebra ρ) (g : C →ₐ[R] A) :
    (h.endOfPointAlgHom g).toLinearMap = Comodule.endOfPoint B g := by
  apply LinearMap.restrictScalars_injective R
  refine TensorProduct.ext' fun a x ↦ ?_
  rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
    endOfPointAlgHom, AlgHom.liftEquiv_tmul, Comodule.endOfPoint_tmul, AlgHom.comp_apply,
    AlgHom.comp_apply, coactAlgHom_apply, ← AlgHom.lTensor_toLinearMap_apply,
    AlgEquiv.coe_toAlgHom, ← AlgEquiv.toLinearEquiv_apply,
    Algebra.TensorProduct.comm_toLinearEquiv]

/-- The algebra homomorphism `h.endOfPointAlgHom g` acts by `endOfPoint`. -/
@[simp]
theorem endOfPointAlgHom_apply (h : IsRightComoduleAlgebra ρ) (g : C →ₐ[R] A) (x : A ⊗[R] B) :
    h.endOfPointAlgHom g x = Comodule.endOfPoint B g x := by
  rw [← AlgHom.toLinearMap_apply, toLinearMap_endOfPointAlgHom]

/-- Points fix the unit of the scalar extension of a comodule algebra. -/
theorem endOfPoint_one (h : IsRightComoduleAlgebra ρ) (g : C →ₐ[R] A) :
    Comodule.endOfPoint B g 1 = 1 := by
  rw [← h.endOfPointAlgHom_apply, map_one]

/-- Points act on the scalar extension of a comodule algebra multiplicatively. -/
theorem endOfPoint_mul (h : IsRightComoduleAlgebra ρ) (g : C →ₐ[R] A) (x y : A ⊗[R] B) :
    Comodule.endOfPoint B g (x * y) = Comodule.endOfPoint B g x * Comodule.endOfPoint B g y := by
  simp only [← h.endOfPointAlgHom_apply, map_mul]

end IsRightComoduleAlgebra

end TauCeti
