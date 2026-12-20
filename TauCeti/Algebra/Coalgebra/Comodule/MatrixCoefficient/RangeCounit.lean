/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism

/-!
# The counit on the range of a matrix coefficient morphism

Restricting the counit to the range recovers the original functional after composition.
-/

public section

namespace TauCeti.Comodule

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The counit on the range of a matrix coefficient morphism pulls back to its functional. -/
theorem counit_comp_range_matrixCoefficientHom {V : Type*} [AddCommMonoid V] [Module R V]
    [Comodule R C V] [Module.Flat R C] (φ : Module.Dual R V) :
    Coalgebra.counit (R := R) (A := C) ∘ₗ
        (Hom.range (matrixCoefficientHom (C := C) φ)).subtype.toLinearMap ∘ₗ
          ((matrixCoefficientHom (C := C) φ).codRestrict _ (Hom.mem_range_self _)).toLinearMap =
      φ := by
  refine LinearMap.ext fun v ↦ ?_
  refine Eq.trans (congrArg (Coalgebra.counit (R := R) (A := C)) ?_)
    (counit_matrixCoefficient (C := C) φ v)
  exact (Subcomodule.subtype_apply _ _).trans
    ((Hom.codRestrict_apply _ _ _ v).trans (matrixCoefficientHom_apply _ v))

end TauCeti.Comodule
