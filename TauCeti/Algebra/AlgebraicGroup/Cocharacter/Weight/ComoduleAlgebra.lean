/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# The weight grading of a comodule algebra

Let `l` be a cocharacter with coordinate map `H →ₐc[R] LaurentPolynomial R`. On an algebra with a
multiplicative and unital `H`-coaction, the weight spaces of `l` form a grading by `ℤ`: the unit has
weight `0`, and weights add in a product
(`BialgHom.gradedMonoid_cocharacterWeightSpace_of_isRightComoduleAlgebra`). For a bundled comodule
algebra this is the instance `BialgHom.gradedMonoid_cocharacterWeightSpace`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open TauCeti

namespace BialgHom

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- For a multiplicative and unital coaction, the weight spaces of a cocharacter grade the
algebra: `1` has weight `0`, and weights add in a product. -/
theorem gradedMonoid_cocharacterWeightSpace_of_isRightComoduleAlgebra [ρ : Comodule R H A]
    (h : IsRightComoduleAlgebra ρ) : SetLike.GradedMonoid (l.cocharacterWeightSpace A) where
  one_mem := by
    simp [h.coact_one, Algebra.TensorProduct.one_def]
  mul_mem m n a b ha hb := by
    have hl : l.toLinearMap = (l : H →ₐ[R] LaurentPolynomial R).toLinearMap :=
      (toAlgHom_toLinearMap l).symm
    rw [mem_cocharacterWeightSpace, ← AlgHom.toLinearMap_id, hl,
      ← Algebra.TensorProduct.map_apply_eq_map] at ha hb ⊢
    rw [h.coact_mul, map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul,
      LaurentPolynomial.T_add]

/-- The weight spaces of a cocharacter in a comodule algebra form a grading. -/
instance gradedMonoid_cocharacterWeightSpace [ComoduleAlgebra R H A] :
    SetLike.GradedMonoid (l.cocharacterWeightSpace A) :=
  l.gradedMonoid_cocharacterWeightSpace_of_isRightComoduleAlgebra
    ComoduleAlgebra.isRightComoduleAlgebra

end BialgHom
