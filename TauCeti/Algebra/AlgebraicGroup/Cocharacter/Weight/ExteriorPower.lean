/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.ComoduleAlgebra
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact

/-!
# Weights in exterior powers

Let `l` be a cocharacter with coordinate map `H →ₐc[R] LaurentPolynomial R`, and `V` an
`H`-comodule. The exterior algebra of `V` is an algebra with a multiplicative and unital
`H`-coaction, so weights add in its products
(`BialgHom.gradedMonoid_cocharacterWeightSpace_of_isRightComoduleAlgebra`). Hence a wedge
`v₁ ∧ ⋯ ∧ vₙ` of weight vectors is a weight vector of the exterior power `⋀ⁿ V`, and its weight is
the sum of the weights of the `vᵢ` (`BialgHom.ιMulti_mem_cocharacterWeightSpace`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open TauCeti

namespace BialgHom

variable {R H V : Type*} [CommRing R] [CommSemiring H] [Bialgebra R H]
  [AddCommGroup V] [Module R V] [Comodule R H V] (l : H →ₐc[R] LaurentPolynomial R)

attribute [local instance] Comodule.exteriorPower Comodule.exteriorAlgebra

/-- **Weights add in an exterior power.** The wedge of vectors of weights `wt i` has weight
`∑ i, wt i`. -/
theorem ιMulti_mem_cocharacterWeightSpace {n : ℕ} {v : Fin n → V} {wt : Fin n → ℤ}
    (hv : ∀ i, v i ∈ l.cocharacterWeightSpace V (wt i)) :
    exteriorPower.ιMulti R n v ∈ l.cocharacterWeightSpace (⋀[R]^n V) (∑ i, wt i) := by
  have hι (i : Fin n) : ExteriorAlgebra.ι R (v i) ∈
      l.cocharacterWeightSpace (ExteriorAlgebra R V) (wt i) := by
    simpa only [Comodule.Hom.exteriorAlgebraι_apply] using
      l.map_mem_cocharacterWeightSpace (Comodule.Hom.exteriorAlgebraι R H V) (hv i)
  have hgraded : SetLike.GradedMonoid (l.cocharacterWeightSpace (ExteriorAlgebra R V)) :=
    l.gradedMonoid_cocharacterWeightSpace_of_isRightComoduleAlgebra
      (Comodule.isRightComoduleAlgebra_exteriorAlgebra R H V)
  -- The exterior power is a subcomodule of the exterior algebra.
  rw [l.cocharacterWeightSpace_eq_comap_of_injective (Comodule.Hom.exteriorPowerSubtype R H V n)
    fun x y h ↦ by simpa using h]
  simpa [ExteriorAlgebra.ιMulti_apply, List.sum_ofFn] using
    SetLike.list_prod_ofFn_mem_graded _ _ hι

end BialgHom
