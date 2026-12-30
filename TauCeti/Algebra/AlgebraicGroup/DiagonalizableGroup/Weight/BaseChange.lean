/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange

/-!
# Base change of weight spaces

Let `V` be a right comodule over an `R`-coalgebra `C`, corestricted along a coalgebra morphism
`π : C → R[X]` as in `TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight`, and let `S`
be a commutative `R`-algebra. Give `S ⊗[R] V` the base-changed comodule structure over
`S ⊗[R] C` (`TauCeti.Comodule.baseChange`) and corestrict it along a coalgebra morphism
`πS : S ⊗[R] C → S[X]` that agrees with `π` on `1 ⊗ c`, after mapping the coefficients along
`R → S`.

Then the projection of `S ⊗[R] V` onto each weight space is the base change of the corresponding
projection of `V`, because a functional on `C` acts compatibly with base change
(`TauCeti.Comodule.convolutionAction_baseChangeDual`). Taking images, every weight space of
`S ⊗[R] V` is the base change of the corresponding weight space of `V`. No flatness is needed,
`R` and `S` may be commutative semirings, and the index type `X` needs no multiplication.

When `C` is the coordinate bialgebra of an affine group `G`, `π` exhibits a homomorphism
`D(X) → G`, and `πS` is its base change, this says that restricting a representation to
`D(X)` commutes with extension of the base ring.

## Main results

* `TauCeti.DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_baseChange`: **the
  weight projections of the base-changed comodule are the base changes of the weight
  projections.**
* `TauCeti.DiagonalizableGroup.weightSpace_baseChange`: **the weight spaces of the base-changed
  comodule are the base changes of the weight spaces.**
* `TauCeti.DiagonalizableGroup.weightSpace_monoidAlgebraBaseChange`: the case of the base change
  `BialgHom.monoidAlgebraBaseChange` of a homomorphism `D(X) → G`.
* `TauCeti.DiagonalizableGroup.injective_baseChange_subtype_weightSpace`: a weight space is a
  direct summand, so its inclusion stays injective after base change.
* `TauCeti.DiagonalizableGroup.flat_weightSpace` and
  `TauCeti.DiagonalizableGroup.flat_quotient_weightSpace`: the weight spaces of a flat comodule, and
  the quotients by them, are flat.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

section Injective

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {X : Type*}
variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]

variable (S V) in
/-- **A weight space is a direct summand**, so its inclusion stays injective after any base
change, flat or not. -/
theorem injective_baseChange_subtype_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    Function.Injective ((weightSpace V π x).subtype.baseChange S) := by
  classical
  exact ((weightSpace V π x).subtype.baseChange S).injective_rangeRestrict_iff.mp
    (DirectSum.IsInternal.toBaseChange_injective (S := S) _ (isInternal_weightSpace V π) x)

/-- **The weight spaces of a flat comodule are flat**, since they are direct summands. -/
theorem flat_weightSpace [Module.Flat R V] (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    Module.Flat R (weightSpace V π x) :=
  .of_retract (weightSpace V π x).subtype
    (LinearMap.codRestrict _
      (Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x))))
      (convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x))
    (LinearMap.ext fun v ↦ Subtype.ext <|
      convolutionAction_convPrecomp_monoidCoeff_of_mem v.property)

end Injective

/-- **The quotient of a flat comodule by a weight space is flat**: it is isomorphic to the sum of
the other weight spaces. -/
theorem flat_quotient_weightSpace {R C X V : Type*} [CommRing R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommGroup V] [Module R V] [Comodule R C V] [Module.Flat R V]
    (π : C →ₗc[R] MonoidAlgebra R X) (x : X) : Module.Flat R (V ⧸ weightSpace V π x) := by
  let q : V →ₗ[R] V :=
    Comodule.convolutionAction (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x)))
  have hq (v : V) : q v ∈ weightSpace V π x :=
    convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x v
  refine .of_retract ((weightSpace V π x).liftQ (.id - q) fun v hv ↦ ?_) (weightSpace V π x).mkQ ?_
  · simp [q, convolutionAction_convPrecomp_monoidCoeff_of_mem hv]
  · ext v
    simp [(Submodule.Quotient.mk_eq_zero _).mpr (hq v), -mem_weightSpace]

section Projection

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {X : Type*}
variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]
variable (π : C →ₗc[R] MonoidAlgebra R X) (πS : S ⊗[R] C →ₗc[S] MonoidAlgebra S X)
  (hπ : ∀ c x, (πS (1 ⊗ₜ c)).coeff x = algebraMap R S ((π c).coeff x)) (x : X)

include hπ

/-- **Weight projections commute with base change.** If `πS : S ⊗[R] C → S[X]` agrees with
`π : C → R[X]` on `1 ⊗ c` after mapping coefficients along `R → S`, then the projection of the
base-changed comodule `S ⊗[R] V` onto its `x`-weight submodule is the base change of the
projection of `V` onto its `x`-weight submodule. -/
theorem convolutionAction_convPrecomp_monoidCoeff_baseChange :
    letI := Comodule.baseChange (R := R) (H := C) (M := V) S
    Comodule.convolutionAction (M := S ⊗[R] V)
        (πS.convPrecomp (.toConv (Comodule.monoidCoeff S X x))) =
      (Comodule.convolutionAction (M := V)
        (π.convPrecomp (.toConv (Comodule.monoidCoeff R X x)))).baseChange S := by
  rw [← Comodule.convolutionAction_baseChangeDual]
  -- The coefficient of `x` after `πS` is the base change of the coefficient of `x` after `π`.
  congr 1
  ext c
  simp [hπ, Algebra.algebraMap_eq_smul_one]

/-- **Weight spaces commute with base change.** If `πS : S ⊗[R] C → S[X]` agrees with
`π : C → R[X]` on `1 ⊗ c` after mapping coefficients along `R → S`, then the `x`-weight space
of the base-changed comodule `S ⊗[R] V` is the base change of the `x`-weight space of `V`.

No flatness of `S` over `R` is assumed. -/
theorem weightSpace_baseChange :
    letI := Comodule.baseChange (R := R) (H := C) (M := V) S
    weightSpace (S ⊗[R] V) πS x = (weightSpace V π x).baseChange S := by
  let _ := Comodule.baseChange (R := R) (H := C) (M := V) S
  rw [← range_convolutionAction_convPrecomp_monoidCoeff,
    convolutionAction_convPrecomp_monoidCoeff_baseChange V π πS hπ, LinearMap.range_baseChange,
    range_convolutionAction_convPrecomp_monoidCoeff]

end Projection

/-- **Weight spaces of the base change of a homomorphism `D(X) → G`.** For the coordinate map
`π : C → R[X]` of the homomorphism, the `x`-weight space of `S ⊗[R] V` for the base change of `π` is
the base change of the `x`-weight space of `V` for `π`. -/
@[simp]
theorem weightSpace_monoidAlgebraBaseChange {R S C X : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring C] [Bialgebra R C] [CommMonoid X] (V : Type*) [AddCommMonoid V]
    [Module R V] [Comodule R C V] (π : C →ₐc[R] MonoidAlgebra R X) (x : X) :
    letI := Comodule.baseChange (R := R) (H := C) (M := V) S
    weightSpace (S ⊗[R] V) (π.monoidAlgebraBaseChange S).toCoalgHom x =
      (weightSpace V π.toCoalgHom x).baseChange S :=
  weightSpace_baseChange V π.toCoalgHom _ (by simp) x

end TauCeti.DiagonalizableGroup
