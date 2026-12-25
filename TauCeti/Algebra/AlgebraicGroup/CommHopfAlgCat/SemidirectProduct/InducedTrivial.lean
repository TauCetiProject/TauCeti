/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.InducedTrivial
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.SemidirectProduct

/-!
# Induction from the normal factor of a semidirect product

Let `L = N ⋊ Q` be a semidirect product of affine group schemes over a commutative ring. The normal
factor `N` is the kernel of the projection `L → Q`, and the projection has a section. So the
comodule induced from the trivial comodule along the inclusion of `N`, the functions `O(L/N)`, is
the regular comodule `O(Q)` of the quotient, on which `L` acts through the projection. Together with
`TauCeti.Comodule.tensorInducedTrivialLift` this turns an `N`-equivariant map `W → M` of
`L`-representations into an `L`-equivariant map `W → M ⊗ O(L/N)` with `O(L/N) ≅ O(Q)`.

## Main definitions

* `TauCeti.GrpObj.Action.coordinateRightHomInducedTrivial`: the morphism `O(Q) → O(L/N)`.
* `TauCeti.GrpObj.Action.coordinateRightHomInducedTrivialEquiv`: the same map as an isomorphism of
  algebras.

## Main results

* `TauCeti.GrpObj.Action.one_tmul_mem_inducedTrivial_coordinateInl_iff`: a function is invariant
  under translation by the normal factor exactly when it comes from the acting factor.
* `TauCeti.GrpObj.Action.coordinateRightHomInducedTrivial_bijective`: the morphism `O(Q) → O(L/N)`
  is bijective.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.GrpObj.Action

universe u

noncomputable section

variable {k : Type u} [CommRing k]
variable {H K : _root_.CommHopfAlgCat.{u} k}
variable (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
variable [Module.Flat k A.coordinateHopfAlgebra]

/-- The tensor `1 ⊗ c` lies in the comodule induced from the trivial comodule of the normal factor
exactly when the function `c` is pulled back from the acting factor. -/
theorem one_tmul_mem_inducedTrivial_coordinateInl_iff {c : A.coordinateHopfAlgebra} :
    (1 : k) ⊗ₜ[k] c ∈ Comodule.inducedTrivial A.coordinateInl.hom ↔
      c ∈ Set.range A.coordinateRightHom.hom :=
  CommHopfAlgCat.one_tmul_mem_inducedTrivial_iff_mem_range A.coordinateInl_surjective
    A.kerOfSurjective_coordinateInl
    (CommHopfAlgCat.Hom.coinvariants_kernelHopfIdeal_eq_range_of_leftInverse _
      (A.coordinateInr.hom : A.coordinateHopfAlgebra →+* K) A.coordinateInr_coordinateRightHom)

/-- The morphism from the regular comodule of the acting factor, viewed as a comodule of the
semidirect product along the projection, to the comodule induced from the trivial comodule of the
normal factor. It sends `x` to `1 ⊗ x`, with `x` pulled back to the semidirect product. -/
def coordinateRightHomInducedTrivial :
    letI := Comodule.Corestrict (R := k) (M := K) A.coordinateRightHom.hom.toCoalgHom
    Comodule.Hom k A.coordinateHopfAlgebra K (Comodule.inducedTrivial A.coordinateInl.hom) :=
  Comodule.pullbackToInducedTrivial A.coordinateRightHom.hom A.coordinateInl.hom fun x ↦
    A.one_tmul_mem_inducedTrivial_coordinateInl_iff.mpr ⟨x, rfl⟩

-- The lemma fires before the subterms of its left-hand side are simplified: `simp` would otherwise
-- first rewrite the carrier of `coordinateHopfAlgebra` to a tensor product.
/-- The morphism `O(Q) → O(L/N)` sends `x` to `1 ⊗ x`. -/
@[simp↓]
theorem coe_coordinateRightHomInducedTrivial_apply (x : K) :
    (A.coordinateRightHomInducedTrivial x : k ⊗[k] A.coordinateHopfAlgebra) =
      1 ⊗ₜ[k] A.coordinateRightHom.hom x :=
  Comodule.coe_pullbackToInducedTrivial_apply _ x

/-- **Induction from the normal factor.** The comodule induced from the trivial comodule of the
normal factor of a semidirect product is the regular comodule of the acting factor. -/
theorem coordinateRightHomInducedTrivial_bijective :
    Function.Bijective A.coordinateRightHomInducedTrivial :=
  Comodule.pullbackToInducedTrivial_bijective A.coordinateRightHom_injective
    fun _ ↦ A.one_tmul_mem_inducedTrivial_coordinateInl_iff

/-- **Functions on the quotient by the normal factor.** The pullback of functions along the
projection is an isomorphism of algebras from the coordinate algebra of the acting factor to the
algebra of the comodule induced from the trivial comodule of the normal factor. -/
def coordinateRightHomInducedTrivialEquiv :
    K ≃ₐ[k] Comodule.inducedTrivialSubalgebra A.coordinateInl.hom :=
  Comodule.pullbackEquivInducedTrivial A.coordinateRightHom_injective
    fun _ ↦ A.one_tmul_mem_inducedTrivial_coordinateInl_iff

-- The lemma fires early for the same reason as `coe_coordinateRightHomInducedTrivial_apply`.
/-- The isomorphism of algebras is the morphism of comodules `coordinateRightHomInducedTrivial`. -/
@[simp↓]
theorem coe_coordinateRightHomInducedTrivialEquiv_apply (x : K) :
    (A.coordinateRightHomInducedTrivialEquiv x : k ⊗[k] A.coordinateHopfAlgebra) =
      A.coordinateRightHomInducedTrivial x :=
  (Comodule.coe_pullbackEquivInducedTrivial_apply _ _ x).trans
    (A.coe_coordinateRightHomInducedTrivial_apply x).symm

end

end TauCeti.GrpObj.Action
