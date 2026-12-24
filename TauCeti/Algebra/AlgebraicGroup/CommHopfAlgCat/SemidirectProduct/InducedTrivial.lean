/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.InducedTrivial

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

* `TauCeti.GrpObj.Action.kerOfSurjective_coordinateInl`: the normal factor is the kernel of the
  projection to the acting factor.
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

/-- On coordinate algebras, the inclusion of the normal factor is evaluation of the right tensor
factor at the identity. -/
theorem coordinateInl_apply (c : A.coordinateHopfAlgebra) :
    A.coordinateInl.hom c = Algebra.TensorProduct.rid k k H
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k K)
        (A.coordinateAlgEquiv c)) := by
  have hcounit (t : A.coordinateHopfAlgebra ⊗[k] A.coordinateHopfAlgebra) :
      Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k K)
        (Algebra.TensorProduct.map (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H)
          (A.coordinateInr.hom : A.coordinateHopfAlgebra →ₐ[k] K) t) =
      (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H).toLinearMap.rTensor k
        (Coalgebra.counit.lTensor A.coordinateHopfAlgebra t) := by
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul, AlgHom.id_apply, Bialgebra.counitAlgHom_apply]
      exact congrArg _ (CoalgHomClass.counit_comp_apply A.coordinateInr.hom b)
  rw [← A.map_coordinateInl_coordinateInr_comul, hcounit, Bialgebra.comulAlgHom_apply,
    Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul, Algebra.TensorProduct.rid_tmul,
    one_smul]
  -- What remains is the coercion of the bialgebra morphism to a linear map.
  rfl

/-- On coordinate algebras, the inclusion of the normal factor is surjective: it is a closed
immersion. -/
theorem coordinateInl_surjective : Function.Surjective A.coordinateInl.hom := fun h ↦
  ⟨A.coordinateAlgEquiv.symm (h ⊗ₜ 1), by
    rw [coordinateInl_apply, AlgEquiv.apply_symm_apply, Algebra.TensorProduct.map_tmul, map_one,
      Algebra.TensorProduct.rid_tmul, one_smul, AlgHom.id_apply]⟩

/-- **The normal factor is the kernel of the projection.** The Hopf ideal of the normal factor of a
semidirect product is the kernel Hopf ideal of the projection to the acting factor. -/
theorem kerOfSurjective_coordinateInl :
    HopfIdeal.kerOfSurjective A.coordinateInl.hom A.coordinateInl_surjective =
      CommHopfAlgCat.kernelHopfIdeal A.coordinateRightHom := by
  let I := CommHopfAlgCat.kernelHopfIdeal A.coordinateRightHom
  -- Modulo the kernel ideal, `h ⊗ x` is `h ⊗ 1` times the counit of `x`.
  have key (t : H ⊗[k] K) : A.coordinateAlgEquiv.symm t - A.coordinateAlgEquiv.symm
      (Algebra.TensorProduct.rid k k H (Algebra.TensorProduct.map (AlgHom.id k H)
        (Bialgebra.counitAlgHom k K) t) ⊗ₜ 1) ∈ I.toIdeal := by
    induction t with
    | add s t hs ht =>
      simp only [map_add, TensorProduct.add_tmul, add_sub_add_comm]
      exact add_mem hs ht
    | tmul h x =>
      have hx := CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation A.coordinateRightHom
        (x := x - algebraMap k K (Coalgebra.counit x))
        (by rw [map_sub, Bialgebra.counit_algebraMap, sub_self])
      rw [coordinateRightHom_apply] at hx
      have hmul := I.toIdeal.mul_mem_left (A.coordinateAlgEquiv.symm (h ⊗ₜ 1))
        (HopfIdeal.mem_toIdeal.mpr hx)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TensorProduct.tmul_sub, map_sub, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul] at hmul
      rwa [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul, AlgHom.id_apply,
        Bialgebra.counitAlgHom_apply]
  refine le_antisymm (fun c hc ↦ ?_) ?_
  · rw [HopfIdeal.mem_kerOfSurjective, coordinateInl_apply] at hc
    have h := key (A.coordinateAlgEquiv c)
    rwa [hc, TensorProduct.zero_tmul, map_zero, sub_zero, AlgEquiv.symm_apply_apply,
      HopfIdeal.mem_toIdeal] at h
  · rw [CommHopfAlgCat.kernelHopfIdeal_def, HopfIdeal.map_le_iff]
    intro x hx
    rw [HopfIdeal.mem_augmentation] at hx
    rw [HopfIdeal.mem_kerOfSurjective, coordinateInl_coordinateRightHom, hx,
      map_zero]

/-- On coordinate algebras, the projection to the acting factor is injective. -/
theorem coordinateRightHom_injective : Function.Injective A.coordinateRightHom.hom :=
  Function.LeftInverse.injective A.coordinateInr_coordinateRightHom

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

-- Not a `simp` lemma: `simp` rewrites the carrier of `coordinateHopfAlgebra` to a tensor product.
/-- The morphism `O(Q) → O(L/N)` sends `x` to `1 ⊗ x`. -/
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

-- Not a `simp` lemma, for the same reason as `coe_coordinateRightHomInducedTrivial_apply`.
/-- The isomorphism of algebras is the morphism of comodules `coordinateRightHomInducedTrivial`. -/
theorem coe_coordinateRightHomInducedTrivialEquiv_apply (x : K) :
    (A.coordinateRightHomInducedTrivialEquiv x : k ⊗[k] A.coordinateHopfAlgebra) =
      A.coordinateRightHomInducedTrivial x :=
  (Comodule.coe_pullbackEquivInducedTrivial_apply _ _ x).trans
    (A.coe_coordinateRightHomInducedTrivial_apply x).symm

end

end TauCeti.GrpObj.Action
