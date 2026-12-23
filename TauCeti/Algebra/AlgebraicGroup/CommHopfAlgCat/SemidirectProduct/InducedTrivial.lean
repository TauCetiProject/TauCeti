/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial.Subalgebra
import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# Induction from the normal factor of a semidirect product

Let `L = N ⋊ Q` be a semidirect product of affine group schemes over a commutative ring. The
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

attribute [local instance] Comodule.cofree

variable {k : Type u} [CommRing k]
variable {H K : _root_.CommHopfAlgCat.{u} k}
variable (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))

private theorem coordinateInl_comp_coordinateRightHom :
    (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H).toLinearMap ∘ₗ
        (A.coordinateRightHom.hom : K →ₐ[k] A.coordinateHopfAlgebra).toLinearMap =
      Algebra.linearMap k H ∘ₗ Coalgebra.counit :=
  LinearMap.ext A.coordinateInl_coordinateRightHom

variable [Module.Flat k A.coordinateHopfAlgebra]

/-- The tensor `1 ⊗ c` lies in the comodule induced from the trivial comodule of the normal factor
exactly when the function `c` is pulled back from the acting factor. -/
theorem one_tmul_mem_inducedTrivial_coordinateInl_iff {c : A.coordinateHopfAlgebra} :
    (1 : k) ⊗ₜ[k] c ∈ Comodule.inducedTrivial A.coordinateInl.hom ↔
      c ∈ Set.range A.coordinateRightHom.hom := by
  rw [Comodule.one_tmul_mem_inducedTrivial_iff]
  constructor
  · intro h
    refine ⟨A.coordinateInr.hom c, ?_⟩
    have h' := congrArg (LinearMap.lTensor H
      (A.coordinateInr.hom : A.coordinateHopfAlgebra →ₐ[k] K).toLinearMap) h
    rw [LinearMap.lTensor_tmul, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor] at h'
    rw [coordinateRightHom_apply]
    apply A.coordinateAlgEquiv.injective
    rw [AlgEquiv.apply_symm_apply, ← A.map_coordinateInl_coordinateInr_comul c]
    exact h'.symm
  · rintro ⟨x, rfl⟩
    rw [← CoalgHomClass.map_comp_comul_apply A.coordinateRightHom.hom x]
    change (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H).toLinearMap.rTensor _
      (TensorProduct.map (A.coordinateRightHom.hom : K →ₐ[k] A.coordinateHopfAlgebra).toLinearMap
        (A.coordinateRightHom.hom : K →ₐ[k] A.coordinateHopfAlgebra).toLinearMap
        (Coalgebra.comul x)) = 1 ⊗ₜ[k] A.coordinateRightHom.hom x
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, A.coordinateInl_comp_coordinateRightHom,
      ← LinearMap.map_comp_rTensor,
      LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, TensorProduct.map_tmul]
    simp

/-- The morphism from the regular comodule of the acting factor, viewed as a comodule of the
semidirect product along the projection, to the comodule induced from the trivial comodule of the
normal factor. It sends `x` to `1 ⊗ x`, with `x` pulled back to the semidirect product. -/
def coordinateRightHomInducedTrivial :
    letI := Comodule.Corestrict (R := k) (M := K) A.coordinateRightHom.hom.toCoalgHom
    Comodule.Hom k A.coordinateHopfAlgebra K (Comodule.inducedTrivial A.coordinateInl.hom) :=
  letI : Comodule k H k := Comodule.trivial
  letI := Comodule.Corestrict (R := k) (M := K) A.coordinateRightHom.hom.toCoalgHom
  letI := Comodule.Corestrict (R := k) (M := K) A.coordinateInl.hom.toCoalgHom
  Comodule.inducedLift A.coordinateInl.hom.toCoalgHom
    { toLinearMap := Coalgebra.counit
      map_coact := LinearMap.ext fun x ↦ by
        change TensorProduct.map Coalgebra.counit LinearMap.id
          ((A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H).toLinearMap.lTensor K
            ((A.coordinateRightHom.hom : K →ₐ[k] A.coordinateHopfAlgebra).toLinearMap.lTensor K
              (Coalgebra.comul x))) = Coalgebra.counit (R := k) x ⊗ₜ[k] 1
        rw [← LinearMap.lTensor_comp_apply, A.coordinateInl_comp_coordinateRightHom,
          LinearMap.lTensor_comp_apply, Coalgebra.lTensor_counit_comul]
        simp }

-- Not a `simp` lemma: `simp` rewrites the carrier of `coordinateHopfAlgebra` to a tensor product.
/-- The morphism `O(Q) → O(L/N)` sends `x` to `1 ⊗ x`. -/
theorem coe_coordinateRightHomInducedTrivial_apply (x : K) :
    (A.coordinateRightHomInducedTrivial x : k ⊗[k] A.coordinateHopfAlgebra) =
      1 ⊗ₜ[k] A.coordinateRightHom.hom x := by
  let : Comodule k H k := Comodule.trivial
  let := Comodule.Corestrict (R := k) (M := K) A.coordinateRightHom.hom.toCoalgHom
  let := Comodule.Corestrict (R := k) (M := K) A.coordinateInl.hom.toCoalgHom
  refine (Comodule.coe_inducedLift_apply ..).trans ?_
  change TensorProduct.map Coalgebra.counit LinearMap.id
    ((A.coordinateRightHom.hom : K →ₐ[k] A.coordinateHopfAlgebra).toLinearMap.lTensor K
      (Coalgebra.comul x)) = _
  rw [← LinearMap.rTensor_def, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    LinearMap.lTensor_tmul]
  rfl

/-- **Induction from the normal factor.** The comodule induced from the trivial comodule of the
normal factor of a semidirect product is the regular comodule of the acting factor. -/
theorem coordinateRightHomInducedTrivial_bijective :
    Function.Bijective A.coordinateRightHomInducedTrivial := by
  refine ⟨fun x y h ↦ ?_, fun t ↦ ?_⟩
  · have h' := congrArg (fun t ↦ TensorProduct.lid k _ (Subtype.val t)) h
    simp only [coe_coordinateRightHomInducedTrivial_apply, TensorProduct.lid_tmul, one_smul] at h'
    simpa only [coordinateInr_coordinateRightHom] using congrArg A.coordinateInr.hom h'
  · obtain ⟨c, hc⟩ : ∃ c, (t : k ⊗[k] A.coordinateHopfAlgebra) = 1 ⊗ₜ[k] c :=
      ⟨TensorProduct.lid k _ t,
        by rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]⟩
    obtain ⟨x, hx⟩ :=
      A.one_tmul_mem_inducedTrivial_coordinateInl_iff.mp (hc ▸ t.property)
    exact ⟨x, Subtype.ext (by rw [coe_coordinateRightHomInducedTrivial_apply, hx, hc])⟩

/-- **Functions on the quotient by the normal factor.** The pullback of functions along the
projection is an isomorphism of algebras from the coordinate algebra of the acting factor to the
algebra of the comodule induced from the trivial comodule of the normal factor. -/
def coordinateRightHomInducedTrivialEquiv :
    K ≃ₐ[k] Comodule.inducedTrivialSubalgebra A.coordinateInl.hom :=
  AlgHom.equivOfRangeEq
    ((Algebra.TensorProduct.includeRight :
      A.coordinateHopfAlgebra →ₐ[k] k ⊗[k] A.coordinateHopfAlgebra).comp
        (A.coordinateRightHom.hom : K →ₐ[k] A.coordinateHopfAlgebra))
    (fun x y h ↦ A.coordinateRightHomInducedTrivial_bijective.1 <| Subtype.ext <|
      (A.coe_coordinateRightHomInducedTrivial_apply x).trans
        (h.trans (A.coe_coordinateRightHomInducedTrivial_apply y).symm))
    (by
      ext t
      rw [AlgHom.mem_range, Comodule.mem_inducedTrivialSubalgebra]
      constructor
      · rintro ⟨x, rfl⟩
        have hx := (A.coordinateRightHomInducedTrivial x).property
        rw [coe_coordinateRightHomInducedTrivial_apply] at hx
        exact hx
      · intro ht
        obtain ⟨x, hx⟩ := A.coordinateRightHomInducedTrivial_bijective.2 ⟨t, ht⟩
        exact ⟨x, (A.coe_coordinateRightHomInducedTrivial_apply x).symm.trans
          (congrArg Subtype.val hx)⟩)

-- Not a `simp` lemma, for the same reason as `coe_coordinateRightHomInducedTrivial_apply`.
/-- The isomorphism of algebras is the morphism of comodules `coordinateRightHomInducedTrivial`. -/
theorem coe_coordinateRightHomInducedTrivialEquiv_apply (x : K) :
    (A.coordinateRightHomInducedTrivialEquiv x : k ⊗[k] A.coordinateHopfAlgebra) =
      A.coordinateRightHomInducedTrivial x := by
  rw [coe_coordinateRightHomInducedTrivial_apply, coordinateRightHomInducedTrivialEquiv]
  exact AlgHom.coe_equivOfRangeEq_apply _ _ _ x

end

end TauCeti.GrpObj.Action
