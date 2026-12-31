/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.Bialgebra.Tensor.Product
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The cotangent space of a product

The cotangent space at the identity of a product `G₁ × G₂` of affine monoids is the product of the
cotangent spaces of `G₁` and `G₂`. This holds over every commutative ring, without finiteness
assumptions. Hence finiteness and projectivity of the cotangent space pass to products, also to
those of a finite family, and the differentials of the two projections are jointly bijective on
tangent spaces, written as duals of cotangent spaces.
For tangent spaces as spaces of derivations see `Derivation.tensorProductLieEquiv`.

## Main declarations

* `TauCeti.Bialgebra.cotangentSpaceTensorProductEquiv`: the cotangent space of a product is the
  product of the cotangent spaces.
* `TauCeti.Bialgebra.finite_cotangentSpace_tensorProduct` and
  `TauCeti.Bialgebra.projective_cotangentSpace_tensorProduct`: finiteness and projectivity of the
  cotangent space pass to products.
* `TauCeti.Bialgebra.finite_cotangentSpace_iteratedTensorProduct` and
  `TauCeti.Bialgebra.projective_cotangentSpace_iteratedTensorProduct`: the same for the product of a
  finite family.
* `Derivation.dualCotangentMap_includeLeft_prod_includeRight_bijective`: the differentials of the
  two projections are jointly bijective.
-/

public section

open TensorProduct

variable {R H₁ H₂ : Type*} [CommRing R] [CommRing H₁] [CommRing H₂]
variable [Bialgebra R H₁] [Bialgebra R H₂]

namespace TauCeti.Bialgebra

/-- **The cotangent space of a product** is the product of the cotangent spaces. The components are
the pullbacks along the inclusions of the two factors `Gᵢ → G₁ × G₂`, and the inverse adds the
pullbacks along the two projections. -/
noncomputable def cotangentSpaceTensorProductEquiv :
    CotangentSpace R (H₁ ⊗[R] H₂) ≃ₗ[R] CotangentSpace R H₁ × CotangentSpace R H₂ :=
  .ofLinearMap
    ((cotangentSpaceMap TensorProduct.projectLeft).prod
      (cotangentSpaceMap TensorProduct.projectRight))
    ((cotangentSpaceMap TensorProduct.includeLeft).coprod
      (cotangentSpaceMap TensorProduct.includeRight))
    (by
      refine LinearMap.ext fun ⟨u, v⟩ ↦ ?_
      obtain ⟨a, rfl⟩ := cotangentMap_surjective R H₁ u
      obtain ⟨b, rfl⟩ := cotangentMap_surjective R H₂ v
      simp)
    (by
      refine LinearMap.ext fun z ↦ ?_
      obtain ⟨a, rfl⟩ := cotangentMap_surjective R (H₁ ⊗[R] H₂) z
      induction a with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | tmul x y =>
        have h := cotangentMap_mul R (H₁ ⊗[R] H₂) (x ⊗ₜ 1) (1 ⊗ₜ y)
        simpa [add_comm] using h.symm)

/-- The components of `cotangentSpaceTensorProductEquiv` are the pullbacks along the inclusions of
the two factors. -/
-- This and the next lemma are not simp lemmas, so that `simp` can cancel the equivalence with its
-- inverse.
theorem cotangentSpaceTensorProductEquiv_apply (z : CotangentSpace R (H₁ ⊗[R] H₂)) :
    cotangentSpaceTensorProductEquiv z =
      (cotangentSpaceMap TensorProduct.projectLeft z,
        cotangentSpaceMap TensorProduct.projectRight z) :=
  (rfl)

/-- The inverse of `cotangentSpaceTensorProductEquiv` adds the pullbacks along the two
projections. -/
theorem cotangentSpaceTensorProductEquiv_symm_apply
    (p : CotangentSpace R H₁ × CotangentSpace R H₂) :
    cotangentSpaceTensorProductEquiv.symm p =
      cotangentSpaceMap TensorProduct.includeLeft p.1 +
        cotangentSpaceMap TensorProduct.includeRight p.2 :=
  (rfl)

/-- The cotangent space of a product of two groups with finite cotangent spaces is finite. -/
instance finite_cotangentSpace_tensorProduct [Module.Finite R (CotangentSpace R H₁)]
    [Module.Finite R (CotangentSpace R H₂)] :
    Module.Finite R (CotangentSpace R (H₁ ⊗[R] H₂)) :=
  .equiv cotangentSpaceTensorProductEquiv.symm

/-- The cotangent space of a product of two groups with projective cotangent spaces is
projective. -/
instance projective_cotangentSpace_tensorProduct [Module.Projective R (CotangentSpace R H₁)]
    [Module.Projective R (CotangentSpace R H₂)] :
    Module.Projective R (CotangentSpace R (H₁ ⊗[R] H₂)) :=
  .of_equiv cotangentSpaceTensorProductEquiv.symm

/-- The cotangent space of the trivial group is zero. -/
theorem subsingleton_cotangentSpace_of_surjective_algebraMap
    (h : Function.Surjective (algebraMap R H₁)) : Subsingleton (CotangentSpace R H₁) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R H₁ x
  obtain ⟨r, rfl⟩ := h a
  rw [Algebra.algebraMap_eq_smul_one, map_smul, cotangentMap_one, smul_zero]

section Finite

universe u w

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {H : ι → CommHopfAlgCat.{max u w} R}

private theorem subsingleton_cotangentSpace_of_algEquiv {X : Type*} [CommRing X] [Bialgebra R X]
    (e : X ≃ₐ[R] R) : Subsingleton (CotangentSpace R X) :=
  subsingleton_cotangentSpace_of_surjective_algebraMap fun x ↦
    ⟨e x, e.injective (by rw [e.commutes, Algebra.algebraMap_self_apply])⟩

/-- The cotangent space of a finite product of groups with finite cotangent spaces is finite. -/
instance finite_cotangentSpace_iteratedTensorProduct
    [h : ∀ i, Module.Finite R (CotangentSpace R (H i))] :
    Module.Finite R (CotangentSpace R (CommHopfAlgCat.iteratedTensorProduct.{u, w} R H)) :=
  CommHopfAlgCat.iteratedTensorProduct_induction.{u, w} R H
    (P := fun X ↦ Module.Finite R (CotangentSpace R X))
    (fun _ e ↦ have := subsingleton_cotangentSpace_of_algEquiv e; inferInstance)
    (fun X Y _ _ ↦ finite_cotangentSpace_tensorProduct (H₁ := X) (H₂ := Y)) h

/-- The cotangent space of a finite product of groups with projective cotangent spaces is
projective. -/
instance projective_cotangentSpace_iteratedTensorProduct
    [h : ∀ i, Module.Projective R (CotangentSpace R (H i))] :
    Module.Projective R (CotangentSpace R (CommHopfAlgCat.iteratedTensorProduct.{u, w} R H)) :=
  CommHopfAlgCat.iteratedTensorProduct_induction.{u, w} R H
    (P := fun X ↦ Module.Projective R (CotangentSpace R X))
    (fun _ e ↦ have := subsingleton_cotangentSpace_of_algEquiv e; inferInstance)
    (fun X Y _ _ ↦ projective_cotangentSpace_tensorProduct (H₁ := X) (H₂ := Y)) h

end Finite

end TauCeti.Bialgebra

open TauCeti

/-- The differentials of the two projections of a product are jointly bijective. -/
theorem Derivation.dualCotangentMap_includeLeft_prod_includeRight_bijective :
    Function.Bijective
      ((dualCotangentMap
          (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H₁) (H₂ := H₂))).prod
        (dualCotangentMap
          (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H₁) (H₂ := H₂)))) := by
  let e := (Bialgebra.cotangentSpaceTensorProductEquiv (R := R) (H₁ := H₁)
    (H₂ := H₂)).symm.dualMap.trans (Module.dualProdDualEquivDual R _ _).symm
  have he : (dualCotangentMap
          (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H₁) (H₂ := H₂))).prod
        (dualCotangentMap
          (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H₁) (H₂ := H₂))) =
      e.toLinearMap := by
    refine LinearMap.ext fun φ ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply]
    refine LinearMap.ext fun p ↦ ?_
    simp [dualCotangentMap_eq_dualMap, Bialgebra.cotangentSpaceTensorProductEquiv_symm_apply]
  rw [he]
  exact e.bijective
