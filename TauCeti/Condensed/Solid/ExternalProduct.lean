/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Solid.LocallyConstantDual
public import TauCeti.Topology.LocallyConstant.Kunneth

/-!
# The external product on duals of locally constant functions

Let `S` and `T` be profinite sets and `R` a commutative ring. A section over `X` of
`(locallyConstantDual R).obj S` is an `R`-linear map `LocallyConstant S R → LocallyConstant X R`,
that is, a family over `X` of `R`-valued measures on `S`. This file constructs the product of a
family of measures on `S` and a family of measures on `T`, over the same space `X`. It is a family
of measures on `S × T`, and its value at `(s, t) ↦ a s * b t` is the product of the two values.

The product is bilinear and natural in `X`, so it is a morphism
`((locallyConstantDual R).obj S).obj ⊗ ((locallyConstantDual R).obj T).obj ⟶
  ((locallyConstantDual R).obj (Profinite.of (S × T))).obj`
from the tensor product of presheaves of modules. The target is a sheaf, so this is the same
datum as a morphism out of the sheafified tensor product. By
`TauCeti.profiniteSolidIsoLocallyConstantDual` it compares the tensor product of `R[S]^solid` and
`R[T]^solid` with `R[S × T]^solid`.

## Main definitions and results

* `TauCeti.locallyConstantDualExternalProduct`: the external product.
* `TauCeti.locallyConstantDualExternalProduct_app_tmul_apply`: its value on a product of two
  locally constant functions.
* `TauCeti.locallyConstantDualSections_prod_ext`: a section of the dual on `S × T` is determined by
  its values on these products.
* `TauCeti.locallyConstantDualExternalProduct_naturality`: naturality in `S` and `T`.
* `TauCeti.braiding_hom_comp_locallyConstantDualExternalProduct`: compatibility with the exchange
  of the two factors.

## References

* D. Clausen, P. Scholze, *Lectures on condensed mathematics*, Corollary 5.5, Proposition 6.3 and
  Example 6.4.
* Mathlib's `AbstractMeasure.prodMk'`, `AbstractMeasure.prodMk'_prod_apply` and
  `AbstractMeasure.prodMk_eq_prodMk'` (`Mathlib.NumberTheory.Padics.Measure.Basic`, by D. Loeffler),
  the analogous product and Fubini theorem for measures on continuous functions. Here the test
  functions are locally constant, the measures vary in families, and the Künneth isomorphism
  `TauCeti.locallyConstantTensorAlgEquiv` replaces the density of tensors.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct

noncomputable section

namespace TauCeti

variable (R : Type (u + 1)) [CommRing R]

/-- A section of the dual on a product is determined by its values on the functions
`(s, t) ↦ a s * b t`. -/
theorem locallyConstantDualSections_prod_ext {S T : Profinite.{u}} {X : CompHaus.{u}ᵒᵖ}
    {L M : ((locallyConstantDual R).obj (Profinite.of (S × T))).obj.obj X}
    (h : ∀ (a : LocallyConstant S R) (b : LocallyConstant T R),
      locallyConstantDualSectionsEquiv R (Profinite.of (S × T)) X L
          (locallyConstantTensorAlgEquiv R S T (a ⊗ₜ[R] b)) =
        locallyConstantDualSectionsEquiv R (Profinite.of (S × T)) X M
          (locallyConstantTensorAlgEquiv R S T (a ⊗ₜ[R] b))) : L = M := by
  have hsurj : Function.Surjective (locallyConstantTensorAlgEquiv R S T).toLinearMap :=
    (locallyConstantTensorAlgEquiv R S T).surjective
  exact (locallyConstantDualSectionsEquiv R _ X).injective <|
    (LinearMap.cancel_right hsurj).mp (TensorProduct.ext' h)

/-- The external product on sections over `X`: `L ⊗ M` goes to the linear map that applies the
inverse of the Künneth isomorphism, then `L ⊗ M`, and then multiplies the two values in
`LocallyConstant X R`. -/
private def externalProductApp (S T : Profinite.{u}) (X : CompHaus.{u}ᵒᵖ) :
    ((locallyConstantDual R).obj S).obj.obj X ⊗ ((locallyConstantDual R).obj T).obj.obj X ⟶
      ((locallyConstantDual R).obj (Profinite.of (S × T))).obj.obj X :=
  ModuleCat.ofHom <|
    (locallyConstantDualSectionsEquiv R (Profinite.of (S × T)) X).symm.toLinearMap ∘ₗ
      LinearMap.lcomp R _ (locallyConstantTensorAlgEquiv R S T).symm.toLinearMap ∘ₗ
      LinearMap.compRight R (LinearMap.mul' R (LocallyConstant X.unop R)) ∘ₗ
      TensorProduct.map₂ (locallyConstantDualSectionsEquiv R S X).toLinearMap
        (locallyConstantDualSectionsEquiv R T X).toLinearMap

/-- On sections over `X`, the external product of `L` and `M` has the value `L a * M b` at
`(s, t) ↦ a s * b t`. -/
private lemma externalProductApp_tmul {S T : Profinite.{u}} (X : CompHaus.{u}ᵒᵖ)
    (L : ((locallyConstantDual R).obj S).obj.obj X) (M : ((locallyConstantDual R).obj T).obj.obj X)
    (a : LocallyConstant S R) (b : LocallyConstant T R) :
    locallyConstantDualSectionsEquiv R (Profinite.of (S × T)) X
        (externalProductApp R S T X (L ⊗ₜ[R] M))
        (locallyConstantTensorAlgEquiv R S T (a ⊗ₜ[R] b)) =
      locallyConstantDualSectionsEquiv R S X L a * locallyConstantDualSectionsEquiv R T X M b := by
  simp only [externalProductApp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.lcomp_apply,
    LinearMap.compRight_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
  rw [TensorProduct.map₂_apply_tmul]
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The **external product** of families of measures. On sections over `X`, it sends
`L : LocallyConstant S R → LocallyConstant X R` and `M : LocallyConstant T R → LocallyConstant X R`
to the linear map `LocallyConstant (S × T) R → LocallyConstant X R` with value `L a * M b` at
`(s, t) ↦ a s * b t`. Naturality of this morphism of presheaves is naturality in the parameter
space `X`. -/
def locallyConstantDualExternalProduct (S T : Profinite.{u}) :
    ((locallyConstantDual R).obj S).obj ⊗ ((locallyConstantDual R).obj T).obj ⟶
      ((locallyConstantDual R).obj (Profinite.of (S × T))).obj where
  app X := externalProductApp R S T X
  naturality X Y g := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun L M ↦ ?_
    simp only [CategoryTheory.comp_apply, Monoidal.tensorObj_map]
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    refine locallyConstantDualSections_prod_ext R fun a b ↦ ?_
    rw [locallyConstantDual_obj_obj_map_apply, LinearMap.comp_apply, externalProductApp_tmul,
      externalProductApp_tmul]
    ext x
    simp

/-- The external product of two families of measures sends `(s, t) ↦ a s * b t` to the product of
the values at `a` and at `b`. By `TauCeti.locallyConstantDualSections_prod_ext`
these values determine the external product. -/
-- `simp↓`: the lemma must fire before `simp` replaces the underlying type of `Profinite.of (S × T)`
-- by `S × T`.
@[simp↓]
theorem locallyConstantDualExternalProduct_app_tmul_apply {S T : Profinite.{u}}
    (X : CompHaus.{u}ᵒᵖ) (L : ((locallyConstantDual R).obj S).obj.obj X)
    (M : ((locallyConstantDual R).obj T).obj.obj X)
    (a : LocallyConstant S R) (b : LocallyConstant T R) :
    locallyConstantDualSectionsEquiv R (Profinite.of (S × T)) X
        ((locallyConstantDualExternalProduct R S T).app X (L ⊗ₜ[R] M))
        (locallyConstantTensorAlgEquiv R S T (a ⊗ₜ[R] b)) =
      locallyConstantDualSectionsEquiv R S X L a * locallyConstantDualSectionsEquiv R T X M b :=
  externalProductApp_tmul R X L M a b

/-- The external product is natural in the two profinite sets: pushing forward along `f` and `g`
and then multiplying is multiplying and then pushing forward along `f × g`. -/
-- Not `@[simp]`: neither side is simpler than the other.
@[reassoc]
theorem locallyConstantDualExternalProduct_naturality {S S' T T' : Profinite.{u}}
    (f : S ⟶ S') (g : T ⟶ T') :
    (((locallyConstantDual R).map f).hom ⊗ₘ ((locallyConstantDual R).map g).hom) ≫
        locallyConstantDualExternalProduct R S' T' =
      locallyConstantDualExternalProduct R S T ≫
        ((locallyConstantDual R).map
          (CompHausLike.ofHom _ (f.hom.hom.prodMap g.hom.hom) :
            Profinite.of (S × T) ⟶ Profinite.of (S' × T'))).hom := by
  ext X : 2
  simp only [NatTrans.comp_app, Monoidal.tensorHom_app]
  refine ModuleCat.MonoidalCategory.tensor_ext fun L M ↦ ?_
  simp only [CategoryTheory.comp_apply]
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  refine locallyConstantDualSections_prod_ext R fun a b ↦ ?_
  -- The Künneth lemma is about `LocallyConstant.comap` on the bare product. Here `trans` unfolds,
  -- by definition, `LocallyConstant.comapₗ` to `comap`, `(CompHausLike.ofHom _ φ).hom.hom` to `φ`,
  -- and the carriers of `Profinite.of (S × T)` and `Profinite.of (S' × T')` to the bare products.
  -- `simp only` does not reduce the `ofHom` term at these carriers.
  have h : LocallyConstant.comapₗ R (CompHausLike.ofHom _ (f.hom.hom.prodMap g.hom.hom) :
        Profinite.of (S × T) ⟶ Profinite.of (S' × T')).hom.hom
      (locallyConstantTensorAlgEquiv R S' T' (a ⊗ₜ[R] b)) =
      locallyConstantTensorAlgEquiv R S T
        (LocallyConstant.comapₗ R f.hom.hom a ⊗ₜ[R] LocallyConstant.comapₗ R g.hom.hom b) :=
    (f.hom.hom.comap_prodMap_locallyConstantTensorAlgEquiv g.hom.hom (a ⊗ₜ[R] b)).trans <| by
      simp only [TensorProduct.map_tmul]
  rw [locallyConstantDual_map_hom_app_apply, LinearMap.comp_apply, h,
    locallyConstantDualExternalProduct_app_tmul_apply,
    locallyConstantDualExternalProduct_app_tmul_apply]
  simp only [locallyConstantDual_map_hom_app_apply, LinearMap.comp_apply]

/-- The external product is commutative: exchanging the two families agrees with pushing forward
along the exchange `S × T ⟶ T × S`. For measures this is the interchange of two integrals. -/
-- Not `@[simp]`: neither side is simpler than the other.
@[reassoc]
theorem braiding_hom_comp_locallyConstantDualExternalProduct (S T : Profinite.{u}) :
    (β_ ((locallyConstantDual R).obj S).obj ((locallyConstantDual R).obj T).obj).hom ≫
        locallyConstantDualExternalProduct R T S =
      locallyConstantDualExternalProduct R S T ≫
        ((locallyConstantDual R).map
          (CompHausLike.ofHom _ ContinuousMap.prodSwap :
            Profinite.of (S × T) ⟶ Profinite.of (T × S))).hom := by
  ext X : 2
  simp only [NatTrans.comp_app]
  refine ModuleCat.MonoidalCategory.tensor_ext fun L M ↦ ?_
  -- The presheaf category is a functor category, so its braiding is computed objectwise:
  -- this holds by the definition of `CategoryTheory.Monoidal.functorCategoryBraided`.
  have hcomp :
      (β_ ((locallyConstantDual R).obj S).obj ((locallyConstantDual R).obj T).obj).hom.app X =
        (β_ (((locallyConstantDual R).obj S).obj.obj X)
          (((locallyConstantDual R).obj T).obj.obj X)).hom := rfl
  have hβ : (β_ ((locallyConstantDual R).obj S).obj ((locallyConstantDual R).obj T).obj).hom.app X
      (L ⊗ₜ[R] M) = M ⊗ₜ[R] L := by
    rw [hcomp]
    exact ModuleCat.MonoidalCategory.braiding_hom_apply L M
  simp only [CategoryTheory.comp_apply, hβ]
  refine locallyConstantDualSections_prod_ext R fun a b ↦ ?_
  -- As in `locallyConstantDualExternalProduct_naturality`, `trans` unfolds by definition
  -- `LocallyConstant.comapₗ` to `comap`, `(CompHausLike.ofHom _ φ).hom.hom` to `φ`, and the
  -- carriers of `Profinite.of (S × T)` and `Profinite.of (T × S)` to the bare products.
  have h : LocallyConstant.comapₗ R (CompHausLike.ofHom _ ContinuousMap.prodSwap :
        Profinite.of (S × T) ⟶ Profinite.of (T × S)).hom.hom
      (locallyConstantTensorAlgEquiv R T S (a ⊗ₜ[R] b)) =
      locallyConstantTensorAlgEquiv R S T (b ⊗ₜ[R] a) :=
    (a ⊗ₜ[R] b).comap_swap_locallyConstantTensorAlgEquiv.trans <| by
      simp only [TensorProduct.comm_tmul]
  rw [locallyConstantDualExternalProduct_app_tmul_apply, locallyConstantDual_map_hom_app_apply,
    LinearMap.comp_apply, h, locallyConstantDualExternalProduct_app_tmul_apply]
  exact mul_comm _ _

end TauCeti
