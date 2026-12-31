/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.ExternalTensor
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# External tensor products of finite comodules

The external tensor product is a bifunctor from finite `B`-comodules and finite `C`-comodules
to finite `B ⊗[R] C`-comodules. Composing it with corestriction along a coalgebra map
`f : B ⊗[R] C →ₗc[R] D` gives `D`-coactions on the tensor products of the underlying modules,
natural in both comodule maps. The coaction is characterized by
`TauCeti.Comodule.externalTensor_coact`, `of_coact`, and the `corestrict_obj_coact` formula from
`TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic`; the underlying maps are ordinary
tensor products.

If the matrix coefficients of two families of comodules span `B` and `C`, those of the external
tensor products of their members span `B ⊗[R] C`
(`TauCeti.FGComoduleCat.iSup_matrixCoefficientSubmodule_externalTensor`).

Corestricting an external tensor product along a tensor product `f ⊗ g` of coalgebra maps is
corestricting its two factors (`CoalgHom.corestrictExternalTensorIso`).

This construction needs neither multiplication on the coalgebras nor a field assumption.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w x

variable (R : Type u) [CommSemiring R]
variable (B : Type v) (C : Type w)
variable [AddCommMonoid B] [Module R B] [Coalgebra R B]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]

attribute [local instance] Comodule.externalTensor

/-- The external tensor product of finite comodules over two coefficient coalgebras. -/
noncomputable abbrev externalTensor
    (M : FGComoduleCat.{u, v, x} R B) (N : FGComoduleCat.{u, w, x} R C) :
    FGComoduleCat.{u, max v w, x} R (B ⊗[R] C) :=
  of (R := R) (C := B ⊗[R] C) (M ⊗[R] N)

variable {R B C}

/-- The carrier of the external tensor product is the ordinary tensor-product module. -/
@[simp]
theorem externalTensor_coe
    (M : FGComoduleCat.{u, v, x} R B) (N : FGComoduleCat.{u, w, x} R C) :
    (externalTensor R B C M N : Type x) = M ⊗[R] N :=
  (rfl)

variable {M M' M'' : FGComoduleCat.{u, v, x} R B}
variable {N N' N'' : FGComoduleCat.{u, w, x} R C}

/-- The external tensor product of two finite-comodule morphisms. -/
noncomputable abbrev externalTensorMap (f : M ⟶ M') (g : N ⟶ N') :
    externalTensor R B C M N ⟶ externalTensor R B C M' N' :=
  ofHom (Comodule.Hom.externalTensorMap f.hom g.hom)

/-- The external tensor product of morphisms acts componentwise on simple tensors. -/
@[simp]
theorem externalTensorMap_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    externalTensorMap f g (m ⊗ₜ[R] n) = f m ⊗ₜ[R] g n := by
  rw [ofHom_apply]
  rw [Comodule.Hom.externalTensorMap_apply, TensorProduct.map_tmul]
  simp only [hom_toLinearMap_apply]

/-- The external tensor product preserves identities. -/
@[simp]
theorem externalTensorMap_id (M : FGComoduleCat.{u, v, x} R B)
    (N : FGComoduleCat.{u, w, x} R C) :
    externalTensorMap (𝟙 M) (𝟙 N) = 𝟙 (externalTensor R B C M N) := by
  apply hom_ext_toLinearMap
  simp

/-- The external tensor product preserves composition in both variables. -/
@[simp]
theorem externalTensorMap_comp (f : M ⟶ M') (f' : M' ⟶ M'')
    (g : N ⟶ N') (g' : N' ⟶ N'') :
    externalTensorMap (f ≫ f') (g ≫ g') = externalTensorMap f g ≫ externalTensorMap f' g' := by
  apply hom_ext_toLinearMap
  simp [TensorProduct.map_comp]

variable (R B C)

/-- External tensor product as a bifunctor on finite comodules.

For a coalgebra map `f : B ⊗[R] C →ₗc[R] D`, composing with `corestrict f` gives natural
`D`-coactions on every tensor product of a finite `B`-comodule and a finite `C`-comodule. -/
@[expose]
noncomputable def externalTensorBifunctor :
    FGComoduleCat.{u, v, x} R B × FGComoduleCat.{u, w, x} R C ⥤
      FGComoduleCat.{u, max v w, x} R (B ⊗[R] C) where
  obj P := externalTensor R B C P.1 P.2
  map fg := externalTensorMap fg.1 fg.2
  map_id P := externalTensorMap_id P.1 P.2
  map_comp f g := externalTensorMap_comp f.1 g.1 f.2 g.2

/-- The object part of the external tensor bifunctor. -/
@[simp]
theorem externalTensorBifunctor_obj
    (P : FGComoduleCat.{u, v, x} R B × FGComoduleCat.{u, w, x} R C) :
    (externalTensorBifunctor R B C).obj P = externalTensor R B C P.1 P.2 :=
  (rfl)

/-- The map part of the external tensor bifunctor. -/
@[simp]
theorem externalTensorBifunctor_map
    {P Q : FGComoduleCat.{u, v, x} R B × FGComoduleCat.{u, w, x} R C} (fg : P ⟶ Q) :
    (externalTensorBifunctor R B C).map fg = externalTensorMap fg.1 fg.2 :=
  (rfl)

variable {R B C}

/-- If the matrix coefficients of the members of a family `F` span `B`, and those of a family `G`
span `C`, then the matrix coefficients of the external tensor products `F i ⊠ G j` span
`B ⊗[R] C`. -/
theorem iSup_matrixCoefficientSubmodule_externalTensor {ι κ : Type*}
    {F : ι → FGComoduleCat.{u, v, x} R B} {G : κ → FGComoduleCat.{u, w, x} R C}
    (hF : ⨆ i, Comodule.matrixCoefficientSubmodule (R := R) (C := B) (M := F i) = ⊤)
    (hG : ⨆ j, Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := G j) = ⊤) :
    ⨆ p : ι × κ, Comodule.matrixCoefficientSubmodule (R := R) (C := B ⊗[R] C)
      (M := externalTensor R B C (F p.1) (G p.2)) = ⊤ := by
  rw [eq_top_iff, iSup_prod, ← TensorProduct.map₂_mk_top_top_eq_top, ← hF, ← hG,
    Submodule.map₂_iSup_left]
  refine iSup_mono fun i ↦ ?_
  rw [Submodule.map₂_iSup_right]
  exact iSup_mono fun j ↦ Comodule.map₂_matrixCoefficientSubmodule_le_externalTensor

end TauCeti.FGComoduleCat

namespace CoalgHom

open TauCeti TauCeti.FGComoduleCat

universe u v₁ v₂ w₁ w₂ x

variable {R : Type u} [CommSemiring R]
  {B : Type v₁} {C : Type v₂} {B' : Type w₁} {C' : Type w₂}
  [AddCommMonoid B] [Module R B] [Coalgebra R B] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid B'] [Module R B'] [Coalgebra R B'] [AddCommMonoid C'] [Module R C']
  [Coalgebra R C']
  (f : B →ₗc[R] B') (g : C →ₗc[R] C')
  (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C)

attribute [local instance] Comodule.externalTensor

/-- Corestricting an external tensor product along `f ⊗ g` is corestricting its two factors along
`f` and along `g`. The isomorphism is the identity of the tensor-product module. -/
noncomputable def corestrictExternalTensorIso :
    (corestrict (Coalgebra.TensorProduct.map f g)).obj (externalTensor R B C M N) ≅
      externalTensor R B' C' ((corestrict f).obj M) ((corestrict g).obj N) :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) <| by
    -- Both comodules have carrier `M ⊗[R] N` by definition, and their comodule structures are the
    -- two sides of `Comodule.externalTensor_corestrict`.
    exact TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := B' ⊗[R] C') (M := M ⊗[R] N)
      (congrArg (fun ρ : Comodule R (B' ⊗[R] C') (M ⊗[R] N) ↦ ρ.coact)
        (Comodule.externalTensor_corestrict (M := M) (N := N) f g)).symm

/-- The comparison `corestrictExternalTensorIso` is the identity on the underlying module. -/
@[simp]
theorem corestrictExternalTensorIso_hom_toLinearMap :
    (f.corestrictExternalTensorIso g M N).hom.hom.toLinearMap = LinearMap.id :=
  (isoOfLinearEquiv_hom_toLinearMap _ _).trans LinearEquiv.refl_toLinearMap

/-- The inverse of `corestrictExternalTensorIso` is the identity on the underlying module. -/
@[simp]
theorem corestrictExternalTensorIso_inv_toLinearMap :
    (f.corestrictExternalTensorIso g M N).inv.hom.toLinearMap = LinearMap.id :=
  (isoOfLinearEquiv_inv_toLinearMap _ _).trans <|
    (congrArg _ LinearEquiv.refl_symm).trans LinearEquiv.refl_toLinearMap

/-- The comparison `corestrictExternalTensorIso` fixes every element. -/
@[simp↓]
theorem corestrictExternalTensorIso_hom_apply (x : M ⊗[R] N) :
    (f.corestrictExternalTensorIso g M N).hom x = x :=
  LinearMap.congr_fun (f.corestrictExternalTensorIso_hom_toLinearMap g M N) x

/-- The inverse of `corestrictExternalTensorIso` fixes every element. -/
@[simp↓]
theorem corestrictExternalTensorIso_inv_apply (x : M ⊗[R] N) :
    (f.corestrictExternalTensorIso g M N).inv x = x :=
  LinearMap.congr_fun (f.corestrictExternalTensorIso_inv_toLinearMap g M N) x

variable {M N}

/-- The comparison `corestrictExternalTensorIso` is natural in both comodules. -/
@[reassoc]
theorem corestrictExternalTensorIso_hom_naturality {M' : FGComoduleCat.{u, v₁, x} R B}
    {N' : FGComoduleCat.{u, v₂, x} R C} (a : M ⟶ M') (b : N ⟶ N') :
    (corestrict (Coalgebra.TensorProduct.map f g)).map (externalTensorMap a b) ≫
        (f.corestrictExternalTensorIso g M' N').hom =
      (f.corestrictExternalTensorIso g M N).hom ≫
        externalTensorMap ((corestrict f).map a) ((corestrict g).map b) := by
  apply hom_ext_toLinearMap
  refine (toLinearMap_comp _ _).trans (.trans ?_ (toLinearMap_comp _ _).symm)
  rw [corestrictExternalTensorIso_hom_toLinearMap, corestrictExternalTensorIso_hom_toLinearMap,
    corestrict_map_toLinearMap]
  -- All carriers are `M ⊗[R] N` or `M' ⊗[R] N'` by definition, and corestriction preserves linear
  -- maps, so both composites are `a ⊗ b` composed with an identity.
  exact (congrArg (LinearMap.id ∘ₗ ·)
    (Comodule.Hom.externalTensorMap_toLinearMap a.hom b.hom)).trans <|
      (congrArg (· ∘ₗ LinearMap.id) (Comodule.Hom.externalTensorMap_toLinearMap
        ((corestrict f).map a).hom ((corestrict g).map b).hom)).symm

end CoalgHom
