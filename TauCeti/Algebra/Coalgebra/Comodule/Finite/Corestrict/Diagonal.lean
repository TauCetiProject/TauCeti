/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.Product
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.External

/-!
# Diagonal fusion of finite comodules

Corestricting the external tensor product along multiplication of the bialgebra gives
the internal tensor product, naturally in both factors. For coordinate Hopf algebras
this is restriction along the diagonal of the affine group, the representation-side
fusion identification used in Hecke data.

More generally, `CoalgHom.pairFusion` is the restriction of an external tensor product along a pair
of homomorphisms to two groups.

See Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VIII.4, pp. 290–291.
-/

public section

open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v x

open CategoryTheory

variable (R : Type u) [CommSemiring R] (H : Type v) [Semiring H] [Bialgebra R H]

attribute [local instance] Comodule.tensor Comodule.externalTensor

/-- Restricting the external tensor product along the diagonal gives the same coaction as the
internal tensor product on the common tensor-product carrier. -/
theorem corestrict_mulCoalgHom_obj_externalTensor_coact
    (M N : FGComoduleCat.{u, v, x} R H) :
    Comodule.coact (R := R) (C := H)
      (M := (corestrict (Bialgebra.mulCoalgHom R H)).obj
        (externalTensor R H H M N)) =
    Comodule.coact (R := R) (C := H) (M := tensor R H M N) := by
  have he : Comodule.coact (R := R) (C := H ⊗[R] H)
      (M := externalTensor R H H M N) =
      Comodule.externalCoact (R := R) (B := H) (C := H) (M := M) (N := N) :=
    (of_coact (R := R) (C := H ⊗[R] H) (M := M ⊗[R] N)).trans
      Comodule.externalTensor_coact
  have hm := Comodule.lTensor_mulCoalgHom_comp_externalCoact
    (R := R) (H := H) (M := M) (N := N)
  rw [corestrict_obj_coact, Comodule.corestrictCoact_eq_lTensor, he, hm, tensor_coact]

/-- Restriction of an external tensor product along the diagonal, identified with the tensor
product of two finite comodules by the identity of their tensor-product module. -/
noncomputable def diagonalFusion (M N : FGComoduleCat.{u, v, x} R H) :
    (corestrict (Bialgebra.mulCoalgHom R H)).obj (externalTensor R H H M N) ≅
      tensor R H M N :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) <| by
    -- Both bundled tensor products have carrier `M ⊗[R] N` by definition.
    exact TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := H) (M := M ⊗[R] N)
      (corestrict_mulCoalgHom_obj_externalTensor_coact R H M N)

/-- The forward fusion map is the identity on the underlying module. -/
@[simp]
theorem diagonalFusion_hom_toLinearMap (M N : FGComoduleCat.{u, v, x} R H) :
    (diagonalFusion R H M N).hom.hom.toLinearMap = LinearMap.id := by
  -- The identity equivalence acts on the tensor product underlying both bundled objects.
  -- Rewriting its projection needs transparency through their carrier coercions.
  erw [diagonalFusion, isoOfLinearEquiv_hom_toLinearMap,
    LinearEquiv.refl_toLinearMap]

/-- The inverse fusion map is the identity on the underlying module. -/
@[simp]
theorem diagonalFusion_inv_toLinearMap (M N : FGComoduleCat.{u, v, x} R H) :
    (diagonalFusion R H M N).inv.hom.toLinearMap = LinearMap.id := by
  -- The identity equivalence acts on the tensor product underlying both bundled objects.
  -- Rewriting its projection needs transparency through their carrier coercions.
  erw [diagonalFusion, isoOfLinearEquiv_inv_toLinearMap,
    LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap]

@[simp↓]
theorem diagonalFusion_hom_apply (M N : FGComoduleCat.{u, v, x} R H) (x : M ⊗[R] N) :
    (diagonalFusion R H M N).hom x = x :=
  LinearMap.congr_fun (diagonalFusion_hom_toLinearMap R H M N) x

@[simp↓]
theorem diagonalFusion_inv_apply (M N : FGComoduleCat.{u, v, x} R H) (x : M ⊗[R] N) :
    (diagonalFusion R H M N).inv x = x :=
  LinearMap.congr_fun (diagonalFusion_inv_toLinearMap R H M N) x

/-- **Diagonal fusion of algebraic representations.** The internal tensor bifunctor is naturally
isomorphic to the external tensor bifunctor followed by restriction along the diagonal. -/
noncomputable def diagonalFusionIso :
    externalTensorBifunctor.{u, v, v, x} R H H ⋙
      corestrict (Bialgebra.mulCoalgHom R H) ≅ tensorBifunctor R H :=
  NatIso.ofComponents (fun P ↦ diagonalFusion R H P.1 P.2) fun {P Q} f ↦ by
    rw [Functor.comp_map, externalTensorBifunctor_map, tensorBifunctor_map]
    apply hom_ext_toLinearMap
    -- The bifunctor objects and the explicitly bundled tensor products have equal carriers.
    -- Rewriting composition directly fails on the second bundled object, so apply the two
    -- composition formulas explicitly. Both components are identity maps on those carriers.
    have hLeft := toLinearMap_comp
      ((corestrict (Bialgebra.mulCoalgHom R H)).map (externalTensorMap f.1 f.2))
      (diagonalFusion R H Q.1 Q.2).hom
    have hRight := toLinearMap_comp (diagonalFusion R H P.1 P.2).hom (tensorMap f.1 f.2)
    refine hLeft.trans (Eq.trans ?_ hRight.symm)
    rw [diagonalFusion_hom_toLinearMap, diagonalFusion_hom_toLinearMap]
    -- Corestriction preserves linear maps, so both sides are the same tensor product of maps.
    refine (corestrict_map_toLinearMap (Bialgebra.mulCoalgHom R H)
      (externalTensorMap f.1 f.2)).trans ?_
    exact (Comodule.Hom.externalTensorMap_toLinearMap f.1.hom f.2.hom).trans
      (tensorMap_toLinearMap f.1 f.2).symm

/-- The forward component is the corresponding map of the fusion isomorphism. -/
@[simp]
theorem diagonalFusionIso_hom_app (P : FGComoduleCat.{u, v, x} R H × FGComoduleCat.{u, v, x} R H) :
    (diagonalFusionIso R H).hom.app P = (diagonalFusion R H P.1 P.2).hom :=
  (rfl)

/-- The inverse component is the corresponding map of the fusion isomorphism. -/
@[simp]
theorem diagonalFusionIso_inv_app (P : FGComoduleCat.{u, v, x} R H × FGComoduleCat.{u, v, x} R H) :
    (diagonalFusionIso R H).inv.app P = (diagonalFusion R H P.1 P.2).inv :=
  (rfl)

end TauCeti.FGComoduleCat

namespace CoalgHom

open CategoryTheory TauCeti TauCeti.FGComoduleCat

universe u v v₁ v₂ x

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {B : Type v₁} {C : Type v₂} [AddCommMonoid B] [Module R B] [Coalgebra R B]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  (f : B →ₗc[R] H) (g : C →ₗc[R] H)
  (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C)

attribute [local instance] Comodule.tensor Comodule.externalTensor

/-- Let `f : B → H` and `g : C → H` be coalgebra maps to a bialgebra. Corestricting the external
tensor product `M ⊠ N` along `b ⊗ c ↦ f b * g c` gives the tensor product of the corestrictions of
`M` and `N`. For homomorphisms `f' : G → G₁` and `g' : G → G₂` of affine groups this is the
restriction of `M ⊠ N` along `(f', g') : G → G₁ × G₂`. -/
noncomputable def pairFusion :
    (corestrict ((Bialgebra.mulCoalgHom R H).comp (Coalgebra.TensorProduct.map f g))).obj
        (externalTensor R B C M N) ≅
      tensor R H ((corestrict f).obj M) ((corestrict g).obj N) :=
  ((Coalgebra.TensorProduct.map f g).corestrictCompIso (Bialgebra.mulCoalgHom R H)).app _ ≪≫
    (corestrict (Bialgebra.mulCoalgHom R H)).mapIso (f.corestrictExternalTensorIso g M N) ≪≫
      diagonalFusion R H _ _

/-- The comparison `pairFusion` is the identity on the underlying module. -/
@[simp]
theorem pairFusion_hom_toLinearMap :
    (f.pairFusion g M N).hom.hom.toLinearMap = LinearMap.id := by
  rw [pairFusion, Iso.trans_hom, Iso.trans_hom, toLinearMap_comp, toLinearMap_comp, Iso.app_hom,
    corestrictCompIso_hom_app_toLinearMap, Functor.mapIso_hom, corestrict_map_toLinearMap,
    corestrictExternalTensorIso_hom_toLinearMap, diagonalFusion_hom_toLinearMap]
  -- All carriers are `M ⊗[R] N` by definition, and both sides are the identity of this module.
  rfl

/-- The inverse of `pairFusion` is the identity on the underlying module. -/
@[simp]
theorem pairFusion_inv_toLinearMap :
    (f.pairFusion g M N).inv.hom.toLinearMap = LinearMap.id := by
  rw [pairFusion, Iso.trans_inv, Iso.trans_inv, toLinearMap_comp, toLinearMap_comp, Iso.app_inv,
    corestrictCompIso_inv_app_toLinearMap, Functor.mapIso_inv, corestrict_map_toLinearMap,
    corestrictExternalTensorIso_inv_toLinearMap, diagonalFusion_inv_toLinearMap]
  -- All carriers are `M ⊗[R] N` by definition, and both sides are the identity of this module.
  rfl

/-- The comparison `pairFusion` fixes every element. -/
@[simp↓]
theorem pairFusion_hom_apply (x : M ⊗[R] N) : (f.pairFusion g M N).hom x = x :=
  LinearMap.congr_fun (f.pairFusion_hom_toLinearMap g M N) x

/-- The inverse of `pairFusion` fixes every element. -/
@[simp↓]
theorem pairFusion_inv_apply (x : M ⊗[R] N) : (f.pairFusion g M N).inv x = x :=
  LinearMap.congr_fun (f.pairFusion_inv_toLinearMap g M N) x

variable {M N}

/-- The comparison `pairFusion` is natural in both comodules. -/
@[reassoc]
theorem pairFusion_hom_naturality {M' : FGComoduleCat.{u, v₁, x} R B}
    {N' : FGComoduleCat.{u, v₂, x} R C} (a : M ⟶ M') (b : N ⟶ N') :
    (corestrict ((Bialgebra.mulCoalgHom R H).comp (Coalgebra.TensorProduct.map f g))).map
        (externalTensorMap a b) ≫ (f.pairFusion g M' N').hom =
      (f.pairFusion g M N).hom ≫ tensorMap ((corestrict f).map a) ((corestrict g).map b) := by
  apply hom_ext_toLinearMap
  refine (toLinearMap_comp _ _).trans (.trans ?_ (toLinearMap_comp _ _).symm)
  rw [pairFusion_hom_toLinearMap, pairFusion_hom_toLinearMap, tensorMap_toLinearMap]
  -- Corestriction preserves linear maps, so both composites are `a ⊗ b` composed with an identity.
  exact congrArg (LinearMap.id ∘ₗ ·) (Comodule.Hom.externalTensorMap_toLinearMap a.hom b.hom)

end CoalgHom
