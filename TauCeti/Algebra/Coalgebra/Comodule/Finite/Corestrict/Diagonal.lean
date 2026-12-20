/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.External

/-!
# Diagonal fusion of finite comodules

Corestricting the external tensor product along multiplication of the bialgebra gives
the internal tensor product, naturally in both factors. For coordinate Hopf algebras
this is restriction along the diagonal of the affine group, the representation-side
fusion identification used in Hecke data.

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
  exact (corestrict_obj_coact (Bialgebra.mulCoalgHom R H)
    (externalTensor R H H M N)).trans
    ((Comodule.corestrictCoact_eq_lTensor _).trans
      ((congrArg (fun l ↦ (Bialgebra.mulCoalgHom R H).toLinearMap.lTensor
        (M ⊗[R] N) ∘ₗ l) he).trans (hm.trans (tensor_coact R H M N).symm)))

/-- Restriction of an external tensor product along the diagonal, identified with the tensor
product of two finite comodules by the identity of their tensor-product module. -/
noncomputable def diagonalFusion (M N : FGComoduleCat.{u, v, x} R H) :
    (corestrict (Bialgebra.mulCoalgHom R H)).obj (externalTensor R H H M N) ≅
      tensor R H M N :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) <| by
    have h := corestrict_mulCoalgHom_obj_externalTensor_coact R H M N
    exact (fun _ _ hρσ ↦ by subst hρσ; simp :
      ∀ ρ σ : M ⊗[R] N →ₗ[R] (M ⊗[R] N) ⊗[R] H, ρ = σ →
        TensorProduct.map (LinearEquiv.refl R (M ⊗[R] N)).toLinearMap LinearMap.id ∘ₗ ρ =
          σ ∘ₗ (LinearEquiv.refl R (M ⊗[R] N)).toLinearMap) _ _ h

/-- The forward fusion map is the identity on the underlying module. -/
@[simp]
theorem diagonalFusion_hom_toLinearMap (M N : FGComoduleCat.{u, v, x} R H) :
    (diagonalFusion R H M N).hom.hom.toLinearMap = LinearMap.id := by
  unfold diagonalFusion
  exact isoOfLinearEquiv_hom_toLinearMap
    (M := (corestrict (Bialgebra.mulCoalgHom R H)).obj (externalTensor R H H M N))
    (N := tensor R H M N) (LinearEquiv.refl R (M ⊗[R] N)) _

/-- The inverse fusion map is the identity on the underlying module. -/
@[simp]
theorem diagonalFusion_inv_toLinearMap (M N : FGComoduleCat.{u, v, x} R H) :
    (diagonalFusion R H M N).inv.hom.toLinearMap = LinearMap.id := by
  unfold diagonalFusion
  exact isoOfLinearEquiv_inv_toLinearMap
    (M := (corestrict (Bialgebra.mulCoalgHom R H)).obj (externalTensor R H H M N))
    (N := tensor R H M N) (LinearEquiv.refl R (M ⊗[R] N)) _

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
    refine (toLinearMap_comp _ (diagonalFusion R H Q.1 Q.2).hom).trans ?_
    refine Eq.trans ?_ (toLinearMap_comp (diagonalFusion R H P.1 P.2).hom
      (tensorMap f.1 f.2)).symm
    rw [diagonalFusion_hom_toLinearMap, diagonalFusion_hom_toLinearMap]
    refine (corestrict_map_toLinearMap (Bialgebra.mulCoalgHom R H)
      (externalTensorMap f.1 f.2)).trans ?_
    exact (Comodule.Hom.externalTensorMap_toLinearMap f.1.hom f.2.hom).trans
      (tensorMap_toLinearMap f.1 f.2).symm

/-- The forward component is the corresponding map of the fusion isomorphism. -/
@[simp]
theorem diagonalFusionIso_hom_app (P : FGComoduleCat.{u, v, x} R H × FGComoduleCat.{u, v, x} R H) :
    (diagonalFusionIso R H).hom.app P = (diagonalFusion R H P.1 P.2).hom :=
  (rfl)

/-- The forward natural comparison is the identity on every tensor-product module. -/
theorem diagonalFusionIso_hom_app_toLinearMap
    (P : FGComoduleCat.{u, v, x} R H × FGComoduleCat.{u, v, x} R H) :
    ((diagonalFusionIso R H).hom.app P).hom.toLinearMap = LinearMap.id :=
  diagonalFusion_hom_toLinearMap R H P.1 P.2

/-- The inverse component is the corresponding map of the fusion isomorphism. -/
@[simp]
theorem diagonalFusionIso_inv_app (P : FGComoduleCat.{u, v, x} R H × FGComoduleCat.{u, v, x} R H) :
    (diagonalFusionIso R H).inv.app P = (diagonalFusion R H P.1 P.2).inv :=
  (rfl)

/-- The inverse natural comparison is also the identity on every tensor-product module. -/
theorem diagonalFusionIso_inv_app_toLinearMap
    (P : FGComoduleCat.{u, v, x} R H × FGComoduleCat.{u, v, x} R H) :
    ((diagonalFusionIso R H).inv.app P).hom.toLinearMap = LinearMap.id :=
  diagonalFusion_inv_toLinearMap R H P.1 P.2

end TauCeti.FGComoduleCat
