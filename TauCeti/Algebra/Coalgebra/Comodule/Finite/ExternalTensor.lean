/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorProduct
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# External tensor products of finite comodules

The external tensor product is a bifunctor from finite `B`-comodules and finite `C`-comodules
to finite `B ⊗[R] C`-comodules. Composing it with corestriction along a coalgebra map
`f : B ⊗[R] C →ₗc[R] D` gives `D`-coactions on the tensor products of the underlying modules,
natural in both comodule maps. The coaction is characterized by
`TauCeti.Comodule.externalTensor_coact`, `of_coact`, and the `corestrict_obj_coact` formula from
`TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic`; the underlying maps are ordinary
tensor products.

This construction needs neither multiplication on the coalgebras nor a field assumption.

For a commutative bialgebra, corestricting the external tensor product along multiplication of
the coefficient algebra gives the internal tensor product, naturally in both factors.
For coordinate Hopf algebras this is restriction of the external product along the diagonal
of the affine group, the representation-side fusion identification used in Hecke data.

See Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VIII.4, pp. 290–291.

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

end TauCeti.FGComoduleCat

namespace TauCeti.Comodule

open TensorProduct

universe u v x

variable {R : Type u} [CommSemiring R] {H : Type v} [CommSemiring H] [Bialgebra R H]
  {M N : Type x} [AddCommMonoid M] [Module R M] [Comodule R H M]
  [AddCommMonoid N] [Module R N] [Comodule R H N]

/-- The diagonal tensor coaction is the external tensor coaction followed by multiplication
of the two coefficient factors. -/
theorem tensorCoact_eq_mul_lTensor_externalCoact :
    (Bialgebra.mulBialgHom R H).toCoalgHom.toLinearMap.lTensor (M ⊗[R] N) ∘ₗ
      externalCoact (R := R) (B := H) (C := H) (M := M) (N := N) =
        tensorCoact (R := R) (C := H) (M := M) (N := N) := by
  apply TensorProduct.ext'
  intro m n
  simp only [LinearMap.comp_apply, externalCoact_tmul, tensorCoact_tmul]
  induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
  | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
  | tmul m h =>
    induction coact (R := R) (C := H) n using TensorProduct.inductionOn with
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul n k =>
      simp [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
        tensorCombine_tmul_tmul]

end TauCeti.Comodule

namespace TauCeti.FGComoduleCat

universe u v x

open CategoryTheory

variable (R : Type u) [CommSemiring R] (H : Type v) [CommSemiring H] [Bialgebra R H]

attribute [local instance] Comodule.tensor Comodule.externalTensor

/-- Restricting the external tensor product along the diagonal gives the same coaction as the
internal tensor product on the common tensor-product carrier. -/
theorem diagonalFusion_coact (M N : FGComoduleCat.{u, v, x} R H) :
    Comodule.coact (R := R) (C := H)
      (M := (corestrict (Bialgebra.mulBialgHom R H).toCoalgHom).obj
        (externalTensor R H H M N)) =
    Comodule.coact (R := R) (C := H) (M := tensor R H M N) := by
  have he : Comodule.coact (R := R) (C := H ⊗[R] H)
      (M := externalTensor R H H M N) =
      Comodule.externalCoact (R := R) (B := H) (C := H) (M := M) (N := N) :=
    (of_coact (R := R) (C := H ⊗[R] H) (M := M ⊗[R] N)).trans
      Comodule.externalTensor_coact
  have hm := Comodule.tensorCoact_eq_mul_lTensor_externalCoact
    (R := R) (H := H) (M := M) (N := N)
  exact (corestrict_obj_coact (Bialgebra.mulBialgHom R H).toCoalgHom
    (externalTensor R H H M N)).trans
    ((Comodule.corestrictCoact_eq_lTensor _).trans
      ((congrArg (fun l ↦ (Bialgebra.mulBialgHom R H).toCoalgHom.toLinearMap.lTensor
        (M ⊗[R] N) ∘ₗ l) he).trans (hm.trans (tensor_coact R H M N).symm)))

/-- Restriction of an external tensor product along the diagonal, identified with the tensor
product of two finite comodules by the identity of their tensor-product module. -/
noncomputable def diagonalFusion (M N : FGComoduleCat.{u, v, x} R H) :
    (corestrict (Bialgebra.mulBialgHom R H).toCoalgHom).obj (externalTensor R H H M N) ≅
      tensor R H M N :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) <| by
    have h := diagonalFusion_coact R H M N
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
    (M := (corestrict (Bialgebra.mulBialgHom R H).toCoalgHom).obj (externalTensor R H H M N))
    (N := tensor R H M N) (LinearEquiv.refl R (M ⊗[R] N)) _

/-- The inverse fusion map is the identity on the underlying module. -/
@[simp]
theorem diagonalFusion_inv_toLinearMap (M N : FGComoduleCat.{u, v, x} R H) :
    (diagonalFusion R H M N).inv.hom.toLinearMap = LinearMap.id := by
  unfold diagonalFusion
  exact isoOfLinearEquiv_inv_toLinearMap
    (M := (corestrict (Bialgebra.mulBialgHom R H).toCoalgHom).obj (externalTensor R H H M N))
    (N := tensor R H M N) (LinearEquiv.refl R (M ⊗[R] N)) _

/-- **Diagonal fusion of algebraic representations.** The internal tensor bifunctor is naturally
isomorphic to the external tensor bifunctor followed by restriction along the diagonal. -/
noncomputable def diagonalFusionIso :
    externalTensorBifunctor.{u, v, v, x} R H H ⋙
      corestrict (Bialgebra.mulBialgHom R H).toCoalgHom ≅ tensorBifunctor R H :=
  NatIso.ofComponents (fun P ↦ diagonalFusion R H P.1 P.2) fun {P Q} f ↦ by
    rw [Functor.comp_map, externalTensorBifunctor_map, tensorBifunctor_map]
    apply hom_ext_toLinearMap
    refine (toLinearMap_comp _ (diagonalFusion R H Q.1 Q.2).hom).trans ?_
    refine Eq.trans ?_ (toLinearMap_comp (diagonalFusion R H P.1 P.2).hom
      (tensorMap f.1 f.2)).symm
    rw [diagonalFusion_hom_toLinearMap, diagonalFusion_hom_toLinearMap]
    refine (corestrict_map_toLinearMap (Bialgebra.mulBialgHom R H).toCoalgHom
      (externalTensorMap f.1 f.2)).trans ?_
    change (externalTensorMap f.1 f.2).hom.toLinearMap = (tensorMap f.1 f.2).hom.toLinearMap
    apply TensorProduct.ext'
    intro m n
    exact (externalTensorMap_tmul f.1 f.2 m n).trans (tensorMap_tmul f.1 f.2 m n).symm

/-- The forward natural comparison is the identity on every tensor-product module. -/
@[simp]
theorem diagonalFusionIso_hom_app_toLinearMap
    (P : FGComoduleCat.{u, v, x} R H × FGComoduleCat.{u, v, x} R H) :
    ((diagonalFusionIso R H).hom.app P).hom.toLinearMap = LinearMap.id :=
  diagonalFusion_hom_toLinearMap R H P.1 P.2

/-- The inverse natural comparison is also the identity on every tensor-product module. -/
@[simp]
theorem diagonalFusionIso_inv_app_toLinearMap
    (P : FGComoduleCat.{u, v, x} R H × FGComoduleCat.{u, v, x} R H) :
    ((diagonalFusionIso R H).inv.app P).hom.toLinearMap = LinearMap.id :=
  diagonalFusion_inv_toLinearMap R H P.1 P.2

/-- Corestricting the diagonal fusion along another coefficient map preserves its identity
on tensor-product modules. In particular this holds on restricting representations along a
homomorphism of affine groups. -/
theorem diagonalFusion_corestrict_hom_toLinearMap {D : Type*} [AddCommMonoid D] [Module R D]
    [Coalgebra R D] (g : H →ₗc[R] D) (M N : FGComoduleCat.{u, v, x} R H) :
    ((corestrict g).map (diagonalFusion R H M N).hom).hom.toLinearMap = LinearMap.id := by
  exact (corestrict_map_toLinearMap g (diagonalFusion R H M N).hom).trans
    (diagonalFusion_hom_toLinearMap R H M N)

end TauCeti.FGComoduleCat
