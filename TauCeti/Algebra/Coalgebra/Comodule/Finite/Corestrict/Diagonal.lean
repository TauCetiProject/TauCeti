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

More generally, `TauCeti.FGComoduleCat.pairFusion` is the restriction of an external tensor product
along a pair of homomorphisms to two groups, and
`TauCeti.FGComoduleCat.corestrictExternalTensorIso` is the restriction along a product of two
homomorphisms.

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

section Pair

universe v₁ v₂ w₁ w₂

variable {R}
variable {B : Type v₁} {C : Type v₂} {B' : Type w₁} {C' : Type w₂}
  [AddCommMonoid B] [Module R B] [Coalgebra R B] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid B'] [Module R B'] [Coalgebra R B'] [AddCommMonoid C'] [Module R C']
  [Coalgebra R C']

/-- Corestricting an external tensor product along `f ⊗ g` is corestricting its two factors along
`f` and along `g`. The isomorphism is the identity of the tensor-product module. -/
noncomputable def corestrictExternalTensorIso (f : B →ₗc[R] B') (g : C →ₗc[R] C')
    (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C) :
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
theorem corestrictExternalTensorIso_hom_toLinearMap (f : B →ₗc[R] B') (g : C →ₗc[R] C')
    (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C) :
    (corestrictExternalTensorIso f g M N).hom.hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The inverse of `corestrictExternalTensorIso` is the identity on the underlying module. -/
@[simp]
theorem corestrictExternalTensorIso_inv_toLinearMap (f : B →ₗc[R] B') (g : C →ₗc[R] C')
    (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C) :
    (corestrictExternalTensorIso f g M N).inv.hom.toLinearMap = LinearMap.id :=
  (rfl)

variable {H}

/-- Corestricting the external tensor product `M ⊠ N` along `b ⊗ c ↦ f b * g c` gives the same
coaction as the tensor product of the corestrictions of `M` along `f` and of `N` along `g`. -/
theorem corestrict_mulCoalgHom_comp_map_obj_externalTensor_coact (f : B →ₗc[R] H) (g : C →ₗc[R] H)
    (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C) :
    Comodule.coact (R := R) (C := H)
      (M := (corestrict ((Bialgebra.mulCoalgHom R H).comp (Coalgebra.TensorProduct.map f g))).obj
        (externalTensor R B C M N)) =
    Comodule.coact (R := R) (C := H)
      (M := tensor R H ((corestrict f).obj M) ((corestrict g).obj N)) := by
  refine Eq.trans ?_ (corestrict_mulCoalgHom_obj_externalTensor_coact R H
    ((corestrict f).obj M) ((corestrict g).obj N))
  refine (Comodule.corestrictCoact_comp (M := externalTensor R B C M N)
    (Coalgebra.TensorProduct.map f g) (Bialgebra.mulCoalgHom R H)).trans ?_
  -- Both comodules have carrier `M ⊗[R] N` by definition.
  exact congrArg (fun ρ : Comodule R (H ⊗[R] H) (M ⊗[R] N) ↦
    letI := ρ
    Comodule.corestrictCoact (M := M ⊗[R] N) (Bialgebra.mulCoalgHom R H))
      (Comodule.externalTensor_corestrict (M := M) (N := N) f g).symm

/-- Let `f : B → H` and `g : C → H` be coalgebra maps to a bialgebra. Corestricting the external
tensor product `M ⊠ N` along `b ⊗ c ↦ f b * g c` gives the tensor product of the corestrictions of
`M` and `N`. For homomorphisms `f' : G → G₁` and `g' : G → G₂` of affine groups this is the
restriction of `M ⊠ N` along `(f', g') : G → G₁ × G₂`. -/
noncomputable def pairFusion (f : B →ₗc[R] H) (g : C →ₗc[R] H)
    (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C) :
    (corestrict ((Bialgebra.mulCoalgHom R H).comp (Coalgebra.TensorProduct.map f g))).obj
        (externalTensor R B C M N) ≅
      tensor R H ((corestrict f).obj M) ((corestrict g).obj N) :=
  isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) <| by
    -- Both comodules have carrier `M ⊗[R] N` by definition.
    exact TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := H) (M := M ⊗[R] N)
      (corestrict_mulCoalgHom_comp_map_obj_externalTensor_coact f g M N)

/-- The comparison `pairFusion` is the identity on the underlying module. -/
@[simp]
theorem pairFusion_hom_toLinearMap (f : B →ₗc[R] H) (g : C →ₗc[R] H)
    (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C) :
    (pairFusion f g M N).hom.hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The inverse of `pairFusion` is the identity on the underlying module. -/
@[simp]
theorem pairFusion_inv_toLinearMap (f : B →ₗc[R] H) (g : C →ₗc[R] H)
    (M : FGComoduleCat.{u, v₁, x} R B) (N : FGComoduleCat.{u, v₂, x} R C) :
    (pairFusion f g M N).inv.hom.toLinearMap = LinearMap.id :=
  (rfl)

end Pair

end TauCeti.FGComoduleCat
