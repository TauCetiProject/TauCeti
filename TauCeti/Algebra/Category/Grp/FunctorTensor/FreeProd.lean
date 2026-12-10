/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.Grp.FunctorTensor
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The free abelian functor on a product as an objectwise tensor product

For functors `X, Y : C ⥤ Type w`, `CategoryTheory.Functor.freeProdToTensor X Y` is the natural
morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` sending `[p]` to `[fst p] ⊗ [snd p]`, where `⊗` is
`CategoryTheory.objectwiseTensor`. It is an isomorphism, packaged as
`CategoryTheory.Functor.freeProdToTensorIso` and built objectwise from
`FunctorToTypes.binaryProductIso`, `FreeAddCommGroup.equivFinsupp` and `finsuppTensorFinsupp'`.
It is the objectwise analogue, for the free abelian group functor `AddCommGrpCat.free`, of
Mathlib's `ModuleCat.FreeMonoidal.μIso` for `ModuleCat.free`.

## Main definitions and results

* `CategoryTheory.Functor.freeProdToTensor`, `freeProdToTensor_app_of`,
  `freeProdToTensor_naturality`: the natural morphism, its value on generators, and its
  naturality in both factors.
* `CategoryTheory.Functor.freeProdToTensorIso`, `freeProdToTensorIso_hom`,
  `freeProdToTensorIso_inv_app_tmul`, `isIso_freeProdToTensor`: the natural isomorphism
  `ℤ[X × Y] ≅ ℤ[X] ⊗ ℤ[Y]` and its inverse on pure tensors of generators.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.freeAb.prod`); Apache 2.0,
  Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits TensorProduct

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

local notation "T" => objectwiseTensor C

private lemma free_tmul_eq {X Y : C ⥤ Type w} {c : C} {x₁ x₂ : X.obj c} {y₁ y₂ : Y.obj c}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (FreeAddCommGroup.of x₁ ⊗ₜ[ℤ] FreeAddCommGroup.of y₁ :
      (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c) =
    FreeAddCommGroup.of x₂ ⊗ₜ[ℤ] FreeAddCommGroup.of y₂ := by
  subst hx; subst hy; rfl

namespace Functor

private noncomputable def freeProdToTensorGen (X Y : C ⥤ Type w) (c : C) (p : (X ⨯ Y).obj c) :
    (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c :=
  FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
    FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p)

/-- For functors `X, Y : C ⥤ Type w`, the natural morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` sending
`[p]` to `[fst p] ⊗ [snd p]`. -/
noncomputable def freeProdToTensor (X Y : C ⥤ Type w) :
    (X ⨯ Y) ⋙ AddCommGrpCat.free ⟶
      ((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free) where
  app c := AddCommGrpCat.freeDesc (freeProdToTensorGen X Y c)
  naturality _ _ f := AddCommGrpCat.freeDesc_naturality (freeProdToTensorGen X Y) f fun p ↦ by
    have h₁ := NatTrans.naturality_apply (prod.fst : X ⨯ Y ⟶ X) f p
    have h₂ := NatTrans.naturality_apply (prod.snd : X ⨯ Y ⟶ Y) f p
    exact (free_tmul_eq h₁ h₂).trans <|
      ((objectwiseTensor.obj_obj_map_tmul _ _ f _ _).trans
        (congrArg₂ (· ⊗ₜ[ℤ] ·) (AddCommGrpCat.comp_free_map_of X f _)
          (AddCommGrpCat.comp_free_map_of Y f _))).symm

/-- On generators, `freeProdToTensor X Y` sends `[p]` to `[fst p] ⊗ [snd p]`. -/
lemma freeProdToTensor_app_of (X Y : C ⥤ Type w) (c : C) (p : (X ⨯ Y).obj c) :
    (freeProdToTensor X Y).app c (FreeAddCommGroup.of p) =
      FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
        FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p) := by
  rw [← AddCommGrpCat.freeMk_eq_of]
  exact AddCommGrpCat.freeDesc_apply (freeProdToTensorGen X Y c) p

/-- `freeProdToTensor` is natural in both factors. -/
@[reassoc]
lemma freeProdToTensor_naturality {X X' Y Y' : C ⥤ Type w} (f : X ⟶ X') (g : Y ⟶ Y') :
    Functor.whiskerRight (Limits.prod.map f g) AddCommGrpCat.free ≫ freeProdToTensor X' Y' =
      freeProdToTensor X Y ≫
        ((T).map (Functor.whiskerRight f AddCommGrpCat.free)).app (Y ⋙ AddCommGrpCat.free) ≫
        ((T).obj (X' ⋙ AddCommGrpCat.free)).map (Functor.whiskerRight g AddCommGrpCat.free) := by
  ext c : 2
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, freeProdToTensor]
  rw [AddCommGrpCat.free_map_comp_freeDesc, AddCommGrpCat.freeDesc_comp]
  refine congrArg AddCommGrpCat.freeDesc (funext fun p ↦ ?_)
  have h₁ : (prod.fst : X' ⨯ Y' ⟶ X').app c ((Limits.prod.map f g).app c p) =
      f.app c ((prod.fst : X ⨯ Y ⟶ X).app c p) :=
    ConcreteCategory.congr_hom (congr_app (Limits.prod.map_fst f g) c) p
  have h₂ : (prod.snd : X' ⨯ Y' ⟶ Y').app c ((Limits.prod.map f g).app c p) =
      g.app c ((prod.snd : X ⨯ Y ⟶ Y).app c p) :=
    ConcreteCategory.congr_hom (congr_app (Limits.prod.map_snd f g) c) p
  refine (free_tmul_eq h₁ h₂).trans ?_
  exact ((ConcreteCategory.comp_apply _ _ _).trans <|
    (objectwiseTensor.obj_map_app_map_app_app_tmul _ _ c _ _).trans
      (congrArg₂ (· ⊗ₜ[ℤ] ·) (AddCommGrpCat.whiskerRight_free_app_of f c _)
        (AddCommGrpCat.whiskerRight_free_app_of g c _))).symm

private noncomputable def freeProdToTensorAddEquiv (X Y : C ⥤ Type w) (c : C) :
    FreeAddCommGroup (X.obj c × Y.obj c) ≃+
      FreeAddCommGroup (X.obj c) ⊗[ℤ] FreeAddCommGroup (Y.obj c) :=
  (FreeAddCommGroup.equivFinsupp (X.obj c × Y.obj c)).trans
    ((finsuppTensorFinsupp' ℤ (X.obj c) (Y.obj c)).symm.toAddEquiv.trans
      (TensorProduct.congr
        (FreeAddCommGroup.equivFinsupp (X.obj c)).symm.toIntLinearEquiv
        (FreeAddCommGroup.equivFinsupp (Y.obj c)).symm.toIntLinearEquiv).toAddEquiv)

private lemma freeProdToTensorAddEquiv_of (X Y : C ⥤ Type w) (c : C) (q : X.obj c × Y.obj c) :
    freeProdToTensorAddEquiv X Y c (FreeAddCommGroup.of q) =
      FreeAddCommGroup.of q.fst ⊗ₜ[ℤ] FreeAddCommGroup.of q.snd := by
  have h0 : FreeAddCommGroup.equivFinsupp (X.obj c × Y.obj c) (FreeAddCommGroup.of q) =
      Finsupp.single (q.fst, q.snd) 1 := FreeAddCommGroup.toFinsupp_of q
  simp only [freeProdToTensorAddEquiv, AddEquiv.trans_apply]
  rw [h0]
  simp [finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

private noncomputable def freeProdToTensorObjIso (X Y : C ⥤ Type w) (c : C) :
    ((X ⨯ Y) ⋙ AddCommGrpCat.free).obj c ≅
      (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c :=
  AddCommGrpCat.free.mapIso ((FunctorToTypes.binaryProductIso X Y).app c) ≪≫
    AddEquiv.toAddCommGrpIso (freeProdToTensorAddEquiv X Y c)

private lemma binaryProductIso_hom_app_fst (X Y : C ⥤ Type w) (c : C) (p : (X ⨯ Y).obj c) :
    ((FunctorToTypes.binaryProductIso X Y).hom.app c p).fst = (prod.fst : X ⨯ Y ⟶ X).app c p := by
  -- `FunctorToTypes.prod.fst_app` exposes `TypeCat.ofHom`, so `TypeCat.hom_ofHom`/`Fun.coe_mk`
  -- are required (`simpa` without `only` simplifies `binaryProductIso_hom_comp_fst` to `True`).
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, FunctorToTypes.prod.fst_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (FunctorToTypes.binaryProductIso_hom_comp_fst X Y) c) p

private lemma binaryProductIso_hom_app_snd (X Y : C ⥤ Type w) (c : C) (p : (X ⨯ Y).obj c) :
    ((FunctorToTypes.binaryProductIso X Y).hom.app c p).snd = (prod.snd : X ⨯ Y ⟶ Y).app c p := by
  -- Same `TypeCat.ofHom` unfolding as `binaryProductIso_hom_app_fst`.
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, FunctorToTypes.prod.snd_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (FunctorToTypes.binaryProductIso_hom_comp_snd X Y) c) p

private lemma freeProdToTensorObjIso_hom (X Y : C ⥤ Type w) (c : C) :
    (freeProdToTensorObjIso X Y c).hom = (freeProdToTensor X Y).app c :=
  AddCommGrpCat.free_hom_ext fun p ↦ by
    rw [AddCommGrpCat.freeMk_eq_of]
    have hm : (AddCommGrpCat.free.mapIso ((FunctorToTypes.binaryProductIso X Y).app c)).hom
        (FreeAddCommGroup.of p) =
        FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).hom.app c p) :=
      FreeAddCommGroup.map_of_apply p
    -- `simp` cannot match `AddCommGrpCat.free_comp_apply` across `((X ⨯ Y) ⋙ free).obj c`.
    simp only [freeProdToTensorObjIso, Iso.trans_hom]
    rw [AddCommGrpCat.free_comp_apply, hm, freeProdToTensor_app_of]
    exact (freeProdToTensorAddEquiv_of X Y c _).trans
      (by rw [binaryProductIso_hom_app_fst, binaryProductIso_hom_app_snd])

/-- The natural isomorphism `ℤ[X × Y] ≅ ℤ[X] ⊗ ℤ[Y]`, built objectwise from
`FunctorToTypes.binaryProductIso`, `FreeAddCommGroup.equivFinsupp`, and `finsuppTensorFinsupp'`. -/
noncomputable def freeProdToTensorIso (X Y : C ⥤ Type w) :
    (X ⨯ Y) ⋙ AddCommGrpCat.free ≅
      ((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free) :=
  NatIso.ofComponents (freeProdToTensorObjIso X Y) fun {c c'} f ↦ by
    rw [freeProdToTensorObjIso_hom, freeProdToTensorObjIso_hom]
    exact (freeProdToTensor X Y).naturality f

/-- The forward map of `freeProdToTensorIso X Y` is `freeProdToTensor X Y`. -/
@[simp]
lemma freeProdToTensorIso_hom (X Y : C ⥤ Type w) :
    (freeProdToTensorIso X Y).hom = freeProdToTensor X Y :=
  NatTrans.ext (funext (freeProdToTensorObjIso_hom X Y))

/-- On pure tensors of generators, the inverse of `freeProdToTensorIso` sends `[x] ⊗ [y]` to
the generator of the corresponding pair in `(X ⨯ Y)(c)`. -/
lemma freeProdToTensorIso_inv_app_tmul (X Y : C ⥤ Type w) (c : C) (x : X.obj c) (y : Y.obj c) :
    (freeProdToTensorIso X Y).inv.app c
      (FreeAddCommGroup.of x ⊗ₜ[ℤ] FreeAddCommGroup.of y) =
      FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) := by
  have hhom : ((freeProdToTensorIso X Y).app c).hom
      (FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y))) =
      FreeAddCommGroup.of x ⊗ₜ[ℤ] FreeAddCommGroup.of y := by
    rw [Iso.app_hom, freeProdToTensorIso_hom, freeProdToTensor_app_of]
    -- `X.obj c × Y.obj c` vs `(FunctorToTypes.prod X Y).obj c` blocks `rw`/`simp` here.
    exact congrArg₂ (· ⊗ₜ[ℤ] ·)
      (congrArg FreeAddCommGroup.of
        (FunctorToTypes.binaryProductIso_inv_comp_fst_apply X Y c (x, y)))
      (congrArg FreeAddCommGroup.of
        (FunctorToTypes.binaryProductIso_inv_comp_snd_apply X Y c (x, y)))
  exact (congrArg ((freeProdToTensorIso X Y).inv.app c) hhom.symm).trans
    (((freeProdToTensorIso X Y).app c).hom_inv_id_apply _)

/-- The natural morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` is an isomorphism. -/
instance isIso_freeProdToTensor (X Y : C ⥤ Type w) : IsIso (freeProdToTensor X Y) := by
  rw [← freeProdToTensorIso_hom]
  infer_instance

end Functor

end CategoryTheory
