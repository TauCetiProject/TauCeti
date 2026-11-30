/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.FunctorTensor

import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Products of free and relative free abelian functors into objectwise tensor products

For functors `X, Y : C ⥤ Type w`, `CategoryTheory.Functor.freeProdToTensor X Y` is the natural
morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` (an isomorphism, packaged as
`CategoryTheory.Functor.freeProdToTensorIso`) sending `[p]` to `[fst p] ⊗ [snd p]`, where `⊗` is
`CategoryTheory.objectwiseTensor`. For subfunctors `U` of `V` and `W` of `X`,
`CategoryTheory.Subfunctor.relFreeProdToTensor U W` is the induced morphism
`ℤ[V × X] / ℤ[U × X ∪ V × W] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[(v, x)]` to `[v] ⊗ [x]`.
Composed with `CategoryTheory.Abelian.Ext.externalProduct` or
`CategoryTheory.Abelian.TotalExt.externalProduct`, `relFreeProdToTensor` gives external products
of relative cohomology classes of pairs `(V, U)` and `(X, W)`.

## Main definitions and results

* `CategoryTheory.Functor.freeProdToTensor`, `freeProdToTensor_app_of`,
  `freeProdToTensor_naturality`, `freeProdToTensorIso`, `freeProdToTensorIso_hom`,
  `freeProdToTensorIso_inv_app_tmul`, `isIso_freeProdToTensor`: the natural isomorphism
  `ℤ[X × Y] ≅ ℤ[X] ⊗ ℤ[Y]`, its inverse on pure tensors, and its naturality.
* `CategoryTheory.Subfunctor.cokernel_π_free_app_of_eq_zero_of_mem`: generators in `U(c)` vanish
  in `(ℤ[V] / ℤ[U])(c)`.
* `CategoryTheory.Subfunctor.relFreeProdToTensor`, `π_relFreeProdToTensor`,
  `relFreeProdToTensor_app_of`: the induced map
  `ℤ[V × X] / ℤ[U × X ∪ V × W] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` and its projection/generator laws.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.freeAb.prod`,
  `New.Variety.relFreeAb.prod`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits TensorProduct

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

local notation "T" => objectwiseTensor C

private lemma tensor_map_app_tmul {M M' N N' : C ⥤ AddCommGrpCat.{w}} (α : M ⟶ M') (β : N ⟶ N')
    (c : C) (m : M.obj c) (n : N.obj c) :
    (((T).obj M').map β).app c ((((T).map α).app N).app c
      ((m ⊗ₜ[ℤ] n : M.obj c ⊗[ℤ] N.obj c))) = α.app c m ⊗ₜ[ℤ] β.app c n :=
  (congrArg _ (objectwiseTensor.map_app_app_tmul α N c m n)).trans
    (objectwiseTensor.obj_map_app_tmul M' β c (α.app c m) n)

namespace Functor

/-- For functors `X, Y : C ⥤ Type w`, the natural morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` sending
`[p]` to `[fst p] ⊗ [snd p]`. -/
noncomputable def freeProdToTensor (X Y : C ⥤ Type w) :
    (X ⨯ Y) ⋙ AddCommGrpCat.free ⟶
      ((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free) where
  app c := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun p ↦
    FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
      FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p)
  naturality _ _ f := AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun p ↦ by
    have h₁ := NatTrans.naturality_apply (prod.fst : X ⨯ Y ⟶ X) f p
    have h₂ := NatTrans.naturality_apply (prod.snd : X ⨯ Y ⟶ Y) f p
    have hmap : FreeAddCommGroup.map ((X ⨯ Y).map f) (FreeAddCommGroup.of p) =
        FreeAddCommGroup.of ((X ⨯ Y).map f p) := FreeAddCommGroup.map_of_apply p
    have hrhs := (objectwiseTensor.obj_obj_map_tmul (X ⋙ AddCommGrpCat.free)
      (Y ⋙ AddCommGrpCat.free) f (FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app _ p))
      (FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app _ p))).trans
      (congrArg₂ (· ⊗ₜ[ℤ] ·) (FreeAddCommGroup.map_of_apply _) (FreeAddCommGroup.map_of_apply _))
    have hlhs : FreeAddCommGroup.lift (fun q ↦
        FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app _ q) ⊗ₜ[ℤ]
          FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app _ q))
        (FreeAddCommGroup.map ((X ⨯ Y).map f) (FreeAddCommGroup.of p)) =
        FreeAddCommGroup.of (X.map f ((prod.fst : X ⨯ Y ⟶ X).app _ p)) ⊗ₜ[ℤ]
          FreeAddCommGroup.of (Y.map f ((prod.snd : X ⨯ Y ⟶ Y).app _ p)) := by
      rw [hmap, FreeAddCommGroup.lift_apply_of, h₁, h₂]
    exact hlhs.trans hrhs.symm

@[simp]
lemma freeProdToTensor_app_of (X Y : C ⥤ Type w) (c : C) (p : (X ⨯ Y).obj c) :
    (freeProdToTensor X Y).app c (FreeAddCommGroup.of p) =
      FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
        FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p) :=
  FreeAddCommGroup.lift_apply_of _ p

/-- `freeProdToTensor` is natural in both factors. -/
@[reassoc]
lemma freeProdToTensor_naturality {X X' Y Y' : C ⥤ Type w} (f : X ⟶ X') (g : Y ⟶ Y') :
    Functor.whiskerRight (Limits.prod.map f g) AddCommGrpCat.free ≫ freeProdToTensor X' Y' =
      freeProdToTensor X Y ≫
        ((T).map (Functor.whiskerRight f AddCommGrpCat.free)).app (Y ⋙ AddCommGrpCat.free) ≫
        ((T).obj (X' ⋙ AddCommGrpCat.free)).map (Functor.whiskerRight g AddCommGrpCat.free) := by
  ext c : 2
  refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun p ↦ ?_
  have h₁ : (prod.fst : X' ⨯ Y' ⟶ X').app c ((Limits.prod.map f g).app c p) =
      f.app c ((prod.fst : X ⨯ Y ⟶ X).app c p) :=
    ConcreteCategory.congr_hom (congr_app (Limits.prod.map_fst f g) c) p
  have h₂ : (prod.snd : X' ⨯ Y' ⟶ Y').app c ((Limits.prod.map f g).app c p) =
      g.app c ((prod.snd : X ⨯ Y ⟶ Y).app c p) :=
    ConcreteCategory.congr_hom (congr_app (Limits.prod.map_snd f g) c) p
  have hm : (Functor.whiskerRight (Limits.prod.map f g) AddCommGrpCat.free).app c
      (FreeAddCommGroup.of p) = FreeAddCommGroup.of ((Limits.prod.map f g).app c p) :=
    FreeAddCommGroup.map_of_apply p
  have hrhs := (tensor_map_app_tmul (Functor.whiskerRight f AddCommGrpCat.free)
    (Functor.whiskerRight g AddCommGrpCat.free) c
    (FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p))
    (FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p))).trans
    (congrArg₂ (· ⊗ₜ[ℤ] ·) (FreeAddCommGroup.map_of_apply _) (FreeAddCommGroup.map_of_apply _))
  have hlhs : (freeProdToTensor X' Y').app c
      ((Functor.whiskerRight (Limits.prod.map f g) AddCommGrpCat.free).app c
        (FreeAddCommGroup.of p)) =
      FreeAddCommGroup.of (f.app c ((prod.fst : X ⨯ Y ⟶ X).app c p)) ⊗ₜ[ℤ]
        FreeAddCommGroup.of (g.app c ((prod.snd : X ⨯ Y ⟶ Y).app c p)) := by
    rw [hm, freeProdToTensor_app_of, h₁, h₂]
  exact hlhs.trans hrhs.symm

private noncomputable def freeProdToTensorAddEquiv (X Y : C ⥤ Type w) (c : C) :
    FreeAddCommGroup (X.obj c × Y.obj c) ≃+
      FreeAddCommGroup (X.obj c) ⊗[ℤ] FreeAddCommGroup (Y.obj c) :=
  (FreeAddCommGroup.equivFinsupp (X.obj c × Y.obj c)).trans
    ((finsuppTensorFinsupp' ℤ (X.obj c) (Y.obj c)).symm.toAddEquiv.trans
      (TensorProduct.congr
        (FreeAddCommGroup.equivFinsupp (X.obj c)).symm.toIntLinearEquiv
        (FreeAddCommGroup.equivFinsupp (Y.obj c)).symm.toIntLinearEquiv).toAddEquiv)

private noncomputable def freeProdToTensorObjIso (X Y : C ⥤ Type w) (c : C) :
    ((X ⨯ Y) ⋙ AddCommGrpCat.free).obj c ≅
      (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c :=
  AddCommGrpCat.free.mapIso ((FunctorToTypes.binaryProductIso X Y).app c) ≪≫
    AddEquiv.toAddCommGrpIso (freeProdToTensorAddEquiv X Y c)

private lemma freeProdToTensorObjIso_hom (X Y : C ⥤ Type w) (c : C) :
    (freeProdToTensorObjIso X Y c).hom = (freeProdToTensor X Y).app c :=
  AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun p ↦ by
    have hfst : ((FunctorToTypes.binaryProductIso X Y).hom.app c p).fst =
        (prod.fst : X ⨯ Y ⟶ X).app c p := by
      simpa [-FunctorToTypes.binaryProductIso_hom_comp_fst] using ConcreteCategory.congr_hom
        (congr_app (FunctorToTypes.binaryProductIso_hom_comp_fst X Y) c) p
    have hsnd : ((FunctorToTypes.binaryProductIso X Y).hom.app c p).snd =
        (prod.snd : X ⨯ Y ⟶ Y).app c p := by
      simpa [-FunctorToTypes.binaryProductIso_hom_comp_snd] using ConcreteCategory.congr_hom
        (congr_app (FunctorToTypes.binaryProductIso_hom_comp_snd X Y) c) p
    have hstep : (freeProdToTensorObjIso X Y c).hom (FreeAddCommGroup.of p) =
        (AddEquiv.toAddCommGrpIso (freeProdToTensorAddEquiv X Y c) :
          _ ≅ (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c).hom
          ((AddCommGrpCat.free.mapIso ((FunctorToTypes.binaryProductIso X Y).app c)).hom
            (FreeAddCommGroup.of p)) := by
      dsimp only [freeProdToTensorObjIso, Iso.trans_hom]
      exact ConcreteCategory.comp_apply _ _ _
    have heval : (AddEquiv.toAddCommGrpIso (freeProdToTensorAddEquiv X Y c) :
          _ ≅ (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c).hom
          ((AddCommGrpCat.free.mapIso ((FunctorToTypes.binaryProductIso X Y).app c)).hom
            (FreeAddCommGroup.of p)) =
        FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
          FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p) := by
      have hm : (AddCommGrpCat.free.mapIso ((FunctorToTypes.binaryProductIso X Y).app c)).hom
          (FreeAddCommGroup.of p) =
          FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).hom.app c p) :=
        FreeAddCommGroup.map_of_apply p
      have heq : (freeProdToTensorAddEquiv X Y c)
          (FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).hom.app c p)) =
          FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
            FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p) := by
        let q : X.obj c × Y.obj c := (FunctorToTypes.binaryProductIso X Y).hom.app c p
        have h0 : FreeAddCommGroup.equivFinsupp (X.obj c × Y.obj c) (FreeAddCommGroup.of q) =
            Finsupp.single q 1 := FreeAddCommGroup.toFinsupp_of q
        simp only [freeProdToTensorAddEquiv, AddEquiv.trans_apply]
        rw [h0]
        simp [finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]
        simp [q, hfst, hsnd]
      exact (congrArg _ hm).trans heq
    exact (hstep.trans heval).trans (freeProdToTensor_app_of X Y c p).symm

/-- The natural isomorphism `ℤ[X × Y] ≅ ℤ[X] ⊗ ℤ[Y]`, built objectwise from
`FunctorToTypes.binaryProductIso`, `FreeAddCommGroup.equivFinsupp`, and `finsuppTensorFinsupp'`. -/
noncomputable def freeProdToTensorIso (X Y : C ⥤ Type w) :
    (X ⨯ Y) ⋙ AddCommGrpCat.free ≅
      ((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free) :=
  NatIso.ofComponents (freeProdToTensorObjIso X Y) fun {c c'} f ↦ by
    rw [freeProdToTensorObjIso_hom, freeProdToTensorObjIso_hom]
    exact (freeProdToTensor X Y).naturality f

@[simp]
lemma freeProdToTensorIso_hom (X Y : C ⥤ Type w) :
    (freeProdToTensorIso X Y).hom = freeProdToTensor X Y :=
  NatTrans.ext (funext (freeProdToTensorObjIso_hom X Y))

/-- On pure tensors of generators, the inverse of `freeProdToTensorIso` sends `[x] ⊗ [y]` to
the generator of the corresponding pair in `(X ⨯ Y)(c)`. -/
@[simp]
lemma freeProdToTensorIso_inv_app_tmul (X Y : C ⥤ Type w) (c : C) (x : X.obj c) (y : Y.obj c) :
    (freeProdToTensorIso X Y).inv.app c
      (FreeAddCommGroup.of x ⊗ₜ[ℤ] FreeAddCommGroup.of y) =
      FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) := by
  have hp : (FunctorToTypes.binaryProductIso X Y).hom.app c
      ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) = (x, y) := by
    have h := ConcreteCategory.congr_hom
      (congr_app (FunctorToTypes.binaryProductIso X Y).inv_hom_id c)
      ((x, y) : (FunctorToTypes.prod X Y).obj c)
    rw [NatTrans.comp_app, NatTrans.id_app] at h
    exact h
  have hfst : (prod.fst : X ⨯ Y ⟶ X).app c
      ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) = x := by
    have h : ((FunctorToTypes.binaryProductIso X Y).hom.app c
        ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y))).fst =
        (prod.fst : X ⨯ Y ⟶ X).app c
          ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) := by
      simpa [-FunctorToTypes.binaryProductIso_hom_comp_fst] using ConcreteCategory.congr_hom
        (congr_app (FunctorToTypes.binaryProductIso_hom_comp_fst X Y) c)
        ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y))
    rw [← h, hp]
  have hsnd : (prod.snd : X ⨯ Y ⟶ Y).app c
      ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) = y := by
    have h : ((FunctorToTypes.binaryProductIso X Y).hom.app c
        ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y))).snd =
        (prod.snd : X ⨯ Y ⟶ Y).app c
          ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) := by
      simpa [-FunctorToTypes.binaryProductIso_hom_comp_snd] using ConcreteCategory.congr_hom
        (congr_app (FunctorToTypes.binaryProductIso_hom_comp_snd X Y) c)
        ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y))
    rw [← h, hp]
  have hhom : (freeProdToTensorIso X Y).hom.app c
      (FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y))) =
      FreeAddCommGroup.of x ⊗ₜ[ℤ] FreeAddCommGroup.of y := by
    rw [freeProdToTensorIso_hom, freeProdToTensor_app_of, hfst, hsnd]
  have hinv : (freeProdToTensorIso X Y).inv.app c
      ((freeProdToTensorIso X Y).hom.app c
        (FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)))) =
      FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) := by
    let q : ((X ⨯ Y) ⋙ AddCommGrpCat.free).obj c :=
      FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y))
    have h := ConcreteCategory.congr_hom (congr_app (freeProdToTensorIso X Y).hom_inv_id c) q
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
      ConcreteCategory.id_apply] using h
  exact (congrArg ((freeProdToTensorIso X Y).inv.app c) hhom.symm).trans hinv

/-- The natural morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` is an isomorphism. -/
instance isIso_freeProdToTensor (X Y : C ⥤ Type w) : IsIso (freeProdToTensor X Y) := by
  rw [← freeProdToTensorIso_hom]
  infer_instance

end Functor

namespace Subfunctor

/-- A generator `[x]` with `x ∈ U(c)` vanishes in the relative free abelian functor
`(ℤ[V] / ℤ[U])(c)`. -/
lemma cokernel_π_free_app_of_eq_zero_of_mem {V : C ⥤ Type w} (U : Subfunctor V) {c : C}
    {x : V.obj c} (hx : x ∈ U.obj c) :
    (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
      (FreeAddCommGroup.of x) = 0 := by
  have h := ConcreteCategory.congr_hom
    (congr_app (cokernel.condition (Functor.whiskerRight U.ι AddCommGrpCat.free)) c)
    (FreeAddCommGroup.of ⟨x, hx⟩)
  have hm : (Functor.whiskerRight U.ι AddCommGrpCat.free).app c (FreeAddCommGroup.of ⟨x, hx⟩) =
      FreeAddCommGroup.of x := FreeAddCommGroup.map_of_apply (⟨x, hx⟩ : U.obj c)
  rw [← hm]
  exact h

/-- For subfunctors `U` of `V` and `W` of `X`, the induced morphism
`ℤ[V × X] / ℤ[U × X ∪ V × W] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[(v, x)]` to `[v] ⊗ [x]`. -/
noncomputable def relFreeProdToTensor {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X) :
    cokernel (Functor.whiskerRight
      (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
      AddCommGrpCat.free) ⟶
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).obj
        (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  cokernel.desc _
    (Functor.freeProdToTensor V X ≫
      ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
        (X ⋙ AddCommGrpCat.free) ≫
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))) <| by
    ext c : 2
    refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun ⟨p, hp⟩ ↦ ?_
    have hm : (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free).app c (FreeAddCommGroup.of ⟨p, hp⟩) =
        FreeAddCommGroup.of p :=
      FreeAddCommGroup.map_of_apply
        (⟨p, hp⟩ : (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).obj c)
    have hval :
        (((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
            (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))).app c
          ((((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
              (X ⋙ AddCommGrpCat.free)).app c
            ((Functor.freeProdToTensor V X).app c
              ((Functor.whiskerRight
                (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
                AddCommGrpCat.free).app c (FreeAddCommGroup.of ⟨p, hp⟩)))) =
        ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
          (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
        ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
          (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) := by
      rw [hm, Functor.freeProdToTensor_app_of]
      exact tensor_map_app_tmul (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)) c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))
    refine hval.trans ?_
    rcases hp with hU | hW
    · rw [cokernel_π_free_app_of_eq_zero_of_mem U hU, TensorProduct.zero_tmul, NatTrans.app_zero,
        AddCommGrpCat.hom_zero]
      exact (AddMonoidHom.zero_apply _).symm
    · rw [cokernel_π_free_app_of_eq_zero_of_mem W hW, TensorProduct.tmul_zero, NatTrans.app_zero,
        AddCommGrpCat.hom_zero]
      exact (AddMonoidHom.zero_apply _).symm

/-- Compatibility of `relFreeProdToTensor` with the cokernel projections. -/
@[reassoc (attr := simp)]
lemma π_relFreeProdToTensor {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X) :
    cokernel.π (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free) ≫ relFreeProdToTensor U W =
      Functor.freeProdToTensor V X ≫
        ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
          (X ⋙ AddCommGrpCat.free) ≫
        ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
          (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  cokernel.π_desc _ _ _

/-- On generators, `relFreeProdToTensor U W` sends `[p]` to `[fst p] ⊗ [snd p]`. -/
@[simp]
lemma relFreeProdToTensor_app_of {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X)
    (c : C) (p : (V ⨯ X).obj c) :
    (relFreeProdToTensor U W).app c
      ((cokernel.π (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free)).app c (FreeAddCommGroup.of p)) =
      ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
      ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) := by
  have h := ConcreteCategory.congr_hom (congr_app (π_relFreeProdToTensor U W) c)
    (FreeAddCommGroup.of p)
  have h' : (((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))).app c
      ((((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
          (X ⋙ AddCommGrpCat.free)).app c
        ((Functor.freeProdToTensor V X).app c (FreeAddCommGroup.of p))) =
      ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
      ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) := by
    rw [Functor.freeProdToTensor_app_of]
    exact tensor_map_app_tmul (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))
      (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)) c
      (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))
      (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))
  exact h.trans h'

end Subfunctor

end CategoryTheory
