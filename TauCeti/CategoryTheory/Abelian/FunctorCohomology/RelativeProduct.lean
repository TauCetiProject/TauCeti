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

/-!
# Products of free and relative free abelian functors into objectwise tensor products

For functors `X, Y : C ⥤ Type w`, `CategoryTheory.Functor.freeProdToTensor X Y` is the natural
isomorphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` sending `[p]` to `[fst p] ⊗ [snd p]`, where `⊗` is
`CategoryTheory.objectwiseTensor`. For subfunctors `U` of `V` and `W` of `X`,
`CategoryTheory.Subfunctor.relFreeProdToTensor U W` is the induced morphism
`ℤ[V × X] / ℤ[U × X ∪ V × W] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[(v, x)]` to `[v] ⊗ [x]`.
Composed with `CategoryTheory.Abelian.Ext.externalProduct` or
`CategoryTheory.Abelian.TotalExt.externalProduct`, `relFreeProdToTensor` gives external (cup)
products of relative cohomology classes of pairs `(V, U)` and `(X, W)`.

## Main definitions and results

* `CategoryTheory.Functor.freeProdToTensor`, `freeProdToTensor_app_of`,
  `freeProdToTensor_naturality`, `freeProdToTensorIso`, `freeProdToTensorIso_hom`,
  `freeProdToTensorIso_inv_app_tmul`, `isIso_freeProdToTensor`: the natural isomorphism
  `ℤ[X × Y] ≅ ℤ[X] ⊗ ℤ[Y]`, its inverse on pure tensors, and its naturality.
* `CategoryTheory.Subfunctor.cokernel_π_free_app_of_mem`: generators in `U(c)` vanish in
  `(ℤ[V] / ℤ[U])(c)`.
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

namespace Functor

/-- For functors `X, Y : C ⥤ Type w`, the natural morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` sending
`[p]` to `[fst p] ⊗ [snd p]`. -/
noncomputable def freeProdToTensor (X Y : C ⥤ Type w) :
    (X ⨯ Y) ⋙ AddCommGrpCat.free ⟶
      ((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free) where
  app c := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun p ↦
    FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
      FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p)
  naturality _ _ f := by
    refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun p ↦ ?_
    have h₁ := NatTrans.naturality_apply (prod.fst : X ⨯ Y ⟶ X) f p
    have h₂ := NatTrans.naturality_apply (prod.snd : X ⨯ Y ⟶ Y) f p
    -- Evaluating both composites on `of p` unfolds `AddCommGrpCat.free` and `objectwiseTensor`
    -- to `of (fst ((X ⨯ Y).map f p)) ⊗ₜ of (snd ((X ⨯ Y).map f p))` and
    -- `of (X.map f (fst p)) ⊗ₜ of (Y.map f (snd p))`.
    exact congrArg₂ (fun a b ↦ FreeAddCommGroup.of a ⊗ₜ[ℤ] FreeAddCommGroup.of b) h₁ h₂

@[simp]
lemma freeProdToTensor_app_of (X Y : C ⥤ Type w) (c : C) (p : (X ⨯ Y).obj c) :
    (freeProdToTensor X Y).app c (FreeAddCommGroup.of p) =
      FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
        FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p) := by
  rfl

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
    congrArg (fun α : X ⨯ Y ⟶ X' ↦ α.app c p) (Limits.prod.map_fst f g)
  have h₂ : (prod.snd : X' ⨯ Y' ⟶ Y').app c ((Limits.prod.map f g).app c p) =
      g.app c ((prod.snd : X ⨯ Y ⟶ Y).app c p) :=
    congrArg (fun α : X ⨯ Y ⟶ Y' ↦ α.app c p) (Limits.prod.map_snd f g)
  have hlhs : ((Functor.whiskerRight (Limits.prod.map f g) AddCommGrpCat.free ≫
      freeProdToTensor X' Y').app c) (FreeAddCommGroup.of p) =
      FreeAddCommGroup.of ((prod.fst : X' ⨯ Y' ⟶ X').app c ((Limits.prod.map f g).app c p)) ⊗ₜ[ℤ]
        FreeAddCommGroup.of ((prod.snd : X' ⨯ Y' ⟶ Y').app c ((Limits.prod.map f g).app c p)) := by
    rw [NatTrans.comp_app, ← freeProdToTensor_app_of]
    rfl
  have hrhs : ((freeProdToTensor X Y ≫
      ((T).map (Functor.whiskerRight f AddCommGrpCat.free)).app (Y ⋙ AddCommGrpCat.free) ≫
      ((T).obj (X' ⋙ AddCommGrpCat.free)).map (Functor.whiskerRight g AddCommGrpCat.free)).app c)
        (FreeAddCommGroup.of p) =
      FreeAddCommGroup.of (f.app c ((prod.fst : X ⨯ Y ⟶ X).app c p)) ⊗ₜ[ℤ]
        FreeAddCommGroup.of (g.app c ((prod.snd : X ⨯ Y ⟶ Y).app c p)) := by
    rw [NatTrans.comp_app, NatTrans.comp_app]
    -- Applying `freeProdToTensor`, `objectwiseTensor.map_app_app_tmul`, and `obj_map_app_tmul`
    -- on `FreeAddCommGroup.of p`.
    rfl
  exact hlhs.trans ((congrArg₂ (fun a b ↦ FreeAddCommGroup.of a ⊗ₜ[ℤ] FreeAddCommGroup.of b)
    h₁ h₂).trans hrhs.symm)

/-- The natural isomorphism `ℤ[X × Y] ≅ ℤ[X] ⊗ ℤ[Y]`. -/
noncomputable def freeProdToTensorIso (X Y : C ⥤ Type w) :
    (X ⨯ Y) ⋙ AddCommGrpCat.free ≅
      ((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free) :=
  NatIso.ofComponents (fun c ↦
    let invHom : (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c ⟶
        ((X ⨯ Y) ⋙ AddCommGrpCat.free).obj c :=
      AddCommGrpCat.ofHom <| (TensorProduct.lift <|
        (FreeAddCommGroup.lift fun x ↦
          (FreeAddCommGroup.lift fun y ↦
            FreeAddCommGroup.of
              ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y))).toIntLinearMap)
        |>.toIntLinearMap).toAddMonoidHom
    { hom := (freeProdToTensor X Y).app c
      inv := invHom
      hom_inv_id := AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun p ↦ by
        have hp : (FunctorToTypes.binaryProductIso X Y).hom.app c p =
            ((prod.fst : X ⨯ Y ⟶ X).app c p, (prod.snd : X ⨯ Y ⟶ Y).app c p) :=
          Prod.ext
            (congrArg (fun α : X ⨯ Y ⟶ X ↦ α.app c p)
              (FunctorToTypes.binaryProductIso_hom_comp_fst X Y))
            (congrArg (fun α : X ⨯ Y ⟶ Y ↦ α.app c p)
              (FunctorToTypes.binaryProductIso_hom_comp_snd X Y))
        have hinv : (FunctorToTypes.binaryProductIso X Y).inv.app c
            ((prod.fst : X ⨯ Y ⟶ X).app c p, (prod.snd : X ⨯ Y ⟶ Y).app c p) = p := by
          rw [← hp]
          exact congrArg (fun α : X ⨯ Y ⟶ X ⨯ Y ↦ α.app c p)
            (FunctorToTypes.binaryProductIso X Y).hom_inv_id
        -- Evaluating `freeProdToTensor ≫ invHom` on `of p` yields `of (inv (fst p, snd p))`.
        exact congrArg FreeAddCommGroup.of hinv
      inv_hom_id := AddCommGrpCat.hom_ext <| AddMonoidHom.toIntLinearMap_injective <|
        TensorProduct.ext <| LinearMap.toAddMonoidHom_injective <|
          FreeAddCommGroup.lift_ext _ _ fun x ↦ LinearMap.toAddMonoidHom_injective <|
            FreeAddCommGroup.lift_ext _ _ fun y ↦
              -- Evaluating `invHom ≫ freeProdToTensor` on `of x ⊗ₜ of y` yields
              -- `of (fst (inv (x, y))) ⊗ₜ of (snd (inv (x, y)))`.
              congrArg₂ (fun u v ↦ FreeAddCommGroup.of u ⊗ₜ[ℤ] FreeAddCommGroup.of v)
                (FunctorToTypes.binaryProductIso_inv_comp_fst_apply X Y c (x, y))
                (FunctorToTypes.binaryProductIso_inv_comp_snd_apply X Y c (x, y)) })
    (fun f ↦ (freeProdToTensor X Y).naturality f)

@[simp]
lemma freeProdToTensorIso_hom (X Y : C ⥤ Type w) :
    (freeProdToTensorIso X Y).hom = freeProdToTensor X Y := by
  rfl

/-- On pure tensors of generators, the inverse of `freeProdToTensorIso` sends `[x] ⊗ [y]` to
the generator of the corresponding pair in `(X ⨯ Y)(c)`. -/
@[simp]
lemma freeProdToTensorIso_inv_app_tmul (X Y : C ⥤ Type w) (c : C) (x : X.obj c) (y : Y.obj c) :
    (freeProdToTensorIso X Y).inv.app c
      (FreeAddCommGroup.of x ⊗ₜ[ℤ] FreeAddCommGroup.of y) =
      FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).inv.app c (x, y)) := by
  rfl

/-- The natural morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` is an isomorphism. -/
instance isIso_freeProdToTensor (X Y : C ⥤ Type w) : IsIso (freeProdToTensor X Y) := by
  rw [← freeProdToTensorIso_hom]
  infer_instance

end Functor

namespace Subfunctor

/-- A generator `[x]` with `x ∈ U(c)` vanishes in the relative free abelian functor
`(ℤ[V] / ℤ[U])(c)`. -/
lemma cokernel_π_free_app_of_mem {V : C ⥤ Type w} (U : Subfunctor V) {c : C} {x : V.obj c}
    (hx : x ∈ U.obj c) :
    (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c (FreeAddCommGroup.of x) = 0 :=
  -- `(whiskerRight U.ι free).app c (of ⟨x, hx⟩)` is `of x` (`FreeAddCommGroup.map_of_apply`).
  congrArg (fun α ↦ α.app c (FreeAddCommGroup.of ⟨x, hx⟩))
    (cokernel.condition (Functor.whiskerRight U.ι AddCommGrpCat.free))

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
    -- On `of ⟨p, hp⟩`, the composite evaluates to `π_U (of (fst p)) ⊗ₜ π_W (of (snd p))`.
    rcases hp with hU | hW
    · exact (congrArg (· ⊗ₜ[ℤ] _) (cokernel_π_free_app_of_mem U hU)).trans
        (TensorProduct.zero_tmul _ _)
    · exact (congrArg (_ ⊗ₜ[ℤ] ·) (cokernel_π_free_app_of_mem W hW)).trans
        (TensorProduct.tmul_zero _ _)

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
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) :=
  congrArg (fun α ↦ α.app c (FreeAddCommGroup.of p)) (π_relFreeProdToTensor U W)

end Subfunctor

end CategoryTheory
