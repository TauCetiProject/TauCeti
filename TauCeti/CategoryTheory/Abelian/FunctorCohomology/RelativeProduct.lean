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

private lemma free_hom_ext {α : Type w} {M : AddCommGrpCat.{w}}
    {f g : AddCommGrpCat.free.obj α ⟶ M}
    (h : ∀ x : α, f (FreeAddCommGroup.of x) = g (FreeAddCommGroup.of x)) : f = g :=
  AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ h

private lemma free_comp_apply {α : Type w} {M N : AddCommGrpCat.{w}}
    (f : AddCommGrpCat.free.obj α ⟶ M) (g : M ⟶ N) (x : α) :
    (f ≫ g) (FreeAddCommGroup.of x) = g (f (FreeAddCommGroup.of x)) :=
  ConcreteCategory.comp_apply f g (FreeAddCommGroup.of x)

@[simp]
private lemma addCommGrp_zero_apply {A B : AddCommGrpCat.{w}} (x : A) :
    (0 : A ⟶ B) x = 0 := by
  simp

@[simp]
private lemma whiskerRight_free_app_of {X Y : C ⥤ Type w} (f : X ⟶ Y) (c : C) (x : X.obj c) :
    (Functor.whiskerRight f AddCommGrpCat.free).app c (FreeAddCommGroup.of x) =
      FreeAddCommGroup.of (f.app c x) :=
  FreeAddCommGroup.map_of_apply x

@[simp]
private lemma comp_free_map_of (X : C ⥤ Type w) {c c' : C} (f : c ⟶ c') (x : X.obj c) :
    ((X ⋙ AddCommGrpCat.free).map f) (FreeAddCommGroup.of x) =
      FreeAddCommGroup.of (X.map f x) :=
  FreeAddCommGroup.map_of_apply x

private lemma free_tmul_eq {X Y : C ⥤ Type w} {c : C} {x₁ x₂ : X.obj c} {y₁ y₂ : Y.obj c}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (FreeAddCommGroup.of x₁ ⊗ₜ[ℤ] FreeAddCommGroup.of y₁ :
      (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c) =
    FreeAddCommGroup.of x₂ ⊗ₜ[ℤ] FreeAddCommGroup.of y₂ := by
  subst hx; subst hy; rfl

namespace Functor

/-- For functors `X, Y : C ⥤ Type w`, the natural morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` sending
`[p]` to `[fst p] ⊗ [snd p]`. -/
noncomputable def freeProdToTensor (X Y : C ⥤ Type w) :
    (X ⨯ Y) ⋙ AddCommGrpCat.free ⟶
      ((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free) where
  app c := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun p ↦
    FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
      FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p)
  naturality c₁ c₂ f := free_hom_ext fun p ↦ by
    -- `FreeAddCommGroup (X.obj c)` vs `↑((X ⋙ AddCommGrpCat.free).obj c)` prevents `simp`
    -- from rewriting `free_comp_apply` under `implicit` transparency.
    have h₁ := NatTrans.naturality_apply (prod.fst : X ⨯ Y ⟶ X) f p
    have h₂ := NatTrans.naturality_apply (prod.snd : X ⨯ Y ⟶ Y) f p
    refine (free_comp_apply _ _ p).trans ?_
    rw [comp_free_map_of]
    refine (FreeAddCommGroup.lift_apply_of _ _).trans ?_
    refine (free_tmul_eq h₁ h₂).trans ?_
    symm
    refine (free_comp_apply _ _ p).trans ((congrArg _ (FreeAddCommGroup.lift_apply_of _ p)).trans
      ((objectwiseTensor.obj_obj_map_tmul _ _ f _ _).trans
        (congrArg₂ (· ⊗ₜ[ℤ] ·) (comp_free_map_of X f _) (comp_free_map_of Y f _))))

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
  refine free_hom_ext fun p ↦ ?_
  have h₁ : (prod.fst : X' ⨯ Y' ⟶ X').app c ((Limits.prod.map f g).app c p) =
      f.app c ((prod.fst : X ⨯ Y ⟶ X).app c p) :=
    ConcreteCategory.congr_hom (congr_app (Limits.prod.map_fst f g) c) p
  have h₂ : (prod.snd : X' ⨯ Y' ⟶ Y').app c ((Limits.prod.map f g).app c p) =
      g.app c ((prod.snd : X ⨯ Y ⟶ Y).app c p) :=
    ConcreteCategory.congr_hom (congr_app (Limits.prod.map_snd f g) c) p
  simp only [NatTrans.comp_app]
  -- `FreeAddCommGroup (X.obj c)` vs `↑((X ⋙ AddCommGrpCat.free).obj c)` blocks `simp` here.
  refine (free_comp_apply _ _ p).trans ?_
  rw [whiskerRight_free_app_of, freeProdToTensor_app_of]
  refine (congrArg₂ (· ⊗ₜ[ℤ] ·) (congrArg FreeAddCommGroup.of h₁)
    (congrArg FreeAddCommGroup.of h₂)).trans ?_
  symm
  rw [free_comp_apply, ConcreteCategory.comp_apply, freeProdToTensor_app_of]
  exact (tensor_map_app_tmul _ _ c _ _).trans
    (congrArg₂ (· ⊗ₜ[ℤ] ·) (whiskerRight_free_app_of f c _) (whiskerRight_free_app_of g c _))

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
  free_hom_ext fun p ↦ by
    have hm : (AddCommGrpCat.free.mapIso ((FunctorToTypes.binaryProductIso X Y).app c)).hom
        (FreeAddCommGroup.of p) =
        FreeAddCommGroup.of ((FunctorToTypes.binaryProductIso X Y).hom.app c p) :=
      FreeAddCommGroup.map_of_apply p
    -- `simp` cannot match `free_comp_apply` across `((X ⨯ Y) ⋙ free).obj c`.
    simp only [freeProdToTensorObjIso, Iso.trans_hom]
    rw [free_comp_apply, hm, freeProdToTensor_app_of]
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
  rw [NatTrans.comp_app, free_comp_apply, whiskerRight_free_app_of, NatTrans.app_zero] at h
  -- `Subfunctor.ι_app` exposes `TypeCat.ofHom`, and `getColimitCocone` is not exposed, so
  -- `addCommGrp_zero_apply` must be applied explicitly.
  have h' : (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
      (FreeAddCommGroup.of x) =
      (0 : (U.toFunctor ⋙ AddCommGrpCat.free).obj c ⟶
        (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).obj c)
        (FreeAddCommGroup.of ⟨x, hx⟩) := by
    simpa only [Subfunctor.ι_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using h
  exact h'.trans (addCommGrp_zero_apply _)

private lemma freeProdToTensor_comp_cokernel_π_app_of {V X : C ⥤ Type w}
    (U : Subfunctor V) (W : Subfunctor X) (c : C) (p : (V ⨯ X).obj c) :
    (Functor.freeProdToTensor V X ≫
      ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
        (X ⋙ AddCommGrpCat.free) ≫
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))).app c
      (FreeAddCommGroup.of p) =
      ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
      ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) := by
  rw [NatTrans.comp_app, NatTrans.comp_app, free_comp_apply,
    ConcreteCategory.comp_apply, Functor.freeProdToTensor_app_of]
  exact tensor_map_app_tmul _ _ c _ _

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
    refine free_hom_ext fun ⟨p, hp⟩ ↦ ?_
    rw [NatTrans.comp_app, free_comp_apply]
    have hm : (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free).app c (FreeAddCommGroup.of ⟨p, hp⟩) = FreeAddCommGroup.of p :=
      FreeAddCommGroup.map_of_apply
        (⟨p, hp⟩ : (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).obj c)
    rw [hm, freeProdToTensor_comp_cokernel_π_app_of, NatTrans.app_zero]
    -- `FreeAddCommGroup (V.obj c)` vs `↑((V ⋙ AddCommGrpCat.free).obj c)` blocks `rw`/`simp`.
    refine Eq.trans ?_ (addCommGrp_zero_apply _).symm
    rcases hp with hU | hW
    · rw [cokernel_π_free_app_of_eq_zero_of_mem U hU]
      exact TensorProduct.zero_tmul _ _
    · rw [cokernel_π_free_app_of_eq_zero_of_mem W hW]
      exact TensorProduct.tmul_zero _ _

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
  rw [NatTrans.comp_app, free_comp_apply] at h
  exact h.trans (freeProdToTensor_comp_cokernel_π_app_of U W c p)

end Subfunctor

end CategoryTheory
