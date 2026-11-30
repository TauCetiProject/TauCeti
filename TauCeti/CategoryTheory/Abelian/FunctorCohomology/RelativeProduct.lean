/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.FunctorTensor

import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Products of free and relative free abelian functors

For functors `X, Y : C ⥤ Type w`, `CategoryTheory.Functor.freeProd X Y` is the natural
isomorphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` sending `[p]` to `[fst p] ⊗ [snd p]`, where `⊗` is
`CategoryTheory.objectwiseTensor`. For subfunctors `U` of `V` and `W` of `X`,
`CategoryTheory.Subfunctor.relFreeProd U W` is the induced morphism
`ℤ[V × X] / ℤ[U × X ∪ V × W] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[(v, x)]` to `[v] ⊗ [x]`.

## Main definitions and results

* `CategoryTheory.Functor.freeProd`, `freeProd_app_of`, `freeProd_naturality`, `isIso_freeProd`:
  the natural isomorphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` and its value on generators.
* `CategoryTheory.Subfunctor.relFreeProd`, `π_relFreeProd`, `relFreeProd_app_of`: the induced map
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
noncomputable def freeProd (X Y : C ⥤ Type w) :
    (X ⨯ Y) ⋙ AddCommGrpCat.free ⟶
      ((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free) where
  app c := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun p ↦
    FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
      FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p)
  naturality _ _ f := AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun p ↦
    congrArg₂ (fun a b ↦ FreeAddCommGroup.of a ⊗ₜ[ℤ] FreeAddCommGroup.of b)
      (NatTrans.naturality_apply (prod.fst : X ⨯ Y ⟶ X) f p)
      (NatTrans.naturality_apply (prod.snd : X ⨯ Y ⟶ Y) f p)

@[simp]
lemma freeProd_app_of (X Y : C ⥤ Type w) (c : C) (p : (X ⨯ Y).obj c) :
    (freeProd X Y).app c (FreeAddCommGroup.of p) =
      FreeAddCommGroup.of ((prod.fst : X ⨯ Y ⟶ X).app c p) ⊗ₜ[ℤ]
        FreeAddCommGroup.of ((prod.snd : X ⨯ Y ⟶ Y).app c p) := by
  rfl

/-- `freeProd` is natural in both factors. -/
lemma freeProd_naturality {X X' Y Y' : C ⥤ Type w} (f : X ⟶ X') (g : Y ⟶ Y') :
    Functor.whiskerRight (Limits.prod.map f g) AddCommGrpCat.free ≫ freeProd X' Y' =
      freeProd X Y ≫
        ((T).map (Functor.whiskerRight f AddCommGrpCat.free)).app (Y ⋙ AddCommGrpCat.free) ≫
        ((T).obj (X' ⋙ AddCommGrpCat.free)).map (Functor.whiskerRight g AddCommGrpCat.free) := by
  ext c : 2
  exact AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun p ↦
    congrArg₂ (fun a b ↦ FreeAddCommGroup.of a ⊗ₜ[ℤ] FreeAddCommGroup.of b)
      (congrArg (fun α : X ⨯ Y ⟶ X' ↦ α.app c p) (Limits.prod.map_fst f g))
      (congrArg (fun α : X ⨯ Y ⟶ Y' ↦ α.app c p) (Limits.prod.map_snd f g))

/-- The natural morphism `ℤ[X × Y] ⟶ ℤ[X] ⊗ ℤ[Y]` is an isomorphism. -/
instance isIso_freeProd (X Y : C ⥤ Type w) : IsIso (freeProd X Y) := by
  have h : ∀ c, IsIso ((freeProd X Y).app c) := fun c ↦ by
    let e : (X ⨯ Y).obj c ≃ X.obj c × Y.obj c :=
      (PreservesLimitPair.iso ((evaluation C (Type w)).obj c) X Y ≪≫
        Types.binaryProductIso (X.obj c) (Y.obj c)).toEquiv
    have he : ∀ p, e p = ((prod.fst : X ⨯ Y ⟶ X).app c p, (prod.snd : X ⨯ Y ⟶ Y).app c p) :=
      fun p ↦ Prod.ext
        (congrArg (fun α : (X ⨯ Y).obj c ⟶ X.obj c ↦ α p)
          (prodComparison_fst ((evaluation C (Type w)).obj c) X Y))
        (congrArg (fun α : (X ⨯ Y).obj c ⟶ Y.obj c ↦ α p)
          (prodComparison_snd ((evaluation C (Type w)).obj c) X Y))
    let invHom : (((T).obj (X ⋙ AddCommGrpCat.free)).obj (Y ⋙ AddCommGrpCat.free)).obj c ⟶
        ((X ⨯ Y) ⋙ AddCommGrpCat.free).obj c :=
      AddCommGrpCat.ofHom <| (TensorProduct.lift <|
        (FreeAddCommGroup.lift fun x ↦
          (FreeAddCommGroup.lift fun y ↦
            FreeAddCommGroup.of (e.symm (x, y))).toIntLinearMap).toIntLinearMap).toAddMonoidHom
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · exact AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun p ↦
        congrArg FreeAddCommGroup.of ((congrArg e.symm (he p).symm).trans (e.symm_apply_apply p))
    · refine AddCommGrpCat.hom_ext <| AddMonoidHom.toIntLinearMap_injective <|
        TensorProduct.ext <| LinearMap.toAddMonoidHom_injective <|
          FreeAddCommGroup.lift_ext _ _ fun x ↦ LinearMap.toAddMonoidHom_injective <|
            FreeAddCommGroup.lift_ext _ _ fun y ↦ ?_
      have hxy : ((prod.fst : X ⨯ Y ⟶ X).app c (e.symm (x, y)),
          (prod.snd : X ⨯ Y ⟶ Y).app c (e.symm (x, y))) = (x, y) :=
        (he _).symm.trans (e.apply_symm_apply (x, y))
      exact congrArg₂ (fun u v ↦ FreeAddCommGroup.of u ⊗ₜ[ℤ] FreeAddCommGroup.of v)
        (Prod.ext_iff.mp hxy).left (Prod.ext_iff.mp hxy).right
  exact NatIso.isIso_of_isIso_app (freeProd X Y)

end Functor

namespace Subfunctor

/-- For subfunctors `U` of `V` and `W` of `X`, the induced morphism
`ℤ[V × X] / ℤ[U × X ∪ V × W] ⟶ (ℤ[V] / ℤ[U]) ⊗ (ℤ[X] / ℤ[W])` sending `[(v, x)]` to `[v] ⊗ [x]`. -/
noncomputable def relFreeProd {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X) :
    cokernel (Functor.whiskerRight
      (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
      AddCommGrpCat.free) ⟶
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).obj
        (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  cokernel.desc _
    (Functor.freeProd V X ≫
      ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
        (X ⋙ AddCommGrpCat.free) ≫
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))) <| by
    ext c : 2
    refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun ⟨p, hp⟩ ↦ ?_
    rcases hp with hU | hW
    · have h0 : (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
          (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p)) = 0 :=
        congrArg (fun α ↦ α.app c (FreeAddCommGroup.of ⟨(prod.fst : V ⨯ X ⟶ V).app c p, hU⟩))
          (cokernel.condition (Functor.whiskerRight U.ι AddCommGrpCat.free))
      exact (congrArg (· ⊗ₜ[ℤ] _) h0).trans (TensorProduct.zero_tmul _ _)
    · have h0 : (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
          (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p)) = 0 :=
        congrArg (fun α ↦ α.app c (FreeAddCommGroup.of ⟨(prod.snd : V ⨯ X ⟶ X).app c p, hW⟩))
          (cokernel.condition (Functor.whiskerRight W.ι AddCommGrpCat.free))
      exact (congrArg (_ ⊗ₜ[ℤ] ·) h0).trans (TensorProduct.tmul_zero _ _)

/-- Compatibility of `relFreeProd` with the cokernel projections. -/
@[simp]
lemma π_relFreeProd {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X) :
    cokernel.π (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free) ≫ relFreeProd U W =
      Functor.freeProd V X ≫
        ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
          (X ⋙ AddCommGrpCat.free) ≫
        ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
          (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  cokernel.π_desc _ _ _

/-- On generators, `relFreeProd U W` sends `[p]` to `[fst p] ⊗ [snd p]`. -/
@[simp]
lemma relFreeProd_app_of {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X)
    (c : C) (p : (V ⨯ X).obj c) :
    (relFreeProd U W).app c
      ((cokernel.π (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free)).app c (FreeAddCommGroup.of p)) =
      ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
      ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) :=
  congrArg (fun α ↦ α.app c (FreeAddCommGroup.of p)) (π_relFreeProd U W)

end Subfunctor

end CategoryTheory
