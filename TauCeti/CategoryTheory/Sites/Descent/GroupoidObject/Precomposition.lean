/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Discrete.Precomposition
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Map
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Precomposition
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The pseudofunctor of a restricted groupoid object

Let `G` be a groupoid object in presheaves of sets on `C` and `P : D ⥤ C` a functor. The restriction
along `P` of the pseudofunctor of `G` and the pseudofunctor of the restriction of `G` have the same
fibres and the same pullback functors, but not the same comparison isomorphisms by definition. This
file gives the strong transformation between them which is the identity on fibres.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.precompToPseudofunctor P G`: the strong transformation from
  the restriction of the pseudofunctor of `G` to the pseudofunctor of the restriction of `G`.
* `TauCeti.CategoryTheory.GroupoidObject.precompToPseudofunctorEquivalence P G`: it is an
  equivalence.
* `TauCeti.CategoryTheory.GroupoidObject.ofPresheafPrecompCompPrecompToPseudofunctorIso P G`: it is
  compatible with the inclusions of the sections of `X`.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public section

universe w' w v₁ v u₁ u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D] (P : D ⥤ C)
  (G : GroupoidObject.{w} C)

/-- The identity functor from the fibre of the restriction of `toPseudofunctor G` along `P` to the
fibre of `toPseudofunctor (G.precomp P)`. -/
@[expose]
def precompFiberFunctor (a : LocallyDiscrete Dᵒᵖ) :
    (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).obj a ⥤
      (toPseudofunctor.{w'} (G.precomp P)).obj a where
  obj x := ⟨x.as⟩
  map φ := ⟨φ.arr, φ.s_arr, φ.t_arr⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance isEquivalence_precompFiberFunctor (a : LocallyDiscrete Dᵒᵖ) :
    (precompFiberFunctor.{w'} P G a).IsEquivalence where
  faithful := ⟨fun {x y} _ _ h ↦ Fiber.Hom.ext (x := x) (y := y) (congrArg Fiber.Hom.arr h :)⟩
  full := ⟨fun φ ↦ ⟨⟨φ.arr, φ.s_arr, φ.t_arr⟩, rfl⟩⟩
  essSurj := ⟨fun x ↦ ⟨⟨x.as⟩, ⟨Iso.refl _⟩⟩⟩

variable {G} in
/-- The 2-morphisms of the pseudofunctor of `G` given by equalities of arrows are identity
arrows. -/
lemma toPseudofunctor_map₂_app_arr {a b : LocallyDiscrete Cᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctor.{w'} G).map₂ η).toNatTrans.app x).arr =
      G.e.app b.as (((toPseudofunctor.{w'} G).map f).toFunctor.obj x).as := by
  obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
  rw [Subsingleton.elim η (𝟙 f), PrelaxFunctor.map₂_id]
  exact toPseudofunctor_id_arr _

/-- The strong transformation from the restriction along `P` of the pseudofunctor of `G` to the
pseudofunctor of the restriction of `G`. It is the identity on fibres. -/
def precompToPseudofunctor :
    P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G) ⟶ toPseudofunctor.{w'} (G.precomp P) :=
  strongTransMk (precompFiberFunctor.{w'} P G)
    (fun _ _ f x ↦ toPseudofunctor_map_obj_as (P.op.toPseudofunctor.map f) x)
    (fun _ _ f _ _ φ ↦ toPseudofunctor_map_map_arr (P.op.toPseudofunctor.map f) φ)
    (fun a x ↦
      have h := toPseudofunctor_map₂_app_arr (G := G) (P.op.toPseudofunctor.mapId a).hom x
      (toPseudofunctor_comp_arr_of_left _ h).trans <|
        (toPseudofunctor_mapId_hom_app_arr _).trans <| congrArg _ (as_eq_of_arr_eq h).symm)
    (fun _ _ _ f g x ↦
      have h := toPseudofunctor_map₂_app_arr (G := G) (P.op.toPseudofunctor.mapComp f g).hom x
      (toPseudofunctor_comp_arr_of_left _ h).trans <|
        (toPseudofunctor_mapComp_hom_app_arr _ _ _).trans <| congrArg _ (as_eq_of_arr_eq h).symm)

/-- The strong transformation `precompToPseudofunctor` keeps the underlying section of `X`. -/
@[simp]
lemma precompToPseudofunctor_app_obj_as (a : LocallyDiscrete Dᵒᵖ)
    (x : (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).obj a) :
    (((precompToPseudofunctor.{w'} P G).app a).toFunctor.obj x).as = x.as :=
  (rfl)

/-- The strong transformation `precompToPseudofunctor` keeps the underlying section of `R`. -/
@[simp]
lemma precompToPseudofunctor_app_map_arr (a : LocallyDiscrete Dᵒᵖ)
    {x y : (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).obj a} (φ : x ⟶ y) :
    (((precompToPseudofunctor.{w'} P G).app a).toFunctor.map φ).arr = φ.arr :=
  (rfl)

instance isEquivalence_precompToPseudofunctor_app (a : LocallyDiscrete Dᵒᵖ) :
    ((precompToPseudofunctor.{w'} P G).app a).toFunctor.IsEquivalence :=
  isEquivalence_precompFiberFunctor P G a

/-- The restriction along `P` of the pseudofunctor of `G` is equivalent to the pseudofunctor of the
restriction of `G`. It is exposed so that the values of its inverse can be compared with those of
the chosen quasi-inverses of the fibre functors. -/
@[expose]
noncomputable def precompToPseudofunctorEquivalence :
    Bicategory.Equivalence (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G))
      (toPseudofunctor.{w'} (G.precomp P)) :=
  (precompToPseudofunctor.{w'} P G).equivalenceOfIsEquivalence

/-- The equivalence `precompToPseudofunctorEquivalence` is given by `precompToPseudofunctor`. -/
@[simp]
lemma precompToPseudofunctorEquivalence_hom :
    (precompToPseudofunctorEquivalence.{w'} P G).hom = precompToPseudofunctor.{w'} P G :=
  (rfl)

/-- The naturality isomorphisms of `precompToPseudofunctor` are identity arrows. -/
lemma precompToPseudofunctor_naturality_hom_app_arr {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b)
    (x : (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).obj a) :
    (((precompToPseudofunctor.{w'} P G).naturality f).hom.toNatTrans.app x).arr =
      G.e.app (P.op.obj b.as) (G.X.map (P.op.map f.as) x.as) :=
  (strongTransMk_naturality_hom_toNatTrans_app_arr _ _ _ _ _ f x).trans
    (congrArg _ (toPseudofunctor_map_obj_as (P.op.toPseudofunctor.map f) x))

/-- **Restriction commutes with the inclusion of the objects.** The strong transformation
`precompToPseudofunctor` sends the restriction along `P` of the inclusion of the sections of `X` in
the pseudofunctor of `G` to the inclusion for the restriction of `G`. -/
def ofPresheafPrecompCompPrecompToPseudofunctorIso :
    ofPresheafPrecomp.{w'} P G.X ≫ P.op.toPseudofunctor.whiskerLeft (ofObjects G) ≫
      precompToPseudofunctor P G ≅ ofObjects (G.precomp P) := by
  refine StrongTrans.isoMk (fun a ↦ Cat.Hom.isoMk (NatIso.ofComponents
    (fun x ↦ Iso.refl (⟨ofPresheaf.objEquiv a.as x⟩ : Fiber.{w'} (G.precomp P) a.as))
    fun φ ↦ (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦
      Fiber.hom_ext <| (toPseudofunctor_comp_arr_of_left _ rfl).trans <| Eq.trans ?_
        (toPseudofunctor_comp_arr_of_right _ (toPseudofunctor_map_map_arr_of_eq f rfl)).symm)
  · exact Fiber.hom_ext ((ofObjectsFunctor_map_arr (G := G) _).trans
      (ofObjectsFunctor_map_arr (G := G.precomp P) φ).symm)
  · -- the naturality isomorphisms of all four strong transformations are identity arrows
    refine (ofObjects_naturality_hom_app_arr (G := G.precomp P) f x).trans (Eq.symm ?_)
    rw [StrongTrans.comp_naturality_hom_app]
    refine (toPseudofunctor_comp_arr_of_left (G := G.precomp P) _
      (ofObjectsFunctor_map_arr (G := G) _)).trans ?_
    rw [StrongTrans.comp_naturality_hom_app]
    refine (toPseudofunctor_comp_arr_of_left (G := G.precomp P) _
      (ofObjects_naturality_hom_app_arr (G := G) (P.op.toPseudofunctor.map f) _)).trans ?_
    exact precompToPseudofunctor_naturality_hom_app_arr P G f _

end TauCeti.CategoryTheory.GroupoidObject
