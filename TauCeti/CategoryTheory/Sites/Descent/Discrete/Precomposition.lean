/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-!
# The discrete pseudofunctor of a restricted presheaf

Let `F` be a presheaf of types on `C` and `P : D ⥤ C` a functor. The discrete pseudofunctor of the
restriction `P.op ⋙ F` and the restriction along `P` of the discrete pseudofunctor of `F` have the
same fibres and the same pullback functors. This file gives the strong transformation between them
which is the identity on fibres.

## Main declarations

* `CategoryTheory.Pseudofunctor.ofPresheafPrecomp P F`: the strong transformation from
  `ofPresheaf (P.op ⋙ F)` to the restriction of `ofPresheaf F` along `P`.
* `CategoryTheory.Pseudofunctor.ofPresheafPrecompNatIso P α`: its naturality in `F`.
* `CategoryTheory.Pseudofunctor.ofPresheafMapCompPrecompIso`: a morphism to the restriction of a
  pseudofunctor which is compatible with morphisms from presheaves is compatible with their
  composites with morphisms of presheaves.
-/

public section

universe w' w v₁ v u₁ u

open Opposite

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]

/-- The fibres of the restriction along `P` of the discrete pseudofunctor of `F` are discrete. -/
instance isDiscrete_toPseudofunctor_comp_ofPresheaf_obj (P : D ⥤ C) (F : Cᵒᵖ ⥤ Type w)
    (a : LocallyDiscrete Dᵒᵖ) :
    IsDiscrete ((P.op.toPseudofunctor.comp (ofPresheaf.{w'} F)).obj a) :=
  isDiscrete_ofPresheaf_obj F (P.op.toPseudofunctor.obj a)

/-- The strong transformation from the discrete pseudofunctor of the restriction of `F` along `P` to
the restriction of the discrete pseudofunctor of `F`. It is the identity on fibres. -/
@[expose]
def ofPresheafPrecomp (P : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) : StrongTrans (ofPresheaf.{w'} (P.op ⋙ F))
    (P.op.toPseudofunctor.comp (ofPresheaf.{w'} F)) where
  app a := 𝟙 ((ofPresheaf.{w'} (P.op ⋙ F)).obj a)
  naturality _ := Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ Subsingleton.elim _ _)
  naturality_naturality _ := by ext; exact Subsingleton.elim _ _
  naturality_id _ := by ext; exact Subsingleton.elim _ _
  naturality_comp _ _ := by ext; exact Subsingleton.elim _ _

/-- The strong transformation `ofPresheafPrecomp` keeps the underlying element. It is not a
`simp` lemma because `simp` rewrites `P.op.obj U` in its left-hand side. -/
lemma ofPresheaf.objEquiv_ofPresheafPrecomp_app_toFunctor_obj (P : D ⥤ C) (F : Cᵒᵖ ⥤ Type w)
    {U : Dᵒᵖ} (x : (ofPresheaf.{w'} (P.op ⋙ F)).obj (.mk U)) :
    ofPresheaf.objEquiv (P.op.obj U) (((ofPresheafPrecomp P F).app (.mk U)).toFunctor.obj x) =
      ofPresheaf.objEquiv U x :=
  rfl

open scoped StrongTrans in
/-- The strong transformations `ofPresheafPrecomp P F` are natural in the presheaf `F`. -/
def ofPresheafPrecompNatIso (P : D ⥤ C) {F F' : Cᵒᵖ ⥤ Type w} (α : F ⟶ F') :
    Iso (C := ofPresheaf.{w'} (P.op ⋙ F) ⟶ P.op.toPseudofunctor.comp (ofPresheaf.{w'} F'))
      ((ofPresheafMap (P.op.whiskerLeft α)).vcomp (ofPresheafPrecomp P F'))
      ((ofPresheafPrecomp P F).vcomp (P.op.toPseudofunctor.whiskerLeft (ofPresheafMap α))) :=
  StrongTrans.isoMk
    (fun a ↦ Cat.Hom.isoMk (NatIso.ofComponents
      (fun x ↦ Iso.refl (((ofPresheafMap α).app (P.op.toPseudofunctor.obj a)).toFunctor.obj x))
      (fun _ ↦ (isDiscrete_toPseudofunctor_comp_ofPresheaf_obj P F' a).subsingleton _ _
        |>.elim _ _)))
    (fun _ ↦ by ext; exact Subsingleton.elim _ _)

open Bicategory in
/-- The pasting of three squares which commute up to isomorphism, in any bicategory. -/
private def pasteIso {B : Type*} [Bicategory B] {V' X' H' V₁ X₁ V₂ K : B} {v' : V' ⟶ X'}
    {π' : X' ⟶ H'} {b : H' ⟶ K} {q : X' ⟶ X₁} {r : X₁ ⟶ V₂} {W : V₂ ⟶ K} {u : V' ⟶ V₁}
    {v₁ : V₁ ⟶ X₁} {X₂ : B} {r' : V₁ ⟶ X₂} {v₂ : X₂ ⟶ V₂} (e : π' ≫ b ≅ q ≫ r ≫ W)
    (i : v' ≫ q ≅ u ≫ v₁) (j : v₁ ≫ r ≅ r' ≫ v₂) : (v' ≫ π') ≫ b ≅ u ≫ r' ≫ v₂ ≫ W :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso j W ≪≫ α_ _ _ _)

open scoped Bicategory StrongTrans in
/-- Let `b : H' ⟶ P^*H` be compatible with morphisms `π' : X' ⟶ H'` and `π : X ⟶ H` from presheaves,
through `q : X' ⟶ P^*X`. If `v' : V' ⟶ X'` and `v : V ⟶ X` are compatible with `q` through
`u : V' ⟶ P^*V`, then `b` is compatible with the composites `V' ⟶ H'` and `V ⟶ H`. -/
def ofPresheafMapCompPrecompIso {P : D ⥤ C} {X V : Cᵒᵖ ⥤ Type w} {X' V' : Dᵒᵖ ⥤ Type w}
    {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}} {H' : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{w, max w w'}}
    {π' : ofPresheaf.{w'} X' ⟶ H'} {b : H' ⟶ P.op.toPseudofunctor.comp H}
    {π : ofPresheaf.{w'} X ⟶ H} {q : X' ⟶ P.op ⋙ X}
    (e : π' ≫ b ≅ ofPresheafMap.{w'} q ≫ ofPresheafPrecomp.{w'} P X ≫
      P.op.toPseudofunctor.whiskerLeft π)
    {v' : V' ⟶ X'} {v : V ⟶ X} {u : V' ⟶ P.op ⋙ V} (w : v' ≫ q = u ≫ P.op.whiskerLeft v) :
    (ofPresheafMap.{w'} v' ≫ π') ≫ b ≅ ofPresheafMap.{w'} u ≫ ofPresheafPrecomp.{w'} P V ≫
      P.op.toPseudofunctor.whiskerLeft (ofPresheafMap.{w'} v ≫ π) :=
  -- The types are given because unification does not find the composites among the values of
  -- `ofPresheafMap`, whose type is written `StrongTrans _ _` and not as a hom of the bicategory.
  let a : ofPresheaf.{w'} V' ⟶ ofPresheaf.{w'} X' := ofPresheafMap.{w'} v'
  let c : ofPresheaf.{w'} X' ⟶ ofPresheaf.{w'} (P.op ⋙ X) := ofPresheafMap.{w'} q
  let d : ofPresheaf.{w'} V' ⟶ ofPresheaf.{w'} (P.op ⋙ V) := ofPresheafMap.{w'} u
  let f : ofPresheaf.{w'} (P.op ⋙ V) ⟶ ofPresheaf.{w'} (P.op ⋙ X) :=
    ofPresheafMap.{w'} (P.op.whiskerLeft v)
  let r : ofPresheaf.{w'} (P.op ⋙ X) ⟶ _ := ofPresheafPrecomp.{w'} P X
  let r' : ofPresheaf.{w'} (P.op ⋙ V) ⟶ _ := ofPresheafPrecomp.{w'} P V
  let v₁ : ofPresheaf.{w'} V ⟶ ofPresheaf.{w'} X := ofPresheafMap.{w'} v
  let v₂ := P.op.toPseudofunctor.whiskerLeft v₁
  let W := P.op.toPseudofunctor.whiskerLeft π
  let i : a ≫ c ≅ d ≫ f := ofPresheafMapCompIsoOfEq.{w'} w
  let j : f ≫ r ≅ r' ≫ v₂ := ofPresheafPrecompNatIso.{w'} P v
  let k : v₂ ≫ W ≅ P.op.toPseudofunctor.whiskerLeft (v₁ ≫ π) := Iso.refl _
  let z : (a ≫ π') ≫ b ≅ d ≫ r' ≫ v₂ ≫ W := pasteIso e i j
  z ≪≫ Bicategory.whiskerLeftIso d (Bicategory.whiskerLeftIso r' k)

end CategoryTheory.Pseudofunctor
