/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup.Functoriality
public import TauCeti.CategoryTheory.Sites.Descent.Banding

/-!
# The automorphism groups of a banded pseudofunctor

An `A`-banding of a pseudofunctor `F` on a site identifies the sections `A(U)` with the automorphism
group of every object of the fibre of `F` over `U`, compatibly with pullback. This file reads the
banding as an isomorphism from the restriction of `A` to the slice category `Over U` to the presheaf
of automorphism groups of an object `x` over `U`
(`CategoryTheory.Pseudofunctor.AbelianBanding.automorphismPresheafIso`). The isomorphism is
compatible with isomorphisms of objects and with strong transformations compatible with a morphism
of bands.

The coefficients are written multiplicatively and lifted to the universe of the morphisms of the
fibres (`CategoryTheory.Sheaf.bandPresheaf`).

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Definition 31.1
-/

public section

universe w t v u' u

open CategoryTheory Bicategory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Sheaf

/-- The restriction to `Over U` of a sheaf of abelian groups `A`, as a presheaf of multiplicative
groups with sections lifted to the universe `max w t`. -/
-- The body is exposed so that its sections are `ULift (Multiplicative (A T))`.
@[expose]
def bandPresheaf (A : Sheaf J AddCommGrpCat.{w}) (U : C) : (Over U)ᵒᵖ ⥤ GrpCat.{max w t} :=
  (Over.forget U).op ⋙ A.obj ⋙ AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat ⋙
    GrpCat.uliftFunctor.{t, w}

/-- The restriction maps of `bandPresheaf A U` are those of `A`. -/
@[simp]
lemma bandPresheaf_map_apply (A : Sheaf J AddCommGrpCat.{w}) (U : C) {T T' : (Over U)ᵒᵖ}
    (f : T ⟶ T') (a : ULift.{t} (Multiplicative (A.obj.obj (op T.unop.left)))) :
    (bandPresheaf.{w, t} A U).map f a =
      ULift.up (.ofAdd ((A.obj.map f.unop.left.op).hom a.down.toAdd)) :=
  rfl

/-- The map of restricted coefficients induced by a morphism of sheaves of abelian groups. -/
def bandPresheafMap {A B : Sheaf J AddCommGrpCat.{w}} (φ : A ⟶ B) (U : C) :
    bandPresheaf.{w, t} A U ⟶ bandPresheaf.{w, t} B U :=
  Functor.whiskerLeft (Over.forget U).op (Functor.whiskerRight φ.hom
    (AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat ⋙ GrpCat.uliftFunctor.{t, w}))

/-- The map `bandPresheafMap φ U` applies `φ` to sections. -/
@[simp]
lemma bandPresheafMap_app_apply {A B : Sheaf J AddCommGrpCat.{w}} (φ : A ⟶ B) (U : C)
    (T : (Over U)ᵒᵖ) (a : ULift.{t} (Multiplicative (A.obj.obj (op T.unop.left)))) :
    (bandPresheafMap.{w, t} φ U).app T a =
      ULift.up (.ofAdd ((φ.hom.app (op T.unop.left)).hom a.down.toAdd)) :=
  (rfl)

/-- The identity of a sheaf induces the identity on restricted coefficients. -/
@[simp]
lemma bandPresheafMap_id (A : Sheaf J AddCommGrpCat.{w}) (U : C) :
    bandPresheafMap.{w, t} (𝟙 A) U = 𝟙 _ :=
  (rfl)

/-- A composite of morphisms of sheaves induces the composite on restricted coefficients. -/
@[simp, reassoc]
lemma bandPresheafMap_comp {A B D : Sheaf J AddCommGrpCat.{w}} (φ : A ⟶ B) (ψ : B ⟶ D) (U : C) :
    bandPresheafMap.{w, t} (φ ≫ ψ) U = bandPresheafMap φ U ≫ bandPresheafMap ψ U :=
  (rfl)

end Sheaf

namespace Pseudofunctor

open Sheaf
open scoped StrongTrans

namespace AbelianBanding

variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max w t, u'}} {A B : Sheaf J AddCommGrpCat.{w}}
  (b : F.AbelianBanding J A) {U : C}

/-- **A banding identifies the automorphism groups with the band.** For an object `x` over `U`, the
restriction of `A` to `Over U` is isomorphic to the presheaf of automorphism groups of the pullbacks
of `x`. -/
noncomputable def automorphismPresheafIso (x : F.obj (.mk (op U))) :
    bandPresheaf.{w, t} A U ≅ F.automorphismPresheaf x :=
  NatIso.ofComponents
    (fun T ↦ MulEquiv.toGrpIso (MulEquiv.ulift.trans
      (b.mulEquiv T.unop.left ((F.map T.unop.hom.op.toLoc).toFunctor.obj x))))
    (fun {T T'} f ↦ automorphismPresheaf_obj_hom_ext fun a ↦ by
      refine Eq.trans ?_ (F.automorphismPresheaf_map_hom_eq_mapComp' x f _).symm
      refine Eq.trans ?_ (congrArg (fun p ↦ _ ≫ p ≫ _)
        (b.map_mulEquiv_hom f.unop.left _ a.down)).symm
      exact (b.inv_comp_mulEquiv_hom_comp ((Cat.Hom.toNatIso (F.mapComp' T.unop.hom.op.toLoc
        f.unop.left.op.toLoc T'.unop.hom.op.toLoc (by rw [← Over.w f.unop]; rfl))).symm.app x)
        _).symm)

/-- The isomorphism `automorphismPresheafIso` sends a section of the band to its band
automorphism. -/
@[simp]
lemma automorphismPresheafIso_hom_app_apply (x : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ)
    (a : ULift.{t} (Multiplicative (A.obj.obj (op T.unop.left)))) :
    (b.automorphismPresheafIso x).hom.app T a =
      b.mulEquiv T.unop.left ((F.map T.unop.hom.op.toLoc).toFunctor.obj x) a.down :=
  (rfl)

/-- The inverse of `automorphismPresheafIso` sends an automorphism to the section of the band which
gives it. -/
@[simp]
lemma automorphismPresheafIso_inv_app_apply (x : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ)
    (e : (F.automorphismPresheaf x).obj T) :
    (b.automorphismPresheafIso x).inv.app T e =
      ULift.up ((b.mulEquiv T.unop.left
        ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)).symm e) :=
  (rfl)

/-- The identifications of the band with the automorphism groups are compatible with isomorphisms of
objects. -/
@[reassoc]
theorem automorphismPresheafIso_hom_comp {x y : F.obj (.mk (op U))} (e : x ≅ y) :
    (b.automorphismPresheafIso x).hom ≫ (F.automorphismPresheafIso e).hom =
      (b.automorphismPresheafIso y).hom :=
  automorphismPresheaf_hom_ext fun T a ↦
    (F.automorphismPresheafIso_hom_app_hom e T _).trans
      (b.inv_comp_mulEquiv_hom_comp ((F.map T.unop.hom.op.toLoc).toFunctor.mapIso e) a.down)

/-- **Naturality in the banded pseudofunctor.** A strong transformation compatible with a morphism
`φ` of bands induces `φ` on automorphism groups. -/
@[reassoc]
theorem automorphismPresheafIso_hom_comp_automorphismPresheafMap (bG : G.AbelianBanding J B)
    (φ : A ⟶ B) (η : F ⟶ G) [BandCompatible φ b bG η] (x : F.obj (.mk (op U))) :
    (b.automorphismPresheafIso x).hom ≫ η.automorphismPresheafMap x =
      bandPresheafMap.{w, t} φ U ≫
        (bG.automorphismPresheafIso ((η.app (.mk (op U))).toFunctor.obj x)).hom :=
  automorphismPresheaf_hom_ext fun T a ↦ by
    refine (η.automorphismPresheafMap_app_hom x T _).trans ?_
    rw [StrongTrans.mapPullHom_def]
    refine (congrArg (fun p ↦ _ ≫ p ≫ _)
      (BandCompatible.map_mulEquiv_hom bG φ η _ _ a.down)).trans ?_
    have h := bG.inv_comp_mulEquiv_hom_comp (η.naturalityObjIso T.unop.hom.op.toLoc x)
      (.ofAdd ((φ.hom.app (op T.unop.left)).hom a.down.toAdd))
    rw [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_inv] at h
    exact h

end AbelianBanding

end Pseudofunctor

end CategoryTheory
