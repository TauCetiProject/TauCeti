/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.CosetSheaf.Action
public import TauCeti.CategoryTheory.Sites.CoverLifting

/-!
# Restriction of the quotient sheaf of a group presheaf by a subgroup presheaf

Let `F : C ⥤ D` be continuous and cocontinuous for topologies `J` on `C` and `K` on `D`, and let
`i : N ⟶ G` be a morphism of presheaves of groups on `D`. Restriction along `F` commutes with the
formation of left cosets and with sheafification. So if `i' : N' ⟶ G'` is a morphism of presheaves
of groups on `C`, and `e : G|_C ≅ G'` identifies the images of `N|_C` and of `N'`, then the
restriction of the coset sheaf `G/N` of `TauCeti.CategoryTheory.cosetSheaf` is the coset sheaf
`G'/N'`:

```text
(G/N)|_C ≅ G'/N'.
```

The isomorphism is compatible with the projections from `G` and `G'` and with the left actions of
their sections. An example is the functor from affine schemes over a base extension to affine
schemes over the original base.

## Main declarations

* `TauCeti.CategoryTheory.cosetSheaf.restrictIso`: the isomorphism above.
* `TauCeti.CategoryTheory.cosetSheaf.restrictIso_hom_app_π_app` and
  `TauCeti.CategoryTheory.cosetSheaf.restrictIso_inv_app_π_app`: its values on classes.
* `TauCeti.CategoryTheory.cosetSheaf.restrictIso_hom_app_smul` and
  `TauCeti.CategoryTheory.cosetSheaf.restrictIso_inv_app_smul`: it is equivariant.
-/

public section

open CategoryTheory

namespace TauCeti.CategoryTheory.cosetSheaf

universe w' w

noncomputable section

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (F : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) {N G : Dᵒᵖ ⥤ GrpCat.{w}} (i : N ⟶ G)
  [F.IsContinuous J K] [F.IsCocontinuous J K]
  [HasWeakSheafify J (Type (max w w'))] [HasWeakSheafify K (Type (max w w'))]
  [J.WEqualsLocallyBijective (Type (max w w'))] [K.WEqualsLocallyBijective (Type (max w w'))]

/-- The restriction of the coset sheaf of `i` is the coset sheaf of the restriction of `i`. This is
the case of `restrictIso` in which `e` is the identity. -/
private def whiskerIso :
    (F.sheafPushforwardContinuous (Type (max w w')) J K).obj (cosetSheaf.{w'} K i) ≅
      cosetSheaf.{w'} J (Functor.whiskerLeft F.op i) :=
  F.sheafPushforwardContinuousPresheafToSheafIso J K (cosetPresheaf.{w'} i) ≪≫
    (presheafToSheaf J (Type (max w w'))).mapIso (cosetPresheaf.whiskerLeftIso.{w'} i F.op)

/-- The unit of sheafification intertwines the inverse of the restriction isomorphism with the
comparison of the presheaves of cosets. -/
private theorem toSheafify_whiskerIso_inv_hom :
    toSheafify J (cosetPresheaf.{w'} (Functor.whiskerLeft F.op i)) ≫
        (whiskerIso.{w'} F J K i).inv.hom =
      (cosetPresheaf.whiskerLeftIso.{w'} i F.op).inv ≫
        Functor.whiskerLeft F.op (toSheafify K (cosetPresheaf.{w'} i)) := by
  rw [whiskerIso, Iso.trans_inv, Functor.mapIso_inv, ObjectProperty.FullSubcategory.comp_hom,
    ← F.toSheafify_sheafPushforwardContinuousPresheafToSheafIso_inv_hom J K]
  exact (toSheafify_naturality_assoc J (cosetPresheaf.whiskerLeftIso.{w'} i F.op).inv _).symm

/-- The inverse of the restriction isomorphism sends the class of a section of `G` over `F(X)`,
formed in the quotient of the restrictions, to its class in `G/N`. -/
private theorem whiskerIso_inv_app_π_app (X : Cᵒᵖ) (g : G.obj (F.op.obj X)) :
    dsimp% (whiskerIso.{w'} F J K i).inv.hom.app X
        ((π J (Functor.whiskerLeft F.op i)).app X (ULift.up g)) =
      (π K i).app (F.op.obj X) (ULift.up g) := by
  have h := congrArg (fun α ↦ α.app X (cosetPresheaf.mk (Functor.whiskerLeft F.op i) X g))
    (toSheafify_whiskerIso_inv_hom.{w'} F J K i)
  have h' := congrArg ((toSheafify K (cosetPresheaf.{w'} i)).app (F.op.obj X))
    (cosetPresheaf.whiskerLeftIso_inv_app_mk.{w'} i F.op X g)
  exact ((congrArg _ (π_app_up J (Functor.whiskerLeft F.op i) X g)).trans h).trans
    (h'.trans (π_app_up K i (F.op.obj X) g).symm)

/-- The restriction isomorphism sends the class in `G/N` of a section of `G` over `F(X)` to its
class in the quotient of the restrictions. -/
private theorem whiskerIso_hom_app_π_app (X : Cᵒᵖ) (g : G.obj (F.op.obj X)) :
    dsimp% (whiskerIso.{w'} F J K i).hom.hom.app X ((π K i).app (F.op.obj X) (ULift.up g)) =
      (π J (Functor.whiskerLeft F.op i)).app X (ULift.up g) :=
  (congrArg _ (whiskerIso_inv_app_π_app.{w'} F J K i X g)).symm.trans
    (((sheafToPresheaf J _).mapIso (whiskerIso.{w'} F J K i)).inv_hom_id_app_apply X _)

variable {i} {N' G' : Cᵒᵖ ⥤ GrpCat.{w}} {i' : N' ⟶ G'} (e : F.op ⋙ G ≅ G')
  (h : ∀ X, ∀ g : G.obj (F.op.obj X),
    e.hom.app X g ∈ (i'.app X).hom.range ↔ g ∈ (i.app (F.op.obj X)).hom.range)

/-- **Restriction of a coset sheaf.** Let `F` be continuous and cocontinuous, and let `e` identify
the restriction of `G` along `F` with `G'` and the restriction of the image of `N` with the image
of `N'`. Then the restriction along `F` of the coset sheaf `G/N` is the coset sheaf `G'/N'`. -/
def restrictIso :
    (F.sheafPushforwardContinuous (Type (max w w')) J K).obj (cosetSheaf.{w'} K i) ≅
      cosetSheaf.{w'} J i' :=
  whiskerIso.{w'} F J K i ≪≫ mapIso.{w'} J (i := Functor.whiskerLeft F.op i) e h

/-- The restriction isomorphism is `whiskerIso` followed by the map induced by `e`. -/
private theorem restrictIso_hom_app (X : Cᵒᵖ) (z : (cosetSheaf.{w'} K i).obj.obj (F.op.obj X)) :
    (restrictIso.{w'} F J K e h).hom.hom.app X z =
      (map.{w'} J (i := Functor.whiskerLeft F.op i) e.hom fun X n hn ↦ (h X n).mpr hn).hom.app X
        ((whiskerIso.{w'} F J K i).hom.hom.app X z) := by
  rw [restrictIso, Iso.trans_hom, mapIso_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app]
  -- `rw` cannot apply `types_comp_apply`: the type of `z` is that of the sections over `X` of the
  -- pushforward only after unfolding `sheafPushforwardContinuous`.
  exact types_comp_apply _ _ z

/-- The restriction isomorphism sends the class of a section `g` of `G` over `F(X)` to the class
of the corresponding section of `G'` over `X`. -/
@[simp]
theorem restrictIso_hom_app_π_app (X : Cᵒᵖ) (g : G.obj (F.op.obj X)) :
    dsimp% (restrictIso.{w'} F J K e h).hom.hom.app X
        ((π K i).app (F.op.obj X) (ULift.up g)) =
      (π J i').app X (ULift.up (e.hom.app X g)) := by
  refine (restrictIso_hom_app F J K e h X _).trans ?_
  rw [whiskerIso_hom_app_π_app]
  exact map_app_π_app J (i := Functor.whiskerLeft F.op i) e.hom _ X g

/-- The inverse of the restriction isomorphism sends the class of a section of `G'` over `X` to the
class of the corresponding section of `G` over `F(X)`. -/
@[simp]
theorem restrictIso_inv_app_π_app (X : Cᵒᵖ) (g : G'.obj X) :
    dsimp% (restrictIso.{w'} F J K e h).inv.hom.app X ((π J i').app X (ULift.up g)) =
      (π K i).app (F.op.obj X) (ULift.up (e.inv.app X g)) := by
  have h₁ := restrictIso_hom_app_π_app F J K e h X (e.inv.app X g)
  rw [e.inv_hom_id_app_apply] at h₁
  exact (congrArg _ h₁).symm.trans
    (((sheafToPresheaf J _).mapIso (restrictIso.{w'} F J K e h)).hom_inv_id_app_apply X _)

variable [(J.W (A := Type (max w w'))).IsMonoidal] [(K.W (A := Type (max w w'))).IsMonoidal]

/-- The inverse of the restriction isomorphism intertwines the left action on `G'/N'` of a section
`x` of `G'` over `X` with the action on `G/N` of the corresponding section of `G` over `F(X)`. -/
@[simp]
theorem restrictIso_inv_app_smul (X : Cᵒᵖ) (x : G'.obj X)
    (z : (cosetSheaf.{w'} J i').obj.obj X) :
    dsimp% (restrictIso.{w'} F J K e h).inv.hom.app X (x • z) =
      HSMul.hSMul (α := G.obj (F.op.obj X)) (β := (cosetSheaf.{w'} K i).obj.obj (F.op.obj X))
        (e.inv.app X x) ((restrictIso.{w'} F J K e h).inv.hom.app X z) := by
  -- It is enough to compare the two sides after restrictions `f` along which `z` becomes the class
  -- of a section `g`.
  refine eq_of_forall_map_eq_π.{w'} J i'
    ((F.sheafPushforwardContinuous (Type (max w w')) J K).obj (cosetSheaf.{w'} K i)) z
    fun Y f g hg ↦ ?_
  have hz := NatTrans.naturality_apply (restrictIso.{w'} F J K e h).inv.hom f z
  have hxz := NatTrans.naturality_apply (restrictIso.{w'} F J K e h).inv.hom f (x • z)
  have hx : e.inv.app Y (G'.map f x) = G.map (F.op.map f) (e.inv.app X x) :=
    NatTrans.naturality_apply e.inv f x
  -- Both sides are the class in `G/N` of the section of `G` corresponding to `x|_Y * g`.
  rw [map_smul, hg, smul_π_app] at hxz
  rw [hg] at hz
  refine hxz.symm.trans ((restrictIso_inv_app_π_app F J K e h Y _).trans ?_)
  rw [map_mul, hx]
  refine (smul_π_app K i (F.op.obj Y) _ _).symm.trans ?_
  -- The goal has the restriction along `f` of the pushforward of `cosetSheaf K i`. By the
  -- definition of `sheafPushforwardContinuous` as precomposition with `F.op`, this is the
  -- restriction of `cosetSheaf K i` along `F.op.map f`, to which `map_smul` applies. The term
  -- is composed with `trans` because `rw` does not unfold the pushforward to find the pattern.
  refine Eq.trans ?_ (map_smul K i (F.op.map f) (e.inv.app X x) _).symm
  exact congrArg (fun t : (cosetSheaf.{w'} K i).obj.obj (F.op.obj Y) ↦
    HSMul.hSMul (α := G.obj (F.op.obj Y)) (G.map (F.op.map f) (e.inv.app X x)) t)
    ((restrictIso_inv_app_π_app F J K e h Y g).symm.trans hz)

/-- **Equivariance of the restriction isomorphism.** It intertwines the left action on `G/N` of a
section `x` of `G` over `F(X)` with the action on `G'/N'` of the corresponding section of `G'`. -/
@[simp]
theorem restrictIso_hom_app_smul (X : Cᵒᵖ) (x : G.obj (F.op.obj X))
    (z : (cosetSheaf.{w'} K i).obj.obj (F.op.obj X)) :
    dsimp% (restrictIso.{w'} F J K e h).hom.hom.app X (x • z) =
      HSMul.hSMul (α := G'.obj X) (β := (cosetSheaf.{w'} J i').obj.obj X) (e.hom.app X x)
        ((restrictIso.{w'} F J K e h).hom.hom.app X z) := by
  let α := (sheafToPresheaf J _).mapIso (restrictIso.{w'} F J K e h)
  -- Apply the equivariance of the inverse to the images of `x` and `z`.
  have hα := restrictIso_inv_app_smul F J K e h X (e.hom.app X x)
    ((restrictIso.{w'} F J K e h).hom.hom.app X z)
  rw [e.hom_inv_id_app_apply] at hα
  refine (congrArg _ (hα.trans (congrArg (fun t : (cosetSheaf.{w'} K i).obj.obj (F.op.obj X) ↦
    HSMul.hSMul (α := G.obj (F.op.obj X)) x t) (α.hom_inv_id_app_apply X z)))).symm.trans ?_
  exact α.inv_hom_id_app_apply X _

end

end TauCeti.CategoryTheory.cosetSheaf
