/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Functor
public import TauCeti.CategoryTheory.Sites.Descent.Gerbe.Equivalence
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Banding
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack

/-!
# Neutralization by Isom torsors

An object of an abelian-banded gerbe over a terminal object of the site induces an
equivalence with the stack of torsors of the band. In each fibre the functor sends
an object to the torsor of local isomorphisms from the restriction of the chosen object.

## References

* [Martin Olsson, *Stacks* (lecture notes)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Remark 31.5.
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.AbelianBanding

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Fibre

variable {A : Sheaf J AddCommGrpCat.{v'}}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (b : F.AbelianBanding J A) [F.IsGerbe J]
  {S : C} (hS : IsTerminal S) (x : F.obj (.mk (op S)))

/-- The fibre functor of the neutralization: local isomorphisms from the pullback of the
chosen object over the terminal object. -/
-- Exposed so that its sections are the local morphisms of the original gerbe.
@[expose] noncomputable def neutralizationFunctor (U : C) :
    F.obj (.mk (op U)) ⥤ Sheaf.Torsor (((abelianSheafToGrpSheaf J).obj A).over U) :=
  (((Functor.const _).obj (op ((F.map (hS.from U).op.toLoc).toFunctor.obj x))).prod'
    (𝟭 _)) ⋙ b.sheafHomTorsorFunctor U

/-- The fibre functor sends an object to the Isom torsor from the restricted neutralization. -/
@[simp]
lemma neutralizationFunctor_obj (U : C) (y : F.obj (.mk (op U))) :
    (b.neutralizationFunctor hS x U).obj y =
      b.sheafHomTorsor ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y
        (IsGerbe.exists_covering_iso _ _) := (rfl)

/-- Evaluation on local morphisms is postcomposition with the restricted arrow. -/
@[simp]
lemma neutralizationFunctor_map_hom_app {U : C} {y z : F.obj (.mk (op U))} (f : y ⟶ z)
    (T : (Over U)ᵒᵖ)
    (p : (F.presheafHom ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y).obj T) :
    ((b.neutralizationFunctor hS x U).map f).hom.hom.app T p =
      p ≫ (F.map T.unop.hom.op.toLoc).toFunctor.map f := by
  refine (b.sheafHomTorsorFunctor_map_hom_app
    (p := (op ((F.map (hS.from U).op.toLoc).toFunctor.obj x), y))
    (q := (op ((F.map (hS.from U).op.toLoc).toFunctor.obj x), z))
    (𝟙 _, f) T p).trans ?_
  simp
  rfl

/-- The comparison of Isom torsors with restriction along a site arrow. -/
noncomputable def sheafHomTorsorRestrictionIso {U V : C} (f : V ⟶ U)
    (y z : F.obj (.mk (op U))) :
    (b.sheafHomTorsorFunctor V).obj
      (op ((F.map f.op.toLoc).toFunctor.obj y), (F.map f.op.toLoc).toFunctor.obj z) ≅
    (Sheaf.Torsor.overMapPullback (G := (abelianSheafToGrpSheaf J).obj A) f).obj
      ((b.sheafHomTorsorFunctor U).obj (op y, z)) :=
  Sheaf.Torsor.isoMk
    ((fullyFaithfulSheafToPresheaf (J.over V) (Type v')).preimageIso
      (F.overMapCompPresheafHomIso y z f).symm)
    (b.overMapCompPresheafHomIso_inv_app_smul f
      (IsGerbe.exists_covering_iso _ _) (IsGerbe.exists_covering_iso _ _))

/-- The comparison on sections is the inverse restriction comparison of Hom presheaves. -/
@[simp]
lemma sheafHomTorsorRestrictionIso_hom_app {U V : C} (f : V ⟶ U)
    (y z : F.obj (.mk (op U))) (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom ((F.map f.op.toLoc).toFunctor.obj y)
      ((F.map f.op.toLoc).toFunctor.obj z)).obj T) :
    (b.sheafHomTorsorRestrictionIso f y z).hom.hom.hom.app T p =
      (F.overMapCompPresheafHomIso y z f).inv.app T p := by
  unfold sheafHomTorsorRestrictionIso
  erw [Sheaf.Torsor.isoMk_hom_hom]
  rfl

/-- The inverse comparison sends a local morphism to its transport to the pulled-back endpoints. -/
@[simp]
lemma sheafHomTorsorRestrictionIso_inv_hom_app {U V : C} (f : V ⟶ U)
    (y z : F.obj (.mk (op U))) (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom y z).obj ((Over.map f).op.obj T)) :
    (b.sheafHomTorsorRestrictionIso f y z).inv.hom.hom.app T p =
      (F.overMapCompPresheafHomIso y z f).hom.app T p := by
  unfold sheafHomTorsorRestrictionIso
  erw [Sheaf.Torsor.isoMk_inv_hom]
  rfl

variable (F) in
/-- The pullback of the chosen object along the arrow to the terminal object agrees with
its iterated pullback along a site arrow. -/
def _root_.CategoryTheory.Pseudofunctor.neutralizationSourceIso {U V : C} (f : V ⟶ U) :
    (F.map (hS.from V).op.toLoc).toFunctor.obj x ≅
      (F.map f.op.toLoc).toFunctor.obj ((F.map (hS.from U).op.toLoc).toFunctor.obj x) :=
  F.compIso (hS.from U).op f.op (hS.from V).op (by
    rw [← op_comp, hS.hom_ext (f ≫ hS.from U) (hS.from V)]) x

/-- Restricting the Isom torsor from the chosen object is the Isom torsor from its
restriction, using the composition comparison at the chosen object. -/
noncomputable def neutralizationRestrictionIso {U V : C} (f : V ⟶ U)
    (y : F.obj (.mk (op U))) :
    (b.neutralizationFunctor hS x V).obj ((F.map f.op.toLoc).toFunctor.obj y) ≅
      (Sheaf.Torsor.overMapPullback (G := (abelianSheafToGrpSheaf J).obj A) f).obj
        ((b.neutralizationFunctor hS x U).obj y) :=
  (b.sheafHomTorsorFunctor V).mapIso
    ((F.neutralizationSourceIso hS x f).symm.op.prod (Iso.refl _)) ≪≫
    b.sheafHomTorsorRestrictionIso f ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y

/-- Evaluation of the restriction comparison on a local morphism. -/
@[simp]
lemma neutralizationRestrictionIso_hom_app {U V : C} (f : V ⟶ U)
    (y : F.obj (.mk (op U))) (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom ((F.map (hS.from V).op.toLoc).toFunctor.obj x)
      ((F.map f.op.toLoc).toFunctor.obj y)).obj T) :
    (b.neutralizationRestrictionIso hS x f y).hom.hom.hom.app T p =
      (F.overMapCompPresheafHomIso ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y f).inv.app T
        ((F.map T.unop.hom.op.toLoc).toFunctor.map
          (F.neutralizationSourceIso hS x f).inv ≫ p) := by
  -- Evaluate the two morphisms of torsors in the composite on the local morphism.
  change (b.sheafHomTorsorRestrictionIso f
    ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y).hom.hom.hom.app T
    (((b.sheafHomTorsorFunctor V).map
      (X := (op ((F.map (hS.from V).op.toLoc).toFunctor.obj x),
        (F.map f.op.toLoc).toFunctor.obj y))
      (Y := (op ((F.map f.op.toLoc).toFunctor.obj ((F.map (hS.from U).op.toLoc).toFunctor.obj x)),
        (F.map f.op.toLoc).toFunctor.obj y))
      ((F.neutralizationSourceIso hS x f).symm.op.hom, 𝟙 _)).hom.hom.app T p) = _
  erw [sheafHomTorsorRestrictionIso_hom_app, sheafHomTorsorFunctor_map_hom_app]
  simp
  rfl

/-- The comparison for the Isom-torsor functor at a site arrow. -/
noncomputable def neutralizationNaturality {U V : C} (f : V ⟶ U) :
    (F.map f.op.toLoc).toFunctor ⋙ b.neutralizationFunctor hS x V ≅
      b.neutralizationFunctor hS x U ⋙
        Sheaf.Torsor.overMapPullback (G := (abelianSheafToGrpSheaf J).obj A) f :=
  NatIso.ofComponents (b.neutralizationRestrictionIso hS x f) (fun {y z} k ↦ by
    apply Sheaf.Torsor.hom_ext
    apply ObjectProperty.hom_ext
    ext T p
    -- Evaluate the square on local morphisms after forgetting the torsor structure.
    simp only [Functor.comp_map, Sheaf.Torsor.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app]
    erw [Functor.comp_map, Sheaf.Torsor.overMapPullback_map_hom]
    change (b.neutralizationRestrictionIso hS x f z).hom.hom.hom.app T
      (((b.neutralizationFunctor hS x V).map
        ((F.map f.op.toLoc).toFunctor.map k)).hom.hom.app T p) =
      ((b.neutralizationFunctor hS x U).map k).hom.hom.app ((Over.map f).op.obj T)
        ((b.neutralizationRestrictionIso hS x f y).hom.hom.hom.app T p)
    erw [neutralizationFunctor_map_hom_app, neutralizationRestrictionIso_hom_app,
      neutralizationRestrictionIso_hom_app, neutralizationFunctor_map_hom_app]
    -- The local section is the underlying morphism in the fibre.
    change (F.map T.unop.hom.op.toLoc).toFunctor.obj
      ((F.map (hS.from V).op.toLoc).toFunctor.obj x) ⟶
      (F.map T.unop.hom.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj y) at p
    rw [overMapCompPresheafHomIso_inv_app, overMapCompPresheafHomIso_inv_app]
    simp only [Category.assoc]
    erw [F.mapComp'_inv_naturality]
    rfl)

/-- Components of the comparison of functors are the restriction isomorphisms of Isom torsors. -/
@[simp]
lemma neutralizationNaturality_app {U V : C} (f : V ⟶ U) (y : F.obj (.mk (op U))) :
    (b.neutralizationNaturality hS x f).app y = b.neutralizationRestrictionIso hS x f y := (rfl)

variable (F) in
/-- Restriction of the chosen object along the identity is governed by the unit of the
pseudofunctor. -/
@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.neutralizationSourceIso_id (U : C) :
    F.neutralizationSourceIso hS x (𝟙 U) =
      (F.idIso ((F.map (hS.from U).op.toLoc).toFunctor.obj x)).symm := by
  unfold Pseudofunctor.neutralizationSourceIso
  exact F.compIso_comp_id (hS.from U).op x

/-- The restriction comparison for an identity is compatible with the two unit isomorphisms. -/
lemma neutralizationRestrictionIso_id (U : C) (y : F.obj (.mk (op U))) :
    (b.neutralizationRestrictionIso hS x (𝟙 U) y).hom ≫
      (Sheaf.Torsor.overMapPullbackId ((abelianSheafToGrpSheaf J).obj A) U).hom.app
        ((b.neutralizationFunctor hS x U).obj y) =
    (b.neutralizationFunctor hS x U).map (F.idIso y).hom := by
  apply Sheaf.Torsor.hom_ext
  apply ObjectProperty.hom_ext
  ext T p
  simp only [Sheaf.Torsor.comp_hom, Sheaf.Torsor.overMapPullbackId_hom_app_hom]
  -- The unit of torsor restriction is the restriction along the unit comparison in the slice.
  change (F.presheafHom ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y).map
    ((Over.mapId U).inv.app T.unop).op
      ((b.neutralizationRestrictionIso hS x (𝟙 U) y).hom.hom.hom.app T p) =
      ((b.neutralizationFunctor hS x U).map (F.idIso y).hom).hom.hom.app T p
  erw [neutralizationRestrictionIso_hom_app, neutralizationFunctor_map_hom_app,
    Pseudofunctor.neutralizationSourceIso_id]
  let M := (F.map (hS.from U).op.toLoc).toFunctor.obj x
  let q := (F.overMapCompPresheafHomIso M y (𝟙 U)).inv.app T
    ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso M).hom ≫ p)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.overMapCompPresheafHomIso_hom_id M y) T) q
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    presheafHomPrecomp_app_apply] at h
  erw [presheafHomPostcomp_app_apply] at h
  have he : (F.overMapCompPresheafHomIso M y (𝟙 U)).hom.app T q =
      (F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso M).hom ≫ p :=
    Iso.inv_hom_id_apply ((F.overMapCompPresheafHomIso M y (𝟙 U)).app T) _
  rw [he] at h
  simp only [op_id, Quiver.Hom.id_toLoc, mapId'_eq_mapId, ← idIso_hom, ← idIso_inv] at h
  have hp := (cancel_epi ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso M).hom)).mp h
  -- Cancel the unit isomorphism at the target.
  change (F.presheafHom M y).map ((Over.mapId U).inv.app T.unop).op q = _
  rw [← cancel_mono ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso y).inv)]
  -- The section of the Isom torsor is a morphism of the fibre.
  change (F.map T.unop.hom.op.toLoc).toFunctor.obj M ⟶
    (F.map T.unop.hom.op.toLoc).toFunctor.obj ((F.map (𝟙 U).op.toLoc).toFunctor.obj y) at p
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id]
  exact hp.symm

variable (F) in
/-- The source comparisons along two arrows agree with the comparison along their composite. -/
@[reassoc]
lemma _root_.CategoryTheory.Pseudofunctor.neutralizationSourceIso_comp {U V W : C}
    (f : V ⟶ U) (g : W ⟶ V) :
    (F.compIso f.op g.op (g ≫ f).op rfl
        ((F.map (hS.from U).op.toLoc).toFunctor.obj x)).hom ≫
      (F.map g.op.toLoc).toFunctor.map (F.neutralizationSourceIso hS x f).inv ≫
        (F.neutralizationSourceIso hS x g).inv =
      (F.neutralizationSourceIso hS x (g ≫ f)).inv := by
  have h := F.map_compIso_inv_comp_compIso_inv (hS.from U).op f.op g.op
    (hS.from V).op (g ≫ f).op (hS.from W).op
    (by rw [← op_comp, hS.hom_ext (f ≫ hS.from U) (hS.from V)]) rfl
    (by rw [← op_comp, hS.hom_ext (g ≫ hS.from V) (hS.from W)]) x
  unfold Pseudofunctor.neutralizationSourceIso
  rw [h, Iso.hom_inv_id_assoc]

private lemma neutralizationPresheafHomComp_transport {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (y : F.obj (.mk (op U))) (T : (Over W)ᵒᵖ)
    (p : (F.map T.unop.hom.op.toLoc).toFunctor.obj
      ((F.map (hS.from W).op.toLoc).toFunctor.obj x) ⟶
      (F.map T.unop.hom.op.toLoc).toFunctor.obj ((F.map (g ≫ f).op.toLoc).toFunctor.obj y)) :
    (F.map T.unop.hom.op.toLoc).toFunctor.map (F.neutralizationSourceIso hS x (g ≫ f)).inv ≫ p =
      (F.map T.unop.hom.op.toLoc).toFunctor.map (F.compIso f.op g.op (g ≫ f).op rfl
          ((F.map (hS.from U).op.toLoc).toFunctor.obj x)).hom ≫
        (F.overMapCompPresheafHomIso
          ((F.map f.op.toLoc).toFunctor.obj ((F.map (hS.from U).op.toLoc).toFunctor.obj x))
          ((F.map f.op.toLoc).toFunctor.obj y) g).hom.app T
          ((F.map (unop ((Over.map g).op.obj T)).hom.op.toLoc).toFunctor.map
            (F.neutralizationSourceIso hS x f).inv ≫
            (F.overMapCompPresheafHomIso ((F.map (hS.from V).op.toLoc).toFunctor.obj x)
              ((F.map f.op.toLoc).toFunctor.obj y) g).inv.app T
              ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.neutralizationSourceIso hS x g).inv ≫
                p ≫ (F.map T.unop.hom.op.toLoc).toFunctor.map
                  (F.compIso f.op g.op (g ≫ f).op rfl y).hom)) ≫
          (F.map T.unop.hom.op.toLoc).toFunctor.map
            (F.compIso f.op g.op (g ≫ f).op rfl y).inv := by
  rw [overMapCompPresheafHomIso_hom_app, overMapCompPresheafHomIso_inv_app]
  simp only [Category.assoc]
  erw [F.mapComp'_naturality_1_assoc]
  simp only [Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
  rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
    Pseudofunctor.neutralizationSourceIso_comp]

private lemma neutralizationPresheafHomComp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (y : F.obj (.mk (op U))) (T : (Over W)ᵒᵖ)
    (p : (F.map T.unop.hom.op.toLoc).toFunctor.obj
      ((F.map (hS.from W).op.toLoc).toFunctor.obj x) ⟶
      (F.map T.unop.hom.op.toLoc).toFunctor.obj ((F.map (g ≫ f).op.toLoc).toFunctor.obj y)) :
    (F.presheafHom ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y).map
      (Over.homMk (𝟙 T.unop.left) (by simp) :
        (Over.map f).obj ((Over.map g).obj T.unop) ⟶ (Over.map (g ≫ f)).obj T.unop).op
      ((F.overMapCompPresheafHomIso
        ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y (g ≫ f)).inv.app T
        ((F.map T.unop.hom.op.toLoc).toFunctor.map
          (F.neutralizationSourceIso hS x (g ≫ f)).inv ≫ p)) =
    (F.overMapCompPresheafHomIso ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y f).inv.app
      ((Over.map g).op.obj T)
      ((F.map (unop ((Over.map g).op.obj T)).hom.op.toLoc).toFunctor.map
        (F.neutralizationSourceIso hS x f).inv ≫
        (F.overMapCompPresheafHomIso ((F.map (hS.from V).op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj y) g).inv.app T
          ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.neutralizationSourceIso hS x g).inv ≫
            p ≫ (F.map T.unop.hom.op.toLoc).toFunctor.map
              (F.compIso f.op g.op (g ≫ f).op rfl y).hom)) := by
  let M := (F.map (hS.from U).op.toLoc).toFunctor.obj x
  let N := (F.map (hS.from V).op.toLoc).toFunctor.obj x
  let Y := (F.map f.op.toLoc).toFunctor.obj y
  let c : Over.mk (g ≫ f) ⟶ Over.mk f := Over.homMk g
  let i := (Over.mapCompOfHom c).app T.unop
  let e := (F.presheafHom M y).mapIso i.op
  have hi : (Over.homMk (𝟙 T.unop.left) (by simp) :
      (Over.map f).obj ((Over.map g).obj T.unop) ⟶ (Over.map (g ≫ f)).obj T.unop) = i.inv := by
    ext; simp [i, c]
  rw [hi]
  -- The Hom-sheaf composition law compares the two ways of pulling back the endpoints.
  let q := (F.overMapCompPresheafHomIso M y (g ≫ f)).inv.app T
    ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.neutralizationSourceIso hS x (g ≫ f)).inv ≫ p)
  let r := (F.overMapCompPresheafHomIso N Y g).inv.app T
    ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.neutralizationSourceIso hS x g).inv ≫
      p ≫ (F.map T.unop.hom.op.toLoc).toFunctor.map (F.compIso f.op g.op (g ≫ f).op rfl y).hom)
  let q' := (F.overMapCompPresheafHomIso M y f).inv.app ((Over.map g).op.obj T)
    ((F.map (unop ((Over.map g).op.obj T)).hom.op.toLoc).toFunctor.map
      (F.neutralizationSourceIso hS x f).inv ≫ r)
  change e.inv q = q'
  apply e.toEquiv.injective
  change e.hom (e.inv q) = e.hom q'
  rw [Iso.inv_hom_id_apply]
  apply ((F.overMapCompPresheafHomIso M y (g ≫ f)).app T).toEquiv.injective
  change (F.overMapCompPresheafHomIso M y (g ≫ f)).hom.app T q = _
  have hq : (F.overMapCompPresheafHomIso M y (g ≫ f)).hom.app T q =
      (F.map T.unop.hom.op.toLoc).toFunctor.map
        (F.neutralizationSourceIso hS x (g ≫ f)).inv ≫ p :=
    Iso.inv_hom_id_apply ((F.overMapCompPresheafHomIso M y (g ≫ f)).app T) _
  rw [hq]
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.overMapCompPresheafHomIso_hom_comp M y c) T) q'
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, presheafHomPrecomp_app_apply] at h
  erw [presheafHomPostcomp_app_apply] at h
  have hf' : (F.overMapCompPresheafHomIso M y f).hom.app ((Over.map g).op.obj T) q' =
      (F.map (unop ((Over.map g).op.obj T)).hom.op.toLoc).toFunctor.map
        (F.neutralizationSourceIso hS x f).inv ≫ r :=
    Iso.inv_hom_id_apply ((F.overMapCompPresheafHomIso M y f).app ((Over.map g).op.obj T)) _
  erw [hf'] at h
  -- Rewrite the nested comparison using the coherence of the underlying Hom presheaves.
  change _ = (F.overMapCompPresheafHomIso M y (g ≫ f)).hom.app T (e.hom q')
  change (F.map T.unop.hom.op.toLoc).toFunctor.map (F.compIso f.op g.op (g ≫ f).op rfl M).hom ≫
      (F.overMapCompPresheafHomIso ((F.map f.op.toLoc).toFunctor.obj M) Y g).hom.app T
        ((F.map (unop ((Over.map g).op.obj T)).hom.op.toLoc).toFunctor.map
          (F.neutralizationSourceIso hS x f).inv ≫ r) ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map (F.compIso f.op g.op (g ≫ f).op rfl y).inv =
      (F.overMapCompPresheafHomIso M y (g ≫ f)).hom.app T (e.hom q') at h
  rw [← h]
  exact neutralizationPresheafHomComp_transport hS x f g y T p

/-- The restriction comparison for a composite is compatible with the two composition
isomorphisms. -/
lemma neutralizationRestrictionIso_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (y : F.obj (.mk (op U))) :
    (b.neutralizationRestrictionIso hS x (g ≫ f) y).hom ≫
      (Sheaf.Torsor.overMapPullbackCompSymm ((abelianSheafToGrpSheaf J).obj A)
        f g (g ≫ f) rfl).hom.app ((b.neutralizationFunctor hS x U).obj y) =
    (b.neutralizationFunctor hS x W).map (F.compIso f.op g.op (g ≫ f).op rfl y).hom ≫
      (b.neutralizationRestrictionIso hS x g ((F.map f.op.toLoc).toFunctor.obj y)).hom ≫
      (Sheaf.Torsor.overMapPullback (G := (abelianSheafToGrpSheaf J).obj A) g).map
        (b.neutralizationRestrictionIso hS x f y).hom := by
  apply Sheaf.Torsor.hom_ext
  apply ObjectProperty.hom_ext
  ext T p
  simp only [Sheaf.Torsor.comp_hom, Sheaf.Torsor.overMapPullbackCompSymm_hom_app_hom,
    Sheaf.Torsor.overMapPullback_map_hom]
  -- Evaluate the composition constraints on sections over the final slice.
  change (((J.pseudofunctorOver (Type v')).mapComp' f.op.toLoc g.op.toLoc
      (g ≫ f).op.toLoc rfl).hom.toNatTrans.app
      ((b.neutralizationFunctor hS x U).obj y).sheaf).hom.app T
      ((b.neutralizationRestrictionIso hS x (g ≫ f) y).hom.hom.hom.app T p) =
    (b.neutralizationRestrictionIso hS x f y).hom.hom.hom.app ((Over.map g).op.obj T)
      ((b.neutralizationRestrictionIso hS x g
        ((F.map f.op.toLoc).toFunctor.obj y)).hom.hom.hom.app T
        (((b.neutralizationFunctor hS x W).map
          (F.compIso f.op g.op (g ≫ f).op rfl y).hom).hom.hom.app T p))
  erw [GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app g f (g ≫ f) rfl _ T.unop]
  erw [neutralizationFunctor_map_hom_app, neutralizationRestrictionIso_hom_app,
    neutralizationRestrictionIso_hom_app, neutralizationRestrictionIso_hom_app]
  exact neutralizationPresheafHomComp hS x f g y T p

/-- The image of the chosen object is the trivial torsor. -/
noncomputable def neutralizationTrivialIso :
    Sheaf.Torsor.trivial (((abelianSheafToGrpSheaf J).obj A).over S) ≅
      (b.neutralizationFunctor hS x S).obj x := by
  let e := (Cat.Hom.toNatIso
    (F.mapId' (hS.from S).op.toLoc (by rw [hS.hom_ext (hS.from S) (𝟙 S)]; rfl))).app x
  exact asIso ((Sheaf.Torsor.trivialHomEquiv ((b.neutralizationFunctor hS x S).obj x)).symm
    ⟨fun T ↦ (F.presheafHom _ x).map (Over.mkIdTerminal.from T.unop).op
      (F.presheafHomObjHomEquiv e.hom), fun {T T'} g ↦
      (Functor.map_comp_apply (F.presheafHom _ x) _ _ _).symm.trans
        (congrArg (fun φ ↦ (F.presheafHom _ x).map φ (F.presheafHomObjHomEquiv e.hom))
          (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _)))⟩)

/-- The trivialization sends a section of the band to the corresponding translate of the
restriction of the unit comparison at the chosen object. -/
lemma neutralizationTrivialIso_hom_app (T : (Over S)ᵒᵖ) (a : A.obj.obj (op T.unop.left)) :
    (b.neutralizationTrivialIso hS x).hom.hom.hom.app T
      (abelianSheafToGrpSheafObjEquiv A (op T.unop.left) (.ofAdd a)) =
      b.homAct ((F.map T.unop.hom.op.toLoc).toFunctor.map
        ((F.mapId' (hS.from S).op.toLoc
          (by rw [hS.hom_ext (hS.from S) (𝟙 S)]; rfl)).hom.toNatTrans.app x))
        (.ofAdd a) := by
  unfold neutralizationTrivialIso
  erw [asIso_hom, Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app]
  refine (b.sheafHomTorsor_smul_ofAdd
    (x := (F.map (hS.from S).op.toLoc).toFunctor.obj x) (y := x)
    (IsGerbe.exists_covering_iso _ _) a _).trans ?_
  exact congrArg (fun p ↦ b.homAct p (.ofAdd a))
    (F.presheafHom_map_presheafHomObjHomEquiv _ (Over.mkIdTerminal.from T.unop))

end Fibre

section Transformation

variable {A : Sheaf J AddCommGrpCat.{max u v w}}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v w, max u v w + 1}}
  (b : F.AbelianBanding J A) [F.IsGerbe J]
  {S : C} (hS : IsTerminal S) (x : F.obj (.mk (op S)))

/-- Sending an object to its Isom torsor from the chosen neutralizing object, as a strong
transformation over the site. -/
-- Exposed so that the type of the naturality comparison reduces to the component functors.
@[expose] noncomputable def neutralizationToTorsors :
    StrongTrans F (Sheaf.torsorPseudofunctor ((abelianSheafToGrpSheaf J).obj A)) where
  app U := (b.neutralizationFunctor hS x U.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (b.neutralizationNaturality hS x f.as.unop)
  naturality_naturality η := naturality_naturality_of_locallyDiscrete F
    (Sheaf.torsorPseudofunctor ((abelianSheafToGrpSheaf J).obj A))
    (fun U ↦ (b.neutralizationFunctor hS x U.as.unop).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (b.neutralizationNaturality hS x f.as.unop)) η
  naturality_id U := by
    ext y : 3
    exact b.neutralizationRestrictionIso_id hS x U.as.unop y
  naturality_comp f g := by
    ext y : 3
    -- The associators in Cat have identity components.
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    change (b.neutralizationRestrictionIso hS x (g.as.unop ≫ f.as.unop) y).hom ≫
      (Sheaf.Torsor.overMapPullbackCompSymm ((abelianSheafToGrpSheaf J).obj A)
        f.as.unop g.as.unop _ rfl).hom.app ((b.neutralizationFunctor hS x _).obj y) =
      (b.neutralizationFunctor hS x _).map ((F.mapComp f g).hom.toNatTrans.app y) ≫
        𝟙 _ ≫ (b.neutralizationRestrictionIso hS x g.as.unop
          ((F.map f).toFunctor.obj y)).hom ≫
          𝟙 _ ≫ (Sheaf.Torsor.overMapPullback
            (G := (abelianSheafToGrpSheaf J).obj A) g.as.unop).map
            (b.neutralizationRestrictionIso hS x f.as.unop y).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
    have h := b.neutralizationRestrictionIso_comp hS x f.as.unop g.as.unop y
    rw [compIso_hom] at h
    erw [mapComp'_eq_mapComp] at h
    exact h

/-- The components of the transformation are the fibre functors of the neutralization. -/
@[simp]
lemma neutralizationToTorsors_app_toFunctor (U : C) :
    ((b.neutralizationToTorsors hS x).app (.mk (op U))).toFunctor =
      b.neutralizationFunctor hS x U := (rfl)

/-- The naturality isomorphism is the Isom-torsor restriction comparison. -/
@[simp]
lemma neutralizationToTorsors_naturality {U V : C} (f : V ⟶ U) :
    (b.neutralizationToTorsors hS x).naturality f.op.toLoc =
      Cat.Hom.isoMk (b.neutralizationNaturality hS x f) := (rfl)

/-- Postcomposition by a band automorphism acts on the Isom torsor by translation. -/
instance neutralizationToTorsors_bandPreserving :
    BandPreserving b (Sheaf.torsorPseudofunctorAbelianBanding A)
      (b.neutralizationToTorsors hS x) := by
  rw [bandPreserving_iff_map_mulEquiv_hom]
  intro U y a
  apply Sheaf.Torsor.hom_ext
  apply ObjectProperty.hom_ext
  ext T p
  change ((b.neutralizationFunctor hS x U).map (b.mulEquiv U y a).asIso.hom).hom.hom.app T p =
    ((Sheaf.torsorPseudofunctorAbelianBanding A).mulEquiv U
      ((b.neutralizationFunctor hS x U).obj y) a).asIso.hom.hom.hom.app T p
  erw [neutralizationFunctor_map_hom_app,
    Sheaf.torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app,
    b.map_mulEquiv_hom]
  refine (b.homAct_def p (.ofAdd (A.obj.map T.unop.hom.op a.toAdd))).symm.trans ?_
  exact (b.sheafHomTorsor_smul_ofAdd
    (x := (F.map (hS.from U).op.toLoc).toFunctor.obj x) (y := y)
    (IsGerbe.exists_covering_iso _ _) (T := T) (A.obj.map T.unop.hom.op a.toAdd) p).symm

/-- The chosen object induces a band-preserving equivalence with the stack of torsors. -/
noncomputable def neutralizationTorsorEquivalence :
    Bicategory.Equivalence F (Sheaf.torsorPseudofunctor ((abelianSheafToGrpSheaf J).obj A)) :=
  haveI := Sheaf.isGerbe_torsorPseudofunctor.{w} ((abelianSheafToGrpSheaf J).obj A)
  BandedMorphism.equivalence b (Sheaf.torsorPseudofunctorAbelianBanding A)
    (b.neutralizationToTorsors hS x)

/-- The forward transformation of the equivalence is the Isom-torsor construction. -/
@[simp]
lemma neutralizationTorsorEquivalence_hom :
    (b.neutralizationTorsorEquivalence hS x).hom = b.neutralizationToTorsors hS x := by
  have := Sheaf.isGerbe_torsorPseudofunctor.{w} ((abelianSheafToGrpSheaf J).obj A)
  exact BandedMorphism.equivalence_hom b (Sheaf.torsorPseudofunctorAbelianBanding A)
    (b.neutralizationToTorsors hS x)

/-- The inverse equivalence also preserves the band. -/
instance neutralizationTorsorEquivalence_inv_bandPreserving :
    BandPreserving (Sheaf.torsorPseudofunctorAbelianBanding A) b
      (b.neutralizationTorsorEquivalence hS x).inv := by
  have := Sheaf.isGerbe_torsorPseudofunctor.{w} ((abelianSheafToGrpSheaf J).obj A)
  unfold neutralizationTorsorEquivalence
  infer_instance

end Transformation

end CategoryTheory.Pseudofunctor.AbelianBanding
