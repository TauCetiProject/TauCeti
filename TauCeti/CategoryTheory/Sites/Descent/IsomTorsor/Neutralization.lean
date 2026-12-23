/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Restriction
public import TauCeti.CategoryTheory.Sites.Descent.Neutralization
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
  Prod.sectR (op ((F.map (hS.from U).op.toLoc).toFunctor.obj x)) _ ⋙ b.sheafHomTorsorFunctor U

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
  -- The remaining equality reduces the product morphism's second projection to f.
  rfl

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
  -- Unfold the composite of torsor isomorphisms: its components are the endpoint transport
  -- and the general restriction comparison.
  change (b.sheafHomTorsorRestrictionIso f
    ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y).hom.hom.hom.app T
    (((b.sheafHomTorsorFunctor V).map
      (X := (op ((F.map (hS.from V).op.toLoc).toFunctor.obj x),
        (F.map f.op.toLoc).toFunctor.obj y))
      (Y := (op ((F.map f.op.toLoc).toFunctor.obj ((F.map (hS.from U).op.toLoc).toFunctor.obj x)),
        (F.map f.op.toLoc).toFunctor.obj y))
      ((F.neutralizationSourceIso hS x f).symm.op.hom, 𝟙 _)).hom.hom.app T p) = _
  -- The restriction comparison's argument is typed as a section of the functor's value.
  erw [sheafHomTorsorRestrictionIso_hom_app, sheafHomTorsorFunctor_map_hom_app]
  simp
  -- The remaining equality reduces the inverse endpoint arrow through the opposite isomorphism.
  rfl

/-- Evaluation of the inverse restriction comparison on a local morphism. -/
@[simp]
lemma neutralizationRestrictionIso_inv_hom_app {U V : C} (f : V ⟶ U)
    (y : F.obj (.mk (op U))) (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y).obj
      ((Over.map f).op.obj T)) :
    (b.neutralizationRestrictionIso hS x f y).inv.hom.hom.app T p =
      (F.map T.unop.hom.op.toLoc).toFunctor.map (F.neutralizationSourceIso hS x f).hom ≫
        (F.overMapCompPresheafHomIso ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y f).hom.app T
          p := by
  -- Unfold the composite of torsor isomorphisms and the product isomorphism in the endpoints.
  change (((b.sheafHomTorsorFunctor V).map
      (X := (op ((F.map f.op.toLoc).toFunctor.obj ((F.map (hS.from U).op.toLoc).toFunctor.obj x)),
        (F.map f.op.toLoc).toFunctor.obj y))
      (Y := (op ((F.map (hS.from V).op.toLoc).toFunctor.obj x),
        (F.map f.op.toLoc).toFunctor.obj y))
      ((F.neutralizationSourceIso hS x f).symm.op.inv, 𝟙 _)).hom.hom.app T
      ((b.sheafHomTorsorRestrictionIso f
        ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y).inv.hom.hom.app T p)) = _
  -- The endpoint transport's argument is typed as a section of the restricted torsor.
  erw [sheafHomTorsorRestrictionIso_inv_hom_app, sheafHomTorsorFunctor_map_hom_app]
  simp
  -- The remaining equality reduces the forward endpoint arrow through the opposite isomorphism.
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
    -- The second composed functor still occurs through the underlying sheaf of a torsor.
    erw [Functor.comp_map, Sheaf.Torsor.overMapPullback_map_hom]
    -- Unfold the presheaf map of the torsor pullback at the object of the slice.
    change (b.neutralizationRestrictionIso hS x f z).hom.hom.hom.app T
      (((b.neutralizationFunctor hS x V).map
        ((F.map f.op.toLoc).toFunctor.map k)).hom.hom.app T p) =
      ((b.neutralizationFunctor hS x U).map k).hom.hom.app ((Over.map f).op.obj T)
        ((b.neutralizationRestrictionIso hS x f y).hom.hom.hom.app T p)
    -- The arguments of these sectionwise lemmas reduce through the Isom-torsor functor objects.
    erw [neutralizationFunctor_map_hom_app, neutralizationRestrictionIso_hom_app,
      neutralizationRestrictionIso_hom_app, neutralizationFunctor_map_hom_app]
    -- The section p has the type given by the Isom-torsor sheaf; unfold it to a fibre morphism
    -- so the Hom-presheaf evaluation lemmas can match.
    change (F.map T.unop.hom.op.toLoc).toFunctor.obj
      ((F.map (hS.from V).op.toLoc).toFunctor.obj x) ⟶
      (F.map T.unop.hom.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj y) at p
    rw [overMapCompPresheafHomIso_inv_app, overMapCompPresheafHomIso_inv_app]
    simp only [Category.assoc]
    -- The compositor is evaluated at the object given by the slice functor Over.map.
    erw [F.mapComp'_inv_naturality]
    rfl)

/-- Components of the comparison of functors are the restriction isomorphisms of Isom torsors. -/
@[simp]
lemma neutralizationNaturality_app {U V : C} (f : V ⟶ U) (y : F.obj (.mk (op U))) :
    (b.neutralizationNaturality hS x f).app y = b.neutralizationRestrictionIso hS x f y := (rfl)

/-- The forward morphism of the naturality comparison is the forward restriction morphism. -/
@[simp]
lemma neutralizationNaturality_hom_app {U V : C} (f : V ⟶ U) (y : F.obj (.mk (op U))) :
    (b.neutralizationNaturality hS x f).hom.app y =
      (b.neutralizationRestrictionIso hS x f y).hom := (rfl)

/-- The inverse morphism of the naturality comparison is the inverse restriction morphism. -/
@[simp]
lemma neutralizationNaturality_inv_app {U V : C} (f : V ⟶ U) (y : F.obj (.mk (op U))) :
    (b.neutralizationNaturality hS x f).inv.app y =
      (b.neutralizationRestrictionIso hS x f y).inv := (rfl)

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
  -- Unfold the composite of sheaf maps and the slice unit, whose underlying maps are
  -- wrapped as morphisms of sheaves rather than presheaves.
  change (F.presheafHom ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y).map
    ((Over.mapId U).inv.app T.unop).op
      ((b.neutralizationRestrictionIso hS x (𝟙 U) y).hom.hom.hom.app T p) =
      ((b.neutralizationFunctor hS x U).map (F.idIso y).hom).hom.hom.app T p
  -- The section arguments are still typed through the torsor functor's underlying sheaf.
  erw [neutralizationRestrictionIso_hom_app, neutralizationFunctor_map_hom_app,
    Pseudofunctor.neutralizationSourceIso_id]
  let M := (F.map (hS.from U).op.toLoc).toFunctor.obj x
  let q := (F.overMapCompPresheafHomIso M y (𝟙 U)).inv.app T
    ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso M).hom ≫ p)
  have h := F.overMapCompPresheafHomIso_hom_id_apply M y T q
  have he : (F.overMapCompPresheafHomIso M y (𝟙 U)).hom.app T q =
      (F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso M).hom ≫ p :=
    Iso.inv_hom_id_apply ((F.overMapCompPresheafHomIso M y (𝟙 U)).app T) _
  rw [he] at h
  have hp := (cancel_epi ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.idIso M).hom)).mp h
  -- Fold the expression for q before cancelling the unit isomorphism at the target.
  change (F.presheafHom M y).map ((Over.mapId U).inv.app T.unop).op q = _
  exact (Iso.eq_comp_inv ((F.map T.unop.hom.op.toLoc).toFunctor.mapIso
    (F.idIso y).symm)).mpr hp.symm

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
  -- The two compositors use the composite arrow expressed through the slice functor Over.map.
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
  let r := (F.overMapCompPresheafHomIso N Y g).inv.app T
    ((F.map T.unop.hom.op.toLoc).toFunctor.map (F.neutralizationSourceIso hS x g).inv ≫
      p ≫ (F.map T.unop.hom.op.toLoc).toFunctor.map (F.compIso f.op g.op (g ≫ f).op rfl y).hom)
  let q' := (F.overMapCompPresheafHomIso M y f).inv.app ((Over.map g).op.obj T)
    ((F.map (unop ((Over.map g).op.obj T)).hom.op.toLoc).toFunctor.map
      (F.neutralizationSourceIso hS x f).inv ≫ r)
  -- Package the successive inverse applications as the inverse of one equivalence.
  change (e ≪≫ (F.overMapCompPresheafHomIso M y (g ≫ f)).app T).toEquiv.symm
    ((F.map T.unop.hom.op.toLoc).toFunctor.map
      (F.neutralizationSourceIso hS x (g ≫ f)).inv ≫ p) = q'
  rw [Equiv.symm_apply_eq]
  -- Unfold the forward equivalence into the two presheaf isomorphism components.
  change (F.map T.unop.hom.op.toLoc).toFunctor.map
    (F.neutralizationSourceIso hS x (g ≫ f)).inv ≫ p =
      (F.overMapCompPresheafHomIso M y (g ≫ f)).hom.app T (e.hom q')
  have h := F.overMapCompPresheafHomIso_hom_comp_apply M y c T q'
  have hf' : (F.overMapCompPresheafHomIso M y f).hom.app ((Over.map g).op.obj T) q' =
      (F.map (unop ((Over.map g).op.obj T)).hom.op.toLoc).toFunctor.map
        (F.neutralizationSourceIso hS x f).inv ≫ r :=
    Iso.inv_hom_id_apply ((F.overMapCompPresheafHomIso M y f).app ((Over.map g).op.obj T)) _
  -- The arrows c.left and (Over.mk f).hom in the coherence lemma reduce to g and f.
  erw [hf'] at h
  exact (neutralizationPresheafHomComp_transport hS x f g y T p).trans h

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
  -- Unfold the composition of sheaf morphisms inside the torsor category and the
  -- restriction of a torsor morphism to its underlying presheaf map.
  change (((J.pseudofunctorOver (Type v')).mapComp' f.op.toLoc g.op.toLoc
      (g ≫ f).op.toLoc rfl).hom.toNatTrans.app
      ((b.neutralizationFunctor hS x U).obj y).sheaf).hom.app T
      ((b.neutralizationRestrictionIso hS x (g ≫ f) y).hom.hom.hom.app T p) =
    (b.neutralizationRestrictionIso hS x f y).hom.hom.hom.app ((Over.map g).op.obj T)
      ((b.neutralizationRestrictionIso hS x g
        ((F.map f.op.toLoc).toFunctor.obj y)).hom.hom.hom.app T
        (((b.neutralizationFunctor hS x W).map
          (F.compIso f.op g.op (g ≫ f).op rfl y).hom).hom.hom.app T p))
  -- The argument lies in the underlying presheaf of a restricted torsor.
  erw [GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app g f (g ≫ f) rfl _ T.unop]
  -- The arguments of the comparison lemmas are local morphisms, obtained by unfolding
  -- the sheaves of the Isom-torsor functor.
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
    (((F.presheafHom _ x).sectionsEquivHom PUnit).symm (presheafHomGlobalSection e.hom)))

/-- The trivialization sends a section of the band to the corresponding translate of the
restriction of the unit comparison at the chosen object. -/
@[simp]
lemma neutralizationTrivialIso_hom_app (T : (Over S)ᵒᵖ) (a : A.obj.obj (op T.unop.left)) :
    (b.neutralizationTrivialIso hS x).hom.hom.hom.app T
      (abelianSheafToGrpSheafObjEquiv A (op T.unop.left) (.ofAdd a)) =
      b.homAct ((F.map T.unop.hom.op.toLoc).toFunctor.map
        ((F.mapId' (hS.from S).op.toLoc
          (by rw [hS.hom_ext (hS.from S) (𝟙 S)]; rfl)).hom.toNatTrans.app x))
        (.ofAdd a) := by
  unfold neutralizationTrivialIso
  -- The target of the trivialization is the torsor given by the neutralization functor.
  erw [asIso_hom, Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app]
  refine (b.sheafHomTorsor_smul_ofAdd
    (x := (F.map (hS.from S).op.toLoc).toFunctor.obj x) (y := x)
    (IsGerbe.exists_covering_iso _ _) a _).trans ?_
  -- The inverse of sectionsEquivHom evaluates the natural transformation at default.
  exact congrArg (fun p ↦ b.homAct p (.ofAdd a))
    (presheafHomGlobalSection_app_apply _ T PUnit.unit)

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
    -- The associators in Cat have identity components. Unfold the strong transformation's
    -- components and the Cat morphisms to obtain the already proved restriction law.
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
    -- The compositor in h is indexed by the opposites of the site arrows, while the
    -- strong-transformation goal uses the original locally discrete arrows.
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
  -- Unfold the strong transformation's component functor to use the evaluation lemmas.
  change ((b.neutralizationFunctor hS x U).map (b.mulEquiv U y a).asIso.hom).hom.hom.app T p =
    ((Sheaf.torsorPseudofunctorAbelianBanding A).mulEquiv U
      ((b.neutralizationFunctor hS x U).obj y) a).asIso.hom.hom.hom.app T p
  -- The section p is typed through the sheaf of the component torsor of the transformation.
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

/-- The forward morphism of the neutralization equivalence preserves the band. -/
instance neutralizationTorsorEquivalence_hom_bandPreserving :
    BandPreserving b (Sheaf.torsorPseudofunctorAbelianBanding A)
      (b.neutralizationTorsorEquivalence hS x).hom := by
  rw [neutralizationTorsorEquivalence_hom]
  infer_instance

/-- The inverse equivalence also preserves the band. -/
instance neutralizationTorsorEquivalence_inv_bandPreserving :
    BandPreserving (Sheaf.torsorPseudofunctorAbelianBanding A) b
      (b.neutralizationTorsorEquivalence hS x).inv := by
  have := Sheaf.isGerbe_torsorPseudofunctor.{w} ((abelianSheafToGrpSheaf J).obj A)
  unfold neutralizationTorsorEquivalence
  infer_instance

end Transformation

end CategoryTheory.Pseudofunctor.AbelianBanding
