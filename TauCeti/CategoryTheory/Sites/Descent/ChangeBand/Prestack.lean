/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Restriction
public import TauCeti.CategoryTheory.Sites.Descent.EssSurj

import TauCeti.CategoryTheory.Limits.Shapes.IsTerminal
import TauCeti.CategoryTheory.Sites.Descent.Gerbe.MorphismPullback

/-!
# The change-of-band prestack of a banded gerbe

Let `F` be a gerbe on a site, banded by a sheaf of abelian groups `A`, and let `φ : A ⟶ B` be a
homomorphism of sheaves of abelian groups. This file constructs the change of band of `F` along `φ`
before stackification: the prestack in groupoids `changeBandPrestack` with the objects of `F` whose
sheaf of morphisms from `x` to `y` is the torsor `Isom(x, y)` with its structure group extended
along `φ`.

Over `U` its fibre is the groupoid `ChangeBandFiber`. An arrow `s : x ⟶ y` of this fibre is a
section over the terminal object of the slice, and its pullback along `f : V ⟶ U` restricts that
section to `f` and applies `changeBandHomRestrictionIso`. More generally the sections over `f` are
the arrows between the pullbacks (`ChangeBandFiber.sectionEquiv`), and a representative `[p, c]` is
the image of `p` translated by `c`. The coherence of `changeBandHomRestrictionIso` for identities
and composites makes the unit and composition isomorphisms of `F` natural for the new arrows, and
gives the identification of the presheaves of morphisms with the extended Isom torsors. The latter
are sheaves, so the construction is a prestack.

The coefficients `B(U)` act on the arrows of the fibre over `U` simply transitively, so translation
of the identity is an isomorphism of `B(U)` with every automorphism group. These isomorphisms are a
`B`-banding, and the comparison `toChangeBandPrestack` from `F` carries the band of `F` to it along
`φ`. Along an isomorphism `φ`, in particular the identity of `A`, the comparison is an equivalence.

Stackifying the prestack gives the change of band of `F` as a gerbe. The theorems
`exists_covering_nonempty_changeBandPrestack` and `exists_covering_iso_changeBandPrestack` are the
two local conditions of a gerbe before stackification.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.AbelianBanding`:

* `ChangeBandFiber.pullback`: the pullback functors, with `ChangeBandFiber.pullbackId` and
  `ChangeBandFiber.pullbackComp`.
* `ChangeBandFiber.sectionEquiv`: local sections of the extended Hom sheaf as arrows between
  pullbacks, with `ChangeBandFiber.sectionEquiv_mk`.
* `changeBandEssSurjExtension`: the fibres and pullback functors as an extension of `F` along
  essentially surjective functors (`CategoryTheory.Pseudofunctor.EssSurjExtension`), from which the
  pseudofunctor and the comparison from `F` are obtained.
* `changeBandPrestack`: the pseudofunctor, with `changeBandPrestackPresheafHomIso` and
  `isPrestack_changeBandPrestack`.
* `toChangeBandPrestack`: the strong transformation from `F`.
* `changeBandPrestackBanding`: the `B`-banding, with `bandCompatible_toChangeBandPrestack`.
* `toChangeBandPrestackEquivalence`: the equivalence when `φ` is an isomorphism, and
  `bandPreserving_toChangeBandPrestack_id` for the identity.

## References

* Martin Olsson, *Stacks* (lecture notes), Lemma 31.3 and Theorem 31.7.
* J. Giraud, *Cohomologie non abélienne*, Chapitre III, §1.3, for extension of the structure group.
* The pullback functors and their unit and composition isomorphisms follow the construction of the
  Hom-sheafification in `TauCeti.CategoryTheory.Sites.Descent.Stackification.Prestackification`.
-/

public noncomputable section

universe v u v' u'

open CategoryTheory Opposite Bicategory Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor.AbelianBanding

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {A B : Sheaf J AddCommGrpCat.{v'}}
  (b : F.AbelianBanding J A) [F.IsGerbe J] (φ : A ⟶ B)

section pullback

variable {U V : C} [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')] [HasWeakSheafify (J.over V) (Type v')]
  [(J.over V).WEqualsLocallyBijective (Type v')]

namespace ChangeBandFiber

variable {b φ}

/-- The pullback along `f : V ⟶ U` of an arrow of the changed-band fibre over `U`: the
corresponding section is restricted to `f` and then identified with a section of the extended Hom
sheaf of the pulled-back objects by `changeBandHomRestrictionIso`. -/
def pullbackHom (f : V ⟶ U) {x y : b.ChangeBandFiber φ U} (s : x ⟶ y) :
    (⟨(F.map f.op.toLoc).toFunctor.obj x.obj⟩ : b.ChangeBandFiber φ V) ⟶
      ⟨(F.map f.op.toLoc).toFunctor.obj y.obj⟩ :=
  (homEquiv b φ _ _).symm ((b.changeBandHomRestrictionIso φ f x.obj y.obj).hom.hom.app
    (op (Over.mk (𝟙 V))) (((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj.map
      (Over.mkIdTerminal.from ((Over.map f).obj (Over.mk (𝟙 V)))).op (homEquiv b φ x y s)))

/-- The section corresponding to a pulled-back arrow. -/
@[simp]
lemma homEquiv_pullbackHom (f : V ⟶ U) {x y : b.ChangeBandFiber φ U} (s : x ⟶ y) :
    homEquiv b φ _ _ (pullbackHom f s) =
      (b.changeBandHomRestrictionIso φ f x.obj y.obj).hom.hom.app
        (op (Over.mk (𝟙 V))) (((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj.map
          (Over.mkIdTerminal.from ((Over.map f).obj (Over.mk (𝟙 V)))).op (homEquiv b φ x y s)) :=
  Equiv.apply_symm_apply _ _

/-- Pullback preserves composition in the changed-band fibres. -/
@[simp, reassoc]
lemma pullbackHom_comp (f : V ⟶ U) {x y z : b.ChangeBandFiber φ U} (s : x ⟶ y) (t : y ⟶ z) :
    pullbackHom f (s ≫ t) = pullbackHom f s ≫ pullbackHom f t := by
  apply (homEquiv b φ _ _).injective
  rw [homEquiv_comp, homEquiv_pullbackHom, homEquiv_pullbackHom, homEquiv_pullbackHom,
    homEquiv_comp]
  exact (congrArg _ (NatTrans.naturality_apply (b.changeBandComp φ _ _ _).hom _ _).symm).trans
    (b.changeBandHomRestrictionIso_hom_changeBandComp φ f _ _ _ _ _ _)

/-- Pullback preserves the identities of the changed-band fibres. -/
@[simp]
lemma pullbackHom_id (f : V ⟶ U) (x : b.ChangeBandFiber φ U) :
    pullbackHom f (𝟙 x) = 𝟙 _ := by
  apply (homEquiv b φ _ _).injective
  rw [homEquiv_pullbackHom, homEquiv_id, homEquiv_id]
  refine Eq.trans (congrArg _ ?_) (b.changeBandHomRestrictionIso_hom_changeBandId φ f x.obj _)
  exact (NatTrans.naturality_apply (b.changeBandId φ x.obj).hom _ PUnit.unit).symm

/-- Pullback restricts the coefficient translating an arrow. -/
@[simp]
lemma pullbackHom_smul (f : V ⟶ U) {x y : b.ChangeBandFiber φ U}
    (a : Multiplicative (B.obj.obj (op U))) (s : x ⟶ y) :
    pullbackHom f (a • s) =
      (Multiplicative.ofAdd (B.obj.map f.op a.toAdd)) • pullbackHom f s := by
  apply (homEquiv b φ _ _).injective
  rw [homEquiv_smul, homEquiv_pullbackHom, homEquiv_pullbackHom, homEquiv_smul,
    Sheaf.Torsor.map_smul]
  have h : (Over.mkIdTerminal.from ((Over.map f).obj (Over.mk (𝟙 V)))).left = f := by
    simp
  have ha : ((abelianSheafToGrpSheaf (J.over U)).obj
        ((J.overPullback AddCommGrpCat U).obj B)).obj.map
        (Over.mkIdTerminal.from ((Over.map f).obj (Over.mk (𝟙 V)))).op
        (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B)
          (op (Over.mk (𝟙 U))) a) =
      abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B)
        (op ((Over.map f).obj (Over.mk (𝟙 V)))) (.ofAdd (B.obj.map f.op a.toAdd)) :=
    (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv _ _ _).trans
      (congrArg (fun k : V ⟶ U ↦ abelianSheafToGrpSheafObjEquiv
        ((J.overPullback AddCommGrpCat U).obj B) (op ((Over.map f).obj (Over.mk (𝟙 V))))
          (.ofAdd (B.obj.map k.op a.toAdd))) h)
  rw [ha]
  exact b.changeBandHomRestrictionIso_hom_smul φ f _ _ (op (Over.mk (𝟙 V))) _ _

/-- The comparison functors from the original fibres commute with pullback. -/
lemma pullbackHom_toChangeBandFiber_map (f : V ⟶ U) {x y : F.obj (.mk (op U))} (p : x ⟶ y) :
    pullbackHom f ((b.toChangeBandFiber φ).map p) =
      (b.toChangeBandFiber φ).map ((F.map f.op.toLoc).toFunctor.map p) := by
  apply (homEquiv b φ _ _).injective
  refine (homEquiv_pullbackHom f _).trans ?_
  refine (congrArg (fun k ↦ (b.changeBandHomRestrictionIso φ f x y).hom.hom.app _
    (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map _ k))
      (homEquiv_toChangeBandFiber_map b φ p)).trans ?_
  refine (congrArg ((b.changeBandHomRestrictionIso φ f x y).hom.hom.app _)
    (NatTrans.naturality_apply (b.toChangeBandHom φ x y).hom _ _).symm).trans ?_
  refine Eq.trans ?_ (homEquiv_toChangeBandFiber_map b φ _).symm
  exact (b.changeBandHomRestrictionIso_hom_toMap φ f x y (op (Over.mk (𝟙 V))) _).trans
    (congrArg ((b.toChangeBandHom φ _ _).hom.app _)
      (F.overMapCompPresheafHomIso_hom_app_presheafHomObjHomEquiv f p))

variable (b φ) in
/-- The pullback functor along `f : V ⟶ U` between the changed-band fibres. On objects it is the
pullback functor of `F`, and on arrows it is `pullbackHom`. -/
-- The body is exposed so that the pullback functor is that of `F` on objects by definition.
@[expose] def pullback (f : V ⟶ U) : b.ChangeBandFiber φ U ⥤ b.ChangeBandFiber φ V where
  obj x := ⟨(F.map f.op.toLoc).toFunctor.obj x.obj⟩
  map := pullbackHom f
  map_id := pullbackHom_id f
  map_comp := pullbackHom_comp f

@[simp]
lemma pullback_obj (f : V ⟶ U) (x : b.ChangeBandFiber φ U) :
    (pullback b φ f).obj x = ⟨(F.map f.op.toLoc).toFunctor.obj x.obj⟩ := (rfl)

@[simp]
lemma pullback_map (f : V ⟶ U) {x y : b.ChangeBandFiber φ U} (s : x ⟶ y) :
    (pullback b φ f).map s = pullbackHom f s := (rfl)

/-- An arrow of the changed-band fibre is a translate of the image of any parallel arrow of `F`. -/
lemma exists_smul_eq {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) (p : x.obj ⟶ y.obj) :
    ∃ a : Multiplicative (B.obj.obj (op U)), a • (b.toChangeBandFiber φ).map p = z :=
  MulAction.exists_smul_eq (Multiplicative (B.obj.obj (op U)))
    ((b.toChangeBandFiber φ).map p : x ⟶ y) z

/-- Composing a translated image with two other images translates the image of the composite. -/
lemma comp_smul_map_comp {x₀ x₁ x₂ x₃ : b.ChangeBandFiber φ U}
    (u : x₀.obj ⟶ x₁.obj) (p : x₁.obj ⟶ x₂.obj) (v : x₂.obj ⟶ x₃.obj)
    (a : Multiplicative (B.obj.obj (op U))) :
    (b.toChangeBandFiber φ).map u ≫ (a • (b.toChangeBandFiber φ).map p) ≫
      (b.toChangeBandFiber φ).map v = a • (b.toChangeBandFiber φ).map (u ≫ p ≫ v) := by
  simp only [changeBandFiber_smul_comp, changeBandFiber_comp_smul, Functor.map_comp]

end ChangeBandFiber

end pullback

section sections

variable {U : C} [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')] {V : C} [HasWeakSheafify (J.over V) (Type v')]
  [(J.over V).WEqualsLocallyBijective (Type v')]

namespace ChangeBandFiber

/-- The sections over `f : V ⟶ U` of the extended Hom sheaf from `x` to `y` are the arrows between
the pullbacks of `x` and `y` in the changed-band fibre over `V`. -/
def sectionEquiv (x y : F.obj (.mk (op U))) (f : V ⟶ U) :
    ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj (op (Over.mk f)) ≃
      ((⟨(F.map f.op.toLoc).toFunctor.obj x⟩ : b.ChangeBandFiber φ V) ⟶
        ⟨(F.map f.op.toLoc).toFunctor.obj y⟩) :=
  (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.mapIso
      (Over.mapMkIso (Z := Over.mk f) (𝟙 V) (Category.id_comp f)).op).toEquiv.trans
    ((((sheafToPresheaf (J.over V) (Type v')).mapIso
      (b.changeBandHomRestrictionIso φ f x y)).app (op (Over.mk (𝟙 V)))).toEquiv.trans
        (homEquiv b φ _ _).symm)

/-- The terminal section corresponding to the arrow given by a section `t` over `f`. -/
@[simp]
lemma homEquiv_sectionEquiv (x y : F.obj (.mk (op U))) (f : V ⟶ U)
    (t : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj (op (Over.mk f))) :
    homEquiv b φ _ _ (sectionEquiv b φ x y f t) =
      (b.changeBandHomRestrictionIso φ f x y).hom.hom.app (op (Over.mk (𝟙 V)))
        (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map
          (Over.mapObjMkIdHom (Over.mk f)).op t) :=
  Equiv.apply_symm_apply _ _

/-- A representative `[p, c]` over `f` corresponds to the image of `p`, translated by `c`. -/
@[simp]
lemma sectionEquiv_mk (x y : F.obj (.mk (op U))) (f : V ⟶ U)
    (p : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y)
    (c : B.obj.obj (op V)) :
    sectionEquiv b φ x y f (b.changeBandHomMk φ (T := op (Over.mk f)) p c) =
      Multiplicative.ofAdd c • (b.toChangeBandFiber φ).map p := by
  apply (homEquiv b φ _ _).injective
  refine (homEquiv_sectionEquiv b φ x y f _).trans ?_
  rw [b.changeBandHom_map_mk]
  refine (b.changeBandHomRestrictionIso_hom_mk φ f x y (op (Over.mk (𝟙 V))) _ _).trans ?_
  refine (congrArg₂ (b.changeBandHomMk φ (T := op (Over.mk (𝟙 V))))
    (F.overMapCompPresheafHomIso_hom_app_map_mapObjMkIdHom x y (Over.mk f) p)
    (show B.obj.map (Over.mapObjMkIdHom (Over.mk f)).left.op c = c by simp)).trans ?_
  refine (b.changeBandHomMk_def φ (T := op (Over.mk (𝟙 V))) (F.presheafHomObjHomEquiv p) c).trans ?_
  refine Eq.trans ?_ (homEquiv_smul b φ (.ofAdd c) ((b.toChangeBandFiber φ).map p)).symm
  rw [homEquiv_toChangeBandFiber_map]
  -- The two sides write the fibre objects through `Over.mk f` and through `f`.
  rfl

/-- The pullback along `f` of an arrow corresponds to the restriction of its section to `f`. -/
lemma pullbackHom_eq_sectionEquiv (f : V ⟶ U) {x y : b.ChangeBandFiber φ U} (s : x ⟶ y) :
    pullbackHom f s = sectionEquiv b φ x.obj y.obj f
      (((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj.map
        (Over.mkIdTerminal.from (Over.mk f)).op (homEquiv b φ x y s)) := by
  apply (homEquiv b φ _ _).injective
  rw [homEquiv_pullbackHom, homEquiv_sectionEquiv,
    Over.mkIdTerminal.map_op_map_from_op_apply]
  -- The two sides restrict along the same terminal arrow: the source of `Over.mapObjMkIdHom` is
  -- written with `(Over.mk f).hom` and `(Over.mk f).left`, which are `f` and `V` by definition.
  rfl

/-- Pulling back along `g : W ⟶ V` the arrow corresponding to a section over `f : V ⟶ U` gives the
arrow corresponding to its restriction to the composite `gf`, up to the images of the composition
isomorphisms of `F`. -/
lemma toChangeBandFiber_map_comp_pullbackHom_sectionEquiv_comp {W : C}
    [HasWeakSheafify (J.over W) (Type v')] [(J.over W).WEqualsLocallyBijective (Type v')]
    (x y : F.obj (.mk (op U))) (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U) (h : g ≫ f = gf)
    (t : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj (op (Over.mk f))) :
    (b.toChangeBandFiber φ).map ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app x) ≫
      pullbackHom g (sectionEquiv b φ x y f t) ≫
        (b.toChangeBandFiber φ).map ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
          (by rw [← h]; rfl)).inv.toNatTrans.app y) =
      sectionEquiv b φ x y gf (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map
        (Over.homMk g h : Over.mk gf ⟶ Over.mk f).op t) := by
  let E := ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf
  let p : Over.mk gf ⟶ Over.mk f := Over.homMk g h
  let m := Over.mkIdTerminal.from ((Over.map g).obj (Over.mk (𝟙 W)))
  have hm : ((Over.map f).map m).left = g := Over.map_map_left.trans (by simp [m])
  have hk : ((Over.mapCompOfHom p).hom.app (Over.mk (𝟙 W)) ≫ (Over.map f).map m) ≫
      Over.mapObjMkIdHom (Over.mk f) = Over.mapObjMkIdHom (Over.mk gf) ≫ p := by
    ext
    simp only [Over.mk_left, Over.mk_hom, Over.map_obj_left, Functor.comp_obj, Iso.trans_hom,
      NatTrans.comp_app, Over.comp_left, Over.mapCongr_hom_app_left, Over.mapComp_hom_app_left,
      Category.comp_id, Category.id_comp, Over.mapMkIso_hom_left, Over.homMk_left, p]
    exact hm
  have hE := congrArg (fun q ↦ E.obj.map q.op t) hk
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hE
  have hR := NatTrans.naturality_apply (b.changeBandHomRestrictionIso φ f x y).hom.hom m.op
    (E.obj.map (Over.mapObjMkIdHom (Over.mk f)).op t)
  have hC := ConcreteCategory.congr_hom (NatTrans.congr_app
    (b.changeBandHomRestrictionIso_hom_hom_mapComp' φ x y f g gf h) (op (Over.mk (𝟙 W))))
    (E.obj.map ((Over.map f).map m).op (E.obj.map (Over.mapObjMkIdHom (Over.mk f)).op t))
  apply (homEquiv b φ _ _).injective
  refine (homEquiv_toChangeBandFiber_map_comp_comp b φ _ _ _).trans ?_
  refine Eq.trans ?_ (homEquiv_sectionEquiv b φ x y gf _).symm
  refine (congrArg ((b.changeBandHomMap φ _ _).hom.app _) ((homEquiv_pullbackHom g _).trans
    (congrArg (fun k ↦ (b.changeBandHomRestrictionIso φ g _ _).hom.hom.app _
      (((b.changeBandHomFunctor φ V).obj (_, _)).sheaf.obj.map m.op k))
        (homEquiv_sectionEquiv b φ x y f t)))).trans ?_
  refine (congrArg (fun k ↦ (b.changeBandHomMap φ _ _).hom.app _
    ((b.changeBandHomRestrictionIso φ g _ _).hom.hom.app _ k)) hR.symm).trans (hC.trans ?_)
  exact congrArg ((b.changeBandHomRestrictionIso φ gf x y).hom.hom.app _) hE

/-- The arrow corresponding to a section over the terminal object is the arrow given by that
section, up to the images of the unit isomorphisms of `F`. -/
lemma sectionEquiv_id {x y : b.ChangeBandFiber φ U} (s : x ⟶ y) :
    sectionEquiv b φ x.obj y.obj (𝟙 U) (homEquiv b φ x y s) =
      (b.toChangeBandFiber φ).map ((F.mapId' (𝟙 U).op.toLoc (by simp)).hom.toNatTrans.app x.obj) ≫
        s ≫ (b.toChangeBandFiber φ).map
          ((F.mapId' (𝟙 U).op.toLoc (by simp)).inv.toNatTrans.app y.obj) := by
  have hC := ConcreteCategory.congr_hom (NatTrans.congr_app
    (b.changeBandHomRestrictionIso_hom_hom_mapId' φ x.obj y.obj) (op (Over.mk (𝟙 U))))
    (((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj.map
      (Over.mapObjMkIdHom (Over.mk (𝟙 U))).op (homEquiv b φ x y s))
  apply (homEquiv b φ _ _).injective
  refine (homEquiv_sectionEquiv b φ _ _ _ _).trans (hC.trans
    (Eq.trans ?_ (homEquiv_toChangeBandFiber_map_comp_comp b φ _ _ _).symm))
  refine congrArg ((b.changeBandHomMap φ _ _).hom.app _) ?_
  refine (Functor.map_comp_apply
    ((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj _ _ _).symm.trans ?_
  refine (congrArg (fun k ↦ ((b.changeBandHomFunctor φ U).obj
    (op x.obj, y.obj)).sheaf.obj.map k (homEquiv b φ x y s))
      (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ (𝟙 _)))).trans ?_
  exact Functor.map_id_apply ((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj _
    (homEquiv b φ x y s)

variable (U) in
/-- The unit isomorphisms of the pullback functors between the changed-band fibres are the images
of those of `F`. -/
def pullbackId : pullback b φ (𝟙 U) ≅ 𝟭 (b.ChangeBandFiber φ U) :=
  NatIso.ofComponents (fun x ↦ (b.toChangeBandFiber φ).mapIso
      ((Cat.Hom.toNatIso (F.mapId' (𝟙 U).op.toLoc (by simp))).app x.obj)) fun {x y} s ↦ by
    have h := (pullbackHom_eq_sectionEquiv b φ (𝟙 U) s).trans
      ((congrArg _ (Over.mkIdTerminal.map_from_self_op_apply _ _)).trans
        (sectionEquiv_id b φ s))
    exact (Iso.eq_comp_inv _).1 (h.trans (Category.assoc _ _ _).symm)

@[simp]
lemma pullbackId_hom_app (x : b.ChangeBandFiber φ U) :
    (pullbackId b φ U).hom.app x = (b.toChangeBandFiber φ).map
      ((F.mapId' (𝟙 U).op.toLoc (by simp)).hom.toNatTrans.app x.obj) := (rfl)

@[simp]
lemma pullbackId_inv_app (x : b.ChangeBandFiber φ U) :
    (pullbackId b φ U).inv.app x = (b.toChangeBandFiber φ).map
      ((F.mapId' (𝟙 U).op.toLoc (by simp)).inv.toNatTrans.app x.obj) := (rfl)

variable {W : C} [HasWeakSheafify (J.over W) (Type v')]
  [(J.over W).WEqualsLocallyBijective (Type v')]

/-- The composition isomorphisms of the pullback functors between the changed-band fibres are the
images of those of `F`. -/
def pullbackComp (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U) (h : g ≫ f = gf) :
    pullback b φ gf ≅ pullback b φ f ⋙ pullback b φ g :=
  NatIso.ofComponents (fun x ↦ (b.toChangeBandFiber φ).mapIso
      ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl))).app x.obj)) fun {x y} s ↦ by
    let E := ((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj
    have hK := toChangeBandFiber_map_comp_pullbackHom_sectionEquiv_comp b φ x.obj y.obj f g gf h
      (E.map (Over.mkIdTerminal.from (Over.mk f)).op (homEquiv b φ x y s))
    rw [Over.mkIdTerminal.map_op_map_from_op_apply,
      ← pullbackHom_eq_sectionEquiv, ← pullbackHom_eq_sectionEquiv] at hK
    exact (Iso.eq_comp_inv _).1 (hK.symm.trans (Category.assoc _ _ _).symm)

@[simp]
lemma pullbackComp_hom_app (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U) (h : g ≫ f = gf)
    (x : b.ChangeBandFiber φ U) :
    (pullbackComp b φ f g gf h).hom.app x = (b.toChangeBandFiber φ).map
      ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app x.obj) := (rfl)

@[simp]
lemma pullbackComp_inv_app (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U) (h : g ≫ f = gf)
    (x : b.ChangeBandFiber φ U) :
    (pullbackComp b φ f g gf h).inv.app x = (b.toChangeBandFiber φ).map
      ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app x.obj) := (rfl)

variable {b φ}

/-- The pullback along a composite is the iterated pullback conjugated by the composition
isomorphisms. -/
lemma pullbackHom_eq_pullbackHom_pullbackHom (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U)
    (h : g ≫ f = gf) {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) :
    pullbackHom gf z = (b.toChangeBandFiber φ).map ((F.mapComp' f.op.toLoc g.op.toLoc
        gf.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x.obj) ≫
      pullbackHom g (pullbackHom f z) ≫ (b.toChangeBandFiber φ).map ((F.mapComp' f.op.toLoc
        g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app y.obj) := by
  have e := (pullbackComp b φ f g gf h).hom.naturality z
  simp only [Functor.comp_map, pullback_map, pullbackComp_hom_app] at e
  exact ((Iso.eq_comp_inv ((b.toChangeBandFiber φ).mapIso ((Cat.Hom.toNatIso
    (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← h]; rfl))).app y.obj))).2 e).trans
      (Category.assoc _ _ _)

/-- The iterated pullback is the pullback along the composite conjugated by the inverse
composition isomorphisms. -/
lemma pullbackHom_pullbackHom_eq_pullbackHom (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U)
    (h : g ≫ f = gf) {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) :
    pullbackHom g (pullbackHom f z) =
      (b.toChangeBandFiber φ).map ((F.mapComp' f.op.toLoc g.op.toLoc
        gf.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app x.obj) ≫
      pullbackHom gf z ≫ (b.toChangeBandFiber φ).map ((F.mapComp' f.op.toLoc
        g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app y.obj) := by
  let Ex := (pullbackComp b φ f g gf h).app x
  let Ey := (pullbackComp b φ f g gf h).app y
  have e : pullbackHom gf z = Ex.hom ≫ pullbackHom g (pullbackHom f z) ≫ Ey.inv :=
    pullbackHom_eq_pullbackHom_pullbackHom f g gf h z
  exact ((Iso.comp_inv_eq Ey).1 ((Iso.inv_comp_eq Ex).2 e).symm).trans (Category.assoc _ _ _)

/-- A translate `a • p` of the image of an arrow `p` of `F` restricts along `g` to the translate
of the image of the restriction of `p` by the restriction of `a`. -/
lemma pullbackHom_eq_smul_pullHom (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U)
    (h : g ≫ f = gf) {x y : b.ChangeBandFiber φ U} (z : x ⟶ y)
    (p : (F.map f.op.toLoc).toFunctor.obj x.obj ⟶ (F.map f.op.toLoc).toFunctor.obj y.obj)
    (a : Multiplicative (B.obj.obj (op V)))
    (hz : pullbackHom f z = a • (b.toChangeBandFiber φ).map p) :
    pullbackHom gf z = Multiplicative.ofAdd (B.obj.map g.op a.toAdd) •
      (b.toChangeBandFiber φ).map (pullHom p g gf gf h h) := by
  refine (pullbackHom_eq_pullbackHom_pullbackHom f g gf h z).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t ≫ _) ((congrArg (pullbackHom g) hz).trans
    ((pullbackHom_smul g a _).trans (congrArg _ (pullbackHom_toChangeBandFiber_map g p))))).trans ?_
  exact comp_smul_map_comp _ _ _ _

end ChangeBandFiber

end sections

section pseudofunctor

open ChangeBandFiber

variable [∀ U : C, HasWeakSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]

/-- The changed-band fibres of `F`, with their pullback functors and the comparison functors
`toChangeBandFiber`, as an extension of `F` along essentially surjective functors. The unit and
composition isomorphisms are the images under `toChangeBandFiber` of those of `F`. -/
-- The body is exposed so that the fibres and pullback functors are definitionally
-- `ChangeBandFiber` and `ChangeBandFiber.pullback`, as needed to state the component formulas.
@[expose] def changeBandEssSurjExtension : F.EssSurjExtension :=
  EssSurjExtension.ofStrict
    (fun U ↦ Cat.of (b.ChangeBandFiber φ U.unop))
    (fun U ↦ b.toChangeBandFiber φ (U := U.unop))
    (fun _ ↦ b.essSurj_toChangeBandFiber φ)
    (fun _ _ f ↦ pullback b φ f.unop)
    (fun U ↦ pullbackId b φ U.unop)
    (fun _ _ _ f g fg h ↦ pullbackComp b φ f.unop g.unop fg.unop (by rw [← h]; rfl))
    (fun _ _ _ _ ↦ rfl)
    -- The fibre objects agree by definition, so the heterogeneous equalities are homogeneous.
    (fun _ _ f _ _ p ↦ heq_of_eq
      (pullbackHom_toChangeBandFiber_map (b := b) (φ := φ) f.unop p).symm)
    (fun _ x ↦ heq_of_eq (pullbackId_hom_app b φ (.mk x)))
    (fun _ _ _ f g fg h x ↦ heq_of_eq
      (pullbackComp_hom_app b φ f.unop g.unop fg.unop (by rw [← h]; rfl) (.mk x)))

/-- The values of `changeBandEssSurjExtension` are the fibres `ChangeBandFiber`. -/
@[simp]
lemma changeBandEssSurjExtension_obj (U : Cᵒᵖ) :
    (b.changeBandEssSurjExtension φ).obj U = Cat.of (b.ChangeBandFiber φ U.unop) :=
  EssSurjExtension.ofStrict_obj ..

/-- The functors from the fibres of `F` are the comparison functors. -/
@[simp]
lemma changeBandEssSurjExtension_toObj (U : Cᵒᵖ) :
    (b.changeBandEssSurjExtension φ).toObj U = b.toChangeBandFiber φ :=
  EssSurjExtension.ofStrict_toObj ..

/-- The functors of `changeBandEssSurjExtension` are the pullback functors. -/
@[simp]
lemma changeBandEssSurjExtension_map {U V : Cᵒᵖ} (f : U ⟶ V) :
    (b.changeBandEssSurjExtension φ).map f = pullback b φ f.unop :=
  EssSurjExtension.ofStrict_map ..

/-- The unit isomorphisms of `changeBandEssSurjExtension` are those of the pullback functors. -/
@[simp]
lemma changeBandEssSurjExtension_mapId (U : Cᵒᵖ) :
    (b.changeBandEssSurjExtension φ).mapId U = pullbackId b φ U.unop :=
  EssSurjExtension.ofStrict_mapId ..

/-- The composition isomorphisms of `changeBandEssSurjExtension` are those of the pullback
functors. -/
@[simp]
lemma changeBandEssSurjExtension_mapComp {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W)
    (h : f ≫ g = fg) :
    (b.changeBandEssSurjExtension φ).mapComp f g fg h =
      pullbackComp b φ f.unop g.unop fg.unop (by rw [← h]; rfl) :=
  EssSurjExtension.ofStrict_mapComp ..

/-- The comparison isomorphisms of `changeBandEssSurjExtension` are identities. -/
@[simp]
lemma changeBandEssSurjExtension_toObjIso_hom_app {U V : Cᵒᵖ} (f : U ⟶ V) (x : F.obj (.mk U)) :
    ((b.changeBandEssSurjExtension φ).toObjIso f).hom.app x = 𝟙 _ :=
  (EssSurjExtension.ofStrict_toObjIso_hom_app ..).trans (eqToHom_refl _ _)

/-- The inverse comparison isomorphisms of `changeBandEssSurjExtension` are identities. -/
@[simp]
lemma changeBandEssSurjExtension_toObjIso_inv_app {U V : Cᵒᵖ} (f : U ⟶ V) (x : F.obj (.mk U)) :
    ((b.changeBandEssSurjExtension φ).toObjIso f).inv.app x = 𝟙 _ :=
  (EssSurjExtension.ofStrict_toObjIso_inv_app ..).trans (eqToHom_refl _ _)

/-- The change of band, before stackification, of an `A`-banded gerbe `F` along `φ : A ⟶ B`. Its
objects and its pullbacks of objects are those of `F`. Its arrows over `U` are the sections over
`U` of the Isom torsors of `F` extended along `φ` (`ChangeBandFiber`), pulled back by
`ChangeBandFiber.pullbackHom`, and its unit and composition isomorphisms are the images of those of
`F`. It is a prestack in groupoids (`isPrestack_changeBandPrestack`) with a `B`-banding
(`changeBandPrestackBanding`); in general it is not a stack. -/
@[expose] def changeBandPrestack : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'} :=
  (b.changeBandEssSurjExtension φ).pseudofunctor

/-- The fibre of the change-of-band prestack over `U` is the changed-band groupoid. -/
@[simp]
lemma changeBandPrestack_obj (U : LocallyDiscrete Cᵒᵖ) :
    (b.changeBandPrestack φ).obj U = Cat.of (b.ChangeBandFiber φ U.as.unop) :=
  ((b.changeBandEssSurjExtension φ).pseudofunctor_obj U).trans (b.changeBandEssSurjExtension_obj ..)

/-- The pullback functors of the change-of-band prestack are `ChangeBandFiber.pullback`. -/
@[simp]
lemma changeBandPrestack_map_toFunctor {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) :
    ((b.changeBandPrestack φ).map f).toFunctor = pullback b φ f.as.unop :=
  ((b.changeBandEssSurjExtension φ).pseudofunctor_map_toFunctor f).trans
    (b.changeBandEssSurjExtension_map ..)

/-- The unit isomorphisms of the change-of-band prestack are the images of those of `F`. -/
@[simp]
lemma changeBandPrestack_mapId_hom_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (x : b.ChangeBandFiber φ U.as.unop) :
    ((b.changeBandPrestack φ).mapId U).hom.toNatTrans.app x = (b.toChangeBandFiber φ).map
      ((F.mapId' (𝟙 U.as.unop).op.toLoc (by simp)).hom.toNatTrans.app x.obj) :=
  ((b.changeBandEssSurjExtension φ).pseudofunctor_mapId_hom_toNatTrans_app U x).trans
    ((congrArg (fun e : pullback b φ (𝟙 U.as.unop) ≅ 𝟭 _ ↦ e.hom.app x)
      (b.changeBandEssSurjExtension_mapId φ U.as)).trans (pullbackId_hom_app b φ x))

/-- The inverse unit isomorphisms of the change-of-band prestack are the images of those of
`F`. -/
@[simp]
lemma changeBandPrestack_mapId_inv_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (x : b.ChangeBandFiber φ U.as.unop) :
    ((b.changeBandPrestack φ).mapId U).inv.toNatTrans.app x = (b.toChangeBandFiber φ).map
      ((F.mapId' (𝟙 U.as.unop).op.toLoc (by simp)).inv.toNatTrans.app x.obj) :=
  ((b.changeBandEssSurjExtension φ).pseudofunctor_mapId_inv_toNatTrans_app U x).trans
    ((congrArg (fun e : pullback b φ (𝟙 U.as.unop) ≅ 𝟭 _ ↦ e.inv.app x)
      (b.changeBandEssSurjExtension_mapId φ U.as)).trans (pullbackId_inv_app b φ x))

/-- The comparison isomorphisms `mapComp'` of the change-of-band prestack are the images of those
of `F`. -/
@[simp]
lemma changeBandPrestack_mapComp'_hom_toNatTrans_app {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (x : b.ChangeBandFiber φ U.as.unop) :
    ((b.changeBandPrestack φ).mapComp' f g fg h).hom.toNatTrans.app x =
      (b.toChangeBandFiber φ).map ((F.mapComp' f g fg h).hom.toNatTrans.app x.obj) :=
  (b.changeBandEssSurjExtension φ).pseudofunctor_mapComp'_hom_toNatTrans_app f g fg h x

/-- The inverse comparison isomorphisms `mapComp'` of the change-of-band prestack are the images of
those of `F`. -/
@[simp]
lemma changeBandPrestack_mapComp'_inv_toNatTrans_app {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (x : b.ChangeBandFiber φ U.as.unop) :
    ((b.changeBandPrestack φ).mapComp' f g fg h).inv.toNatTrans.app x =
      (b.toChangeBandFiber φ).map ((F.mapComp' f g fg h).inv.toNatTrans.app x.obj) :=
  (b.changeBandEssSurjExtension φ).pseudofunctor_mapComp'_inv_toNatTrans_app f g fg h x

/-- The fibres of the change-of-band prestack are groupoids. -/
instance isGroupoid_changeBandPrestack_obj (U : LocallyDiscrete Cᵒᵖ) :
    IsGroupoid ((b.changeBandPrestack φ).obj U) :=
  inferInstanceAs (IsGroupoid (b.ChangeBandFiber φ U.as.unop))

/-- The presheaves of morphisms of the change-of-band prestack are the extended Hom sheaves
`changeBandHomFunctor`. -/
def changeBandPrestackPresheafHomIso {U : C} (x y : F.obj (.mk (op U))) :
    ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj ≅
      (b.changeBandPrestack φ).presheafHom (S := U) (⟨x⟩ : b.ChangeBandFiber φ U)
        (⟨y⟩ : b.ChangeBandFiber φ U) :=
  (b.changeBandEssSurjExtension φ).presheafHomIso _ _ _ (fun T ↦ sectionEquiv b φ x y T.hom)
    fun {T T'} p ↦ toChangeBandFiber_map_comp_pullbackHom_sectionEquiv_comp b φ x y T.hom p.left
      T'.hom (Over.w p)

/-- The components of `changeBandPrestackPresheafHomIso` are the bijections `sectionEquiv`. -/
@[simp]
lemma changeBandPrestackPresheafHomIso_hom_app_apply {U : C} (x y : F.obj (.mk (op U)))
    (T : (Over U)ᵒᵖ) (t : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    (b.changeBandPrestackPresheafHomIso φ x y).hom.app T t =
      sectionEquiv b φ x y T.unop.hom t := (rfl)

/-- The components of the inverse of `changeBandPrestackPresheafHomIso` are the inverses of the
bijections `sectionEquiv`. -/
@[simp]
lemma changeBandPrestackPresheafHomIso_inv_app_apply {U : C} (x y : F.obj (.mk (op U)))
    (T : (Over U)ᵒᵖ) (ψ : ((b.changeBandPrestack φ).presheafHom (S := U)
      (⟨x⟩ : b.ChangeBandFiber φ U) (⟨y⟩ : b.ChangeBandFiber φ U)).obj T) :
    (b.changeBandPrestackPresheafHomIso φ x y).inv.app T ψ =
      (sectionEquiv b φ x y T.unop.hom).symm ψ := (rfl)

/-- The change-of-band prestack is a prestack: its presheaves of morphisms are the extended Hom
sheaves. -/
instance isPrestack_changeBandPrestack : (b.changeBandPrestack φ).IsPrestack J :=
  (b.changeBandEssSurjExtension φ).isPrestack J fun x y ↦
    (Presheaf.isSheaf_of_iso_iff (b.changeBandPrestackPresheafHomIso φ x y)).1
      ((b.changeBandHomFunctor φ _).obj (_, _)).sheaf.property

/-- The strong transformation from `F` to its change-of-band prestack, with components the
comparison functors `toChangeBandFiber` and identity naturality isomorphisms. -/
@[expose] def toChangeBandPrestack : StrongTrans F (b.changeBandPrestack φ) :=
  (b.changeBandEssSurjExtension φ).strongTrans

/-- The component of `toChangeBandPrestack` at `U` is the comparison functor
`toChangeBandFiber`. -/
@[simp]
lemma toChangeBandPrestack_app_toFunctor (a : LocallyDiscrete Cᵒᵖ) :
    ((b.toChangeBandPrestack φ).app a).toFunctor = b.toChangeBandFiber φ :=
  ((b.changeBandEssSurjExtension φ).strongTrans_app_toFunctor a).trans
    (b.changeBandEssSurjExtension_toObj ..)

/-- The naturality isomorphisms of `toChangeBandPrestack` are identities. -/
@[simp]
lemma toChangeBandPrestack_naturality_hom_toNatTrans_app {a c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ c)
    (x : F.obj a) : ((b.toChangeBandPrestack φ).naturality f).hom.toNatTrans.app x = 𝟙 _ :=
  ((b.changeBandEssSurjExtension φ).strongTrans_naturality_hom_toNatTrans_app f x).trans
    (b.changeBandEssSurjExtension_toObjIso_hom_app ..)

/-- The inverse naturality isomorphisms of `toChangeBandPrestack` are identities. -/
@[simp]
lemma toChangeBandPrestack_naturality_inv_toNatTrans_app {a c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ c)
    (x : F.obj a) : ((b.toChangeBandPrestack φ).naturality f).inv.toNatTrans.app x = 𝟙 _ :=
  ((b.changeBandEssSurjExtension φ).strongTrans_naturality_inv_toNatTrans_app f x).trans
    (b.changeBandEssSurjExtension_toObjIso_inv_app ..)

end pseudofunctor

section banding

open ChangeBandFiber

variable [∀ U : C, HasWeakSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]

/-- The induced `B`-banding of the change-of-band prestack: a coefficient in `B(U)` acts on an
object over `U` by translating its identity. -/
def changeBandPrestackBanding : (b.changeBandPrestack φ).AbelianBanding J B where
  mulEquiv U x := b.changeBandFiberAutEquiv φ x
  mapAut_mulEquiv {U V} f x a := Aut.ext <| Iso.ext <| by
    refine (congrArg (pullbackHom f)
      (b.changeBandFiberAutEquiv_apply_asIso_hom φ x a)).trans ?_
    refine (pullbackHom_smul f a (𝟙 x)).trans ?_
    refine (congrArg _ (pullbackHom_id f x)).trans ?_
    exact (b.changeBandFiberAutEquiv_apply_asIso_hom φ _ _).symm
  autMulEquivOfIso_mulEquiv e a := b.autMulEquivOfIso_changeBandFiberAutEquiv φ e a

/-- The band automorphism of a coefficient is the translate of the identity. -/
@[simp]
lemma changeBandPrestackBanding_mulEquiv (U : C) (x : b.ChangeBandFiber φ U) :
    (b.changeBandPrestackBanding φ).mulEquiv U x = b.changeBandFiberAutEquiv φ x := (rfl)

/-- The band automorphism of a coefficient `a` is the translate of the identity by `a`, as an
arrow of the change-of-band prestack. -/
lemma changeBandPrestackBanding_mulEquiv_asIso_hom {U : C} (x : b.ChangeBandFiber φ U)
    (a : Multiplicative (B.obj.obj (op U))) :
    ((b.changeBandPrestackBanding φ).mulEquiv U x a).asIso.hom = a • 𝟙 x :=
  (congrArg (fun e ↦ (e a).asIso.hom) (b.changeBandPrestackBanding_mulEquiv φ U x)).trans
    (b.changeBandFiberAutEquiv_apply_asIso_hom φ x a)

/-- The translate `a • s` of an arrow of the change-of-band prestack is the action of `a` for the
induced banding. -/
@[simp]
lemma changeBandPrestackBanding_homAct {U : C} {x y : b.ChangeBandFiber φ U} (s : x ⟶ y)
    (a : Multiplicative (B.obj.obj (op U))) :
    (b.changeBandPrestackBanding φ).homAct s a = a • s := by
  -- `homAct_def` composes in the value of the prestack, which `erw` identifies with the fibre.
  erw [homAct_def, b.changeBandPrestackBanding_mulEquiv_asIso_hom φ y a]
  exact (changeBandFiber_comp_smul b φ a s (𝟙 y)).trans (congrArg (a • ·) (Category.comp_id s))

/-- The strong transformation from `F` to its change-of-band prestack is compatible with the
homomorphism `φ` of bands. -/
instance bandCompatible_toChangeBandPrestack :
    BandCompatible φ b (b.changeBandPrestackBanding φ) (b.toChangeBandPrestack φ) :=
  (bandCompatible_iff_map_mulEquiv_hom _ φ _).2 fun U x a ↦ by
    have h := b.toChangeBandFiber_map_homAct φ (𝟙 x) a
    rw [homAct_def, Category.id_comp, Functor.map_id] at h
    -- The component of `toChangeBandPrestack` at `U` is `toChangeBandFiber` by definition.
    exact h.trans (b.changeBandFiberAutEquiv_apply_asIso_hom φ _ _).symm

/-- Along the identity of the band, the transformation to the change-of-band prestack preserves the
bands. -/
instance bandPreserving_toChangeBandPrestack_id :
    BandPreserving b (b.changeBandPrestackBanding (𝟙 A)) (b.toChangeBandPrestack (𝟙 A)) :=
  (bandCompatible_id_iff _).1 (b.bandCompatible_toChangeBandPrestack (𝟙 A))

end banding

section isIso

variable [IsIso φ]

variable [∀ U : C, HasWeakSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]

/-- Change of band along an isomorphism, in particular along the identity, does not change the
fibres up to equivalence. -/
instance isEquivalence_toChangeBandPrestack_app (a : LocallyDiscrete Cᵒᵖ) :
    ((b.toChangeBandPrestack φ).app a).toFunctor.IsEquivalence := by
  have : (b.toChangeBandFiber φ (U := a.as.unop)).Full :=
    (b.fullyFaithfulToChangeBandFiber φ).full
  have : (b.toChangeBandFiber φ (U := a.as.unop)).Faithful :=
    (b.fullyFaithfulToChangeBandFiber φ).faithful
  exact { : (b.toChangeBandFiber φ (U := a.as.unop)).IsEquivalence }

open scoped Pseudofunctor.StrongTrans in
/-- Along an isomorphism of coefficient sheaves, in particular along the identity, `F` is
equivalent to its change-of-band prestack. -/
def toChangeBandPrestackEquivalence : Bicategory.Equivalence F (b.changeBandPrestack φ) :=
  (b.toChangeBandPrestack φ).equivalenceOfIsEquivalence

open scoped Pseudofunctor.StrongTrans in
@[simp]
lemma toChangeBandPrestackEquivalence_hom :
    (b.toChangeBandPrestackEquivalence φ).hom = b.toChangeBandPrestack φ := (rfl)

/-- Along an isomorphism of coefficient sheaves the change-of-band prestack is already a gerbe. -/
theorem isGerbe_changeBandPrestack_of_isIso : (b.changeBandPrestack φ).IsGerbe J :=
  isGerbe_target_of_isEquivalence (b.toChangeBandPrestack φ) fun _ ↦ inferInstance

end isIso

section locality

variable [∀ U : C, HasWeakSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]

/-- The change-of-band prestack of a gerbe has objects locally. -/
theorem exists_covering_nonempty_changeBandPrestack (U : C) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((b.changeBandPrestack φ).obj (.mk (op V))) := by
  obtain ⟨R, hR, h⟩ := IsGerbe.exists_covering_nonempty (F := F) (J := J) U
  exact ⟨R, hR, fun V f hf ↦ (h f hf).map (b.toChangeBandFiber φ).obj⟩

/-- Any two objects of the change-of-band prestack of a gerbe are locally isomorphic. -/
theorem exists_covering_iso_changeBandPrestack {U : C}
    (x y : (b.changeBandPrestack φ).obj (.mk (op U))) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty (((b.changeBandPrestack φ).map f.op.toLoc).toFunctor.obj x ≅
        ((b.changeBandPrestack φ).map f.op.toLoc).toFunctor.obj y) :=
  GerbeMorphismPullback.exists_covering_iso_map (b.toChangeBandPrestack φ)
    (IsGerbe.exists_covering_iso (J := J) (ChangeBandFiber.obj (φ := φ) x)
      (ChangeBandFiber.obj (φ := φ) y))

end locality

end CategoryTheory.Pseudofunctor.AbelianBanding
