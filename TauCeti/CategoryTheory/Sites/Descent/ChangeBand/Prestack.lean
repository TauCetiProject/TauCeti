/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Restriction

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
* `changeBandPrestack`: the pseudofunctor, with `changeBandPrestackPresheafHomIso` and
  `isPrestack_changeBandPrestack`.
* `toChangeBandPrestack`: the strong transformation from `F`.
* `changeBandPrestackBanding`: the `B`-banding, with `bandCompatible_toChangeBandPrestack`.
* `toChangeBandPrestackEquivalence`: the equivalence when `φ` is an isomorphism, and
  `bandPreserving_toChangeBandPrestack_id` for the identity.

## References

* Martin Olsson, *Stacks* (lecture notes), Lemma 31.3 and Theorem 31.7.
* J. Giraud, *Cohomologie non abélienne*, Chapitre III, §1.3, for extension of the structure group.
* The pseudofunctor and the comparison from `F` follow the construction of the Hom-sheafification
  in `TauCeti.CategoryTheory.Sites.Descent.Stackification.Prestackification`.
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
    homEquiv_comp, b.changeBandComp_map]
  exact b.changeBandHomRestrictionIso_hom_comp φ f _ _ _ _ _ _

/-- Pullback preserves the identities of the changed-band fibres. -/
@[simp]
lemma pullbackHom_id (f : V ⟶ U) (x : b.ChangeBandFiber φ U) :
    pullbackHom f (𝟙 x) = 𝟙 _ := by
  apply (homEquiv b φ _ _).injective
  rw [homEquiv_pullbackHom, homEquiv_id, homEquiv_id]
  refine Eq.trans (congrArg _ ?_) (b.changeBandHomRestrictionIso_hom_id φ f x.obj _)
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

end ChangeBandFiber

/-- The comparison functors `toChangeBandFiber` commute with the pullback functors, through identity
isomorphisms. -/
def toChangeBandFiberNatIso (f : V ⟶ U) :
    (F.map f.op.toLoc).toFunctor ⋙ b.toChangeBandFiber φ ≅
      b.toChangeBandFiber φ ⋙ ChangeBandFiber.pullback b φ f :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun p ↦
    (Category.comp_id _).trans ((ChangeBandFiber.pullbackHom_toChangeBandFiber_map f p).symm.trans
      (Category.id_comp _).symm)

@[simp]
lemma toChangeBandFiberNatIso_hom_app (f : V ⟶ U) (x : F.obj (.mk (op U))) :
    (b.toChangeBandFiberNatIso φ f).hom.app x = 𝟙 _ := (rfl)

@[simp]
lemma toChangeBandFiberNatIso_inv_app (f : V ⟶ U) (x : F.obj (.mk (op U))) :
    (b.toChangeBandFiberNatIso φ f).inv.app x = 𝟙 _ := (rfl)

/-- The comparison functors to the changed-band fibres are essentially surjective: the two fibres
have the same objects. -/
instance essSurj_toChangeBandFiber : (b.toChangeBandFiber φ (U := U)).EssSurj where
  mem_essImage x := ⟨x.obj, ⟨Iso.refl _⟩⟩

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
  rw [homEquiv_pullbackHom, homEquiv_sectionEquiv, ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun k ↦ (b.changeBandHomRestrictionIso φ f x.obj y.obj).hom.hom.app _
    (((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj.map k _))
      (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _))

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
    (b.changeBandHomRestrictionIso_hom_hom_comp φ x y f g gf h) (op (Over.mk (𝟙 W))))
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
    (b.changeBandHomRestrictionIso_hom_hom_id φ x.obj y.obj) (op (Over.mk (𝟙 U))))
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
    have hs : ((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj.map
        (Over.mkIdTerminal.from (Over.mk (𝟙 U))).op (homEquiv b φ x y s) = homEquiv b φ x y s := by
      have hterm : Over.mkIdTerminal.from (Over.mk (𝟙 U)) = 𝟙 _ := Over.mkIdTerminal.hom_ext _ _
      rw [hterm]
      exact Functor.map_id_apply ((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj _ _
    have h := (pullbackHom_eq_sectionEquiv b φ (𝟙 U) s).trans
      ((congrArg _ hs).trans (sectionEquiv_id b φ s))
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
    have ht : E.map (Over.homMk g h : Over.mk gf ⟶ Over.mk f).op
          (E.map (Over.mkIdTerminal.from (Over.mk f)).op (homEquiv b φ x y s)) =
        E.map (Over.mkIdTerminal.from (Over.mk gf)).op (homEquiv b φ x y s) :=
      (Functor.map_comp_apply E _ _ _).symm.trans
        (congrArg (fun k ↦ E.map k (homEquiv b φ x y s))
          (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _)))
    have hK := toChangeBandFiber_map_comp_pullbackHom_sectionEquiv_comp b φ x.obj y.obj f g gf h
      (E.map (Over.mkIdTerminal.from (Over.mk f)).op (homEquiv b φ x y s))
    rw [ht, ← pullbackHom_eq_sectionEquiv, ← pullbackHom_eq_sectionEquiv] at hK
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

end ChangeBandFiber

end sections

section pseudofunctor

open ChangeBandFiber

variable [∀ U : C, HasWeakSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]

/-- The change of band, before stackification, of an `A`-banded gerbe `F` along `φ : A ⟶ B`. Its
objects and its pullbacks of objects are those of `F`. Its arrows over `U` are the sections over
`U` of the Isom torsors of `F` extended along `φ` (`ChangeBandFiber`), pulled back by
`ChangeBandFiber.pullbackHom`, and its unit and composition isomorphisms are the images of those of
`F`. It is a prestack in groupoids (`isPrestack_changeBandPrestack`) with a `B`-banding
(`changeBandPrestackBanding`); in general it is not a stack. -/
-- The body is exposed so that the fibres and pullback functors are definitionally
-- `ChangeBandFiber` and `ChangeBandFiber.pullback`, as needed to state the component formulas.
@[expose] def changeBandPrestack : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun U ↦ Cat.of (b.ChangeBandFiber φ U.unop))
    (fun f ↦ pullback b φ f.unop) (fun U ↦ pullbackId b φ U.unop)
    (fun f g fg h ↦ pullbackComp b φ f.unop g.unop fg.unop (by rw [← h]; rfl))
    -- The coherence conditions are the images under `toChangeBandFiber` of those of `F`, through
    -- `pullbackHom_toChangeBandFiber_map`.
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' x ↦ by
      rw [pullbackComp_hom_app, pullbackComp_hom_app, pullbackComp_hom_app, pullbackComp_hom_app]
      exact ((congrArg (_ ≫ ·) (pullbackHom_toChangeBandFiber_map h.unop _)).trans
        ((b.toChangeBandFiber φ).map_comp _ _).symm).trans
          ((congrArg (b.toChangeBandFiber φ).map (mapComp'_hom_app_comp_map_mapComp'_hom_app F
            f.unop.op.toLoc g.unop.op.toLoc h.unop.op.toLoc fg.unop.op.toLoc gh.unop.op.toLoc
              fgh.unop.op.toLoc (by rw [← hfg]; rfl) (by rw [← hgh]; rfl) (by rw [← hfgh]; rfl)
                (by rw [← hfgh']; rfl) x.obj)).trans ((b.toChangeBandFiber φ).map_comp _ _)))
    (fun f hf x ↦ by
      rw [pullbackComp_hom_app, pullbackId_hom_app]
      exact ((congrArg (_ ≫ ·) (pullbackHom_toChangeBandFiber_map f.unop _)).trans
        ((b.toChangeBandFiber φ).map_comp _ _).symm).trans
          ((congrArg (b.toChangeBandFiber φ).map (mapComp'_hom_app_comp_map_mapId'_hom_app F
            (𝟙 _) rfl f.unop.op.toLoc (by simp) x.obj)).trans
              ((b.toChangeBandFiber φ).map_id _)))
    (fun f hf x ↦ by
      rw [pullbackComp_hom_app, pullbackId_hom_app]
      exact ((b.toChangeBandFiber φ).map_comp _ _).symm.trans
          ((congrArg (b.toChangeBandFiber φ).map (mapComp'_hom_app_comp_mapId'_hom_app F
            (𝟙 _) rfl f.unop.op.toLoc (by simp) x.obj)).trans
              ((b.toChangeBandFiber φ).map_id _)))

/-- The fibre of the change-of-band prestack over `U` is the changed-band groupoid. -/
@[simp]
lemma changeBandPrestack_obj (U : LocallyDiscrete Cᵒᵖ) :
    (b.changeBandPrestack φ).obj U = Cat.of (b.ChangeBandFiber φ U.as.unop) := (rfl)

/-- The pullback functors of the change-of-band prestack are `ChangeBandFiber.pullback`. -/
@[simp]
lemma changeBandPrestack_map_toFunctor {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) :
    ((b.changeBandPrestack φ).map f).toFunctor = pullback b φ f.as.unop := (rfl)

/-- The unit isomorphisms of the change-of-band prestack are the images of those of `F`. -/
@[simp]
lemma changeBandPrestack_mapId_hom_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (x : b.ChangeBandFiber φ U.as.unop) :
    ((b.changeBandPrestack φ).mapId U).hom.toNatTrans.app x = (b.toChangeBandFiber φ).map
      ((F.mapId' (𝟙 U.as.unop).op.toLoc (by simp)).hom.toNatTrans.app x.obj) := (rfl)

/-- The inverse unit isomorphisms of the change-of-band prestack are the images of those of
`F`. -/
@[simp]
lemma changeBandPrestack_mapId_inv_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (x : b.ChangeBandFiber φ U.as.unop) :
    ((b.changeBandPrestack φ).mapId U).inv.toNatTrans.app x = (b.toChangeBandFiber φ).map
      ((F.mapId' (𝟙 U.as.unop).op.toLoc (by simp)).inv.toNatTrans.app x.obj) := (rfl)

/-- The comparison isomorphisms `mapComp'` of the change-of-band prestack are the images of those
of `F`. -/
@[simp]
lemma changeBandPrestack_mapComp'_hom_toNatTrans_app {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (x : b.ChangeBandFiber φ U.as.unop) :
    ((b.changeBandPrestack φ).mapComp' f g fg h).hom.toNatTrans.app x =
      (b.toChangeBandFiber φ).map ((F.mapComp' f g fg h).hom.toNatTrans.app x.obj) := by
  subst h
  rw [mapComp'_eq_mapComp]
  -- The morphisms `f.as.unop.op.toLoc` and `f` agree by definition.
  exact pullbackComp_hom_app b φ _ _ _ rfl x

/-- The inverse comparison isomorphisms `mapComp'` of the change-of-band prestack are the images of
those of `F`. -/
@[simp]
lemma changeBandPrestack_mapComp'_inv_toNatTrans_app {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (x : b.ChangeBandFiber φ U.as.unop) :
    ((b.changeBandPrestack φ).mapComp' f g fg h).inv.toNatTrans.app x =
      (b.toChangeBandFiber φ).map ((F.mapComp' f g fg h).inv.toNatTrans.app x.obj) := by
  subst h
  rw [mapComp'_eq_mapComp]
  -- The morphisms `f.as.unop.op.toLoc` and `f` agree by definition.
  exact pullbackComp_inv_app b φ _ _ _ rfl x

/-- The fibres of the change-of-band prestack are groupoids. -/
instance isGroupoid_changeBandPrestack_obj (U : LocallyDiscrete Cᵒᵖ) :
    IsGroupoid ((b.changeBandPrestack φ).obj U) :=
  inferInstanceAs (IsGroupoid (b.ChangeBandFiber φ U.as.unop))

/-- The pullback `pullHom` in the change-of-band prestack of an arrow `ψ : t^* x ⟶ s^* y` along `g`
is its pullback along `g`, composed with the images of the composition isomorphisms of `F`. -/
lemma changeBandPrestack_pullHom {U U' T V : C} {x : F.obj (.mk (op U))} {y : F.obj (.mk (op U'))}
    {t : T ⟶ U} {s : T ⟶ U'}
    (ψ : (⟨(F.map t.op.toLoc).toFunctor.obj x⟩ : b.ChangeBandFiber φ T) ⟶
      ⟨(F.map s.op.toLoc).toFunctor.obj y⟩)
    (g : V ⟶ T) (gt : V ⟶ U) (gs : V ⟶ U') (hgt : g ≫ t = gt) (hgs : g ≫ s = gs) :
    pullHom (F := b.changeBandPrestack φ) (M₁ := (⟨x⟩ : b.ChangeBandFiber φ U))
      (M₂ := (⟨y⟩ : b.ChangeBandFiber φ U')) (f₁ := t) (f₂ := s) ψ g gt gs hgt hgs =
      (b.toChangeBandFiber φ).map ((F.mapComp' t.op.toLoc g.op.toLoc gt.op.toLoc
          (by rw [← hgt]; rfl)).hom.toNatTrans.app x) ≫ pullbackHom g ψ ≫
        (b.toChangeBandFiber φ).map ((F.mapComp' s.op.toLoc g.op.toLoc gs.op.toLoc
          (by rw [← hgs]; rfl)).inv.toNatTrans.app y) := by
  simp only [pullHom]
  -- The objects of the fibres of the two pseudofunctors agree only up to unfolding the structure
  -- `ChangeBandFiber`.
  erw [changeBandPrestack_mapComp'_hom_toNatTrans_app,
    changeBandPrestack_mapComp'_inv_toNatTrans_app]
  rfl

/-- The presheaves of morphisms of the change-of-band prestack are the extended Hom sheaves
`changeBandHomFunctor`. -/
def changeBandPrestackPresheafHomIso {U : C} (x y : F.obj (.mk (op U))) :
    ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj ≅
      (b.changeBandPrestack φ).presheafHom (S := U) (⟨x⟩ : b.ChangeBandFiber φ U)
        (⟨y⟩ : b.ChangeBandFiber φ U) :=
  NatIso.ofComponents (fun T ↦ (sectionEquiv b φ x y T.unop.hom).toIso) fun {T T'} p ↦ by
    refine ConcreteCategory.hom_ext _ _ fun t ↦
      (toChangeBandFiber_map_comp_pullbackHom_sectionEquiv_comp b φ x y T.unop.hom p.unop.left
        T'.unop.hom (Over.w p.unop) t).symm.trans ?_
    exact (b.changeBandPrestack_pullHom φ _ _ _ _ (Over.w p.unop) (Over.w p.unop)).symm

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
instance isPrestack_changeBandPrestack : (b.changeBandPrestack φ).IsPrestack J where
  isSheaf {U} x y := (Presheaf.isSheaf_of_iso_iff
    (b.changeBandPrestackPresheafHomIso φ (ChangeBandFiber.obj (φ := φ) x)
      (ChangeBandFiber.obj (φ := φ) y))).1
      ((b.changeBandHomFunctor φ U).obj (_, _)).sheaf.property

/-- The strong transformation from `F` to its change-of-band prestack, with components the
comparison functors `toChangeBandFiber` and identity naturality isomorphisms. -/
-- The body is exposed so that the components are definitionally `toChangeBandFiber` and the
-- naturality isomorphisms `toChangeBandFiberNatIso`.
@[expose] def toChangeBandPrestack : StrongTrans F (b.changeBandPrestack φ) where
  app a := (b.toChangeBandFiber φ (U := a.as.unop)).toCatHom
  naturality f := Cat.Hom.isoMk (b.toChangeBandFiberNatIso φ f.as.unop)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete F (b.changeBandPrestack φ)
      (fun a ↦ (b.toChangeBandFiber φ (U := a.as.unop)).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (b.toChangeBandFiberNatIso φ f.as.unop)) η
  naturality_id a :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun x ↦ by
        -- The naturality isomorphism is the identity, and the unit isomorphism of the
        -- change-of-band prestack is the image of that of `F`.
        rw [← F.mapId'_eq_mapId a]
        exact Category.id_comp _
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun x ↦ by
      have h := b.changeBandPrestack_mapComp'_hom_toNatTrans_app φ f g (f ≫ g) rfl
        ((b.toChangeBandFiber φ).obj x)
      rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp] at h
      -- The naturality isomorphisms are identities, and the composition isomorphisms of the
      -- change-of-band prestack are the images of those of `F` (`h`); the identities are only
      -- definitionally the components of `Cat.Hom.isoMk`, so the steps are chained by `exact`.
      exact (Category.id_comp _).trans (h.trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) ((Category.id_comp _).trans
          (((b.changeBandPrestack φ).map g).toFunctor.map_id _)).symm)))

/-- The component of `toChangeBandPrestack` at `U` is the comparison functor
`toChangeBandFiber`. -/
@[simp]
lemma toChangeBandPrestack_app_toFunctor (a : LocallyDiscrete Cᵒᵖ) :
    ((b.toChangeBandPrestack φ).app a).toFunctor = b.toChangeBandFiber φ := (rfl)

/-- The naturality isomorphisms of `toChangeBandPrestack` are identities. -/
@[simp]
lemma toChangeBandPrestack_naturality_hom_toNatTrans_app {a c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ c)
    (x : F.obj a) : ((b.toChangeBandPrestack φ).naturality f).hom.toNatTrans.app x = 𝟙 _ := (rfl)

/-- The inverse naturality isomorphisms of `toChangeBandPrestack` are identities. -/
@[simp]
lemma toChangeBandPrestack_naturality_inv_toNatTrans_app {a c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ c)
    (x : F.obj a) : ((b.toChangeBandPrestack φ).naturality f).inv.toNatTrans.app x = 𝟙 _ := (rfl)

end pseudofunctor

section banding

open ChangeBandFiber

section fiber

variable {U : C} [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')]

/-- The automorphisms of an object of the changed-band fibre over `U` are the coefficients `B(U)`,
acting by translation of the identity. -/
def changeBandFiberAutEquiv (x : b.ChangeBandFiber φ U) :
    Multiplicative (B.obj.obj (op U)) ≃* Aut x :=
  MulEquiv.ofBijective
    ({ toFun := fun a ↦ .of
        { hom := a • 𝟙 x
          inv := a⁻¹ • 𝟙 x
          hom_inv_id := by simp
          inv_hom_id := by simp }
       map_one' := by
         ext
         simp
       map_mul' := fun a c ↦ by
         ext
         simp [mul_smul] } : Multiplicative (B.obj.obj (op U)) →* Aut x)
    ⟨fun _ _ h ↦ b.changeBandFiber_smul_left_injective φ (𝟙 x) congr($(h).asIso.hom), fun e ↦ by
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (Multiplicative (B.obj.obj (op U))) (𝟙 x)
        e.asIso.hom
      exact ⟨a, Aut.ext (Iso.ext ha)⟩⟩

/-- The automorphism of a coefficient is the translate of the identity. -/
@[simp]
lemma changeBandFiberAutEquiv_apply_asIso_hom (x : b.ChangeBandFiber φ U)
    (a : Multiplicative (B.obj.obj (op U))) :
    (b.changeBandFiberAutEquiv φ x a).asIso.hom = a • 𝟙 x := (rfl)

/-- Conjugation by an isomorphism preserves the automorphism of a coefficient. -/
lemma autMulEquivOfIso_changeBandFiberAutEquiv {x y : b.ChangeBandFiber φ U} (e : x ≅ y)
    (a : Multiplicative (B.obj.obj (op U))) :
    Aut.autMulEquivOfIso e (b.changeBandFiberAutEquiv φ x a) = b.changeBandFiberAutEquiv φ y a := by
  ext
  simp

end fiber

variable [∀ U : C, HasWeakSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]

/-- The induced `B`-banding of the change-of-band prestack: a coefficient in `B(U)` acts on an
object over `U` by translating its identity. -/
def changeBandPrestackBanding : (b.changeBandPrestack φ).AbelianBanding J B where
  mulEquiv U x := b.changeBandFiberAutEquiv φ x
  mapAut_mulEquiv {U V} f x a := Aut.ext <| Iso.ext <| by
    refine (pullbackHom_smul f a (𝟙 x)).trans ?_
    refine (congrArg _ (pullbackHom_id f x)).trans ?_
    exact (b.changeBandFiberAutEquiv_apply_asIso_hom φ _ _).symm
  autMulEquivOfIso_mulEquiv e a := b.autMulEquivOfIso_changeBandFiberAutEquiv φ e a

/-- The band automorphism of a coefficient is the translate of the identity. -/
@[simp]
lemma changeBandPrestackBanding_mulEquiv (U : C) (x : b.ChangeBandFiber φ U) :
    (b.changeBandPrestackBanding φ).mulEquiv U x = b.changeBandFiberAutEquiv φ x := (rfl)

/-- The strong transformation from `F` to its change-of-band prestack is compatible with the
homomorphism `φ` of bands. -/
instance bandCompatible_toChangeBandPrestack :
    BandCompatible φ b (b.changeBandPrestackBanding φ) (b.toChangeBandPrestack φ) :=
  (bandCompatible_iff_map_mulEquiv_hom _ φ _).2 fun U x a ↦ by
    have h := b.toChangeBandFiber_map_homAct φ (𝟙 x) a
    rw [homAct_def, Category.id_comp, Functor.map_id] at h
    -- The component of `toChangeBandPrestack` at `U` is `toChangeBandFiber` by definition.
    exact h

/-- Along the identity of the band, the transformation to the change-of-band prestack preserves the
bands. -/
instance bandPreserving_toChangeBandPrestack_id :
    BandPreserving b (b.changeBandPrestackBanding (𝟙 A)) (b.toChangeBandPrestack (𝟙 A)) :=
  (bandCompatible_id_iff _).1 (b.bandCompatible_toChangeBandPrestack (𝟙 A))

end banding

section isIso

open ChangeBandFiber

variable [IsIso φ]

/-- Change of band along an isomorphism of coefficient sheaves does not change the Hom sheaves. -/
instance isIso_toChangeBandHom {U : C} [HasWeakSheafify (J.over U) (Type v')]
    [(J.over U).WEqualsLocallyBijective (Type v')] (x y : F.obj (.mk (op U))) :
    IsIso (b.toChangeBandHom φ x y) := by
  let ψ := (abelianSheafToGrpSheaf (J.over U)).map ((J.overPullback AddCommGrpCat U).map φ)
  let P := b.sheafHomTorsor x y (IsGerbe.exists_covering_iso x y)
  have hψ (T : (Over U)ᵒᵖ) : Function.Bijective (ψ.hom.app T) :=
    ConcreteCategory.bijective_of_isIso (ψ.hom.app T)
  rw [toChangeBandHom_def]
  refine (Sheaf.isLocallyBijective_iff_isIso (A := Type v') (P.toMap ψ)).1
    ⟨Presheaf.isLocallyInjective_of_injective _ _ fun T p q h ↦ ?_,
      Sheaf.Torsor.isLocallySurjective_of_exists_eq_smul (P.toMap ψ) fun T p g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj A)).obj.obj T) p q
    rw [P.toMap_smul] at h
    have hg : ψ.hom.app T g = 1 :=
      (P.map ψ).smul_left_injective _ (h.symm.trans (one_smul _ _).symm)
    obtain rfl : g = 1 := (hψ T).1 (hg.trans (map_one _).symm)
    exact (one_smul _ _).symm
  · obtain ⟨g, rfl⟩ := (hψ T).2 g
    exact ⟨g • p, P.toMap_smul ψ g p⟩

/-- Along an isomorphism of coefficient sheaves the comparison with the changed-band fibre is
fully faithful. -/
def fullyFaithfulToChangeBandFiber {U : C} [HasWeakSheafify (J.over U) (Type v')]
    [(J.over U).WEqualsLocallyBijective (Type v')] :
    (b.toChangeBandFiber φ (U := U)).FullyFaithful :=
  let e (x y : F.obj (.mk (op U))) :
      (x ⟶ y) ≃ ((b.toChangeBandFiber φ).obj x ⟶ (b.toChangeBandFiber φ).obj y) :=
    F.presheafHomObjHomEquiv.trans ((((sheafToPresheaf (J.over U) (Type v')).mapIso
      (asIso (b.toChangeBandHom φ x y))).app (op (Over.mk (𝟙 U)))).toEquiv.trans
        (homEquiv b φ _ _).symm)
  -- `e x y` is the action of the functor on arrows, by `homEquiv_toChangeBandFiber_map`.
  have he {x y : F.obj (.mk (op U))} (p : x ⟶ y) : e x y p = (b.toChangeBandFiber φ).map p :=
    (Equiv.symm_apply_eq _).2 (homEquiv_toChangeBandFiber_map b φ p).symm
  { preimage := fun {x y} ↦ (e x y).symm
    map_preimage := fun {x y} s ↦ (he _).symm.trans ((e x y).apply_symm_apply s)
    preimage_map := fun {x y} p ↦ (congrArg (e x y).symm (he p).symm).trans
      ((e x y).symm_apply_apply p) }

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
        ((b.changeBandPrestack φ).map f.op.toLoc).toFunctor.obj y) := by
  obtain ⟨R, hR, h⟩ := IsGerbe.exists_covering_iso (J := J) (ChangeBandFiber.obj (φ := φ) x)
    (ChangeBandFiber.obj (φ := φ) y)
  exact ⟨R, hR, fun V f hf ↦ (h f hf).map (b.toChangeBandFiber φ).mapIso⟩

end locality

end CategoryTheory.Pseudofunctor.AbelianBanding
