/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Composition
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict

/-!
# Restriction of extended isomorphism torsors

Extension of an abelian band commutes with restriction to a smaller slice site.
The comparison takes a representative `[p, c]` to `[p|, c]`, where `p|` includes the
composition constraints of the original pseudofunctor. It is an isomorphism of sheaves
and preserves the coefficient action, composition and identity sections. These comparisons
allow the fixed-slice
changed-band groupoids to be related along arrows of the site. They are coherent: the comparison
for the identity, and that for a composite of two arrows of the site, are determined by the unit
and composition isomorphisms of the pseudofunctor at the two endpoints.

The construction combines `Sheaf.Torsor.mapRestrictIso`, the torsor extension/restriction
comparison, with Mathlib's `Pseudofunctor.overMapCompPresheafHomIso`. The latter identifies
the original restricted Hom sheaf with the Hom sheaf of the pulled-back objects; its
equivariance supplies the actual restricted torsor needed by the former.

## References

* Martin Olsson, *Stacks* (lecture notes), Theorem 31.7.
* J. Giraud, *Cohomologie non abélienne*, III, §1.3.
-/

public noncomputable section

universe v u v' u'

open CategoryTheory Opposite Bicategory MonoidalCategory

namespace CategoryTheory.Pseudofunctor.AbelianBanding

section restriction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {A B : Sheaf J AddCommGrpCat.{v'}}
  (b : F.AbelianBanding J A) [F.IsGerbe J]
  (φ : A ⟶ B) {U V : C} (f : V ⟶ U)
  (x y : F.obj (.mk (op U)))

variable [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')]
  [HasWeakSheafify (J.over V) (Type v')]
  [(J.over V).WEqualsLocallyBijective (Type v')]

private def restrictionComparison :=
  let e : (J.overMapPullback (Type v') f).obj (F.sheafHom J x y) ≅
      F.sheafHom J ((F.map f.op.toLoc).toFunctor.obj x)
        ((F.map f.op.toLoc).toFunctor.obj y) :=
    (fullyFaithfulSheafToPresheaf (J.over V) (Type v')).preimageIso
      (F.overMapCompPresheafHomIso x y f)
  let P' := b.sheafHomTorsor ((F.map f.op.toLoc).toFunctor.obj x)
    ((F.map f.op.toLoc).toFunctor.obj y) (IsGerbe.exists_covering_iso _ _)
  Sheaf.Torsor.mapRestrictIso (K := J.over V) (Over.map f)
    (b.sheafHomTorsor x y (IsGerbe.exists_covering_iso x y))
    ((abelianSheafToGrpSheaf (J.over U)).map
      ((J.overPullback AddCommGrpCat U).map φ))
    P'
    e.inv (b.overMapCompPresheafHomIso_inv_app_smul f
      (IsGerbe.exists_covering_iso x y) (IsGerbe.exists_covering_iso _ _))

/-- Restriction of an extended Hom torsor identifies equivariantly with the extended
Hom torsor of the pulled-back objects. -/
def changeBandHomRestrictionTorsorIso :
    ((b.changeBandHomFunctor φ U).obj (op x, y)).restrict (J.over V) (Over.map f) ≅
      (b.changeBandHomFunctor φ V).obj
        (op ((F.map f.op.toLoc).toFunctor.obj x),
          (F.map f.op.toLoc).toFunctor.obj y) :=
  (b.restrictionComparison φ f x y).symm

/-- Restricting an extended isomorphism sheaf to `Over V` is the extended isomorphism
sheaf of the pulled-back objects. -/
def changeBandHomRestrictionIso :
    (J.overMapPullback (Type v') f).obj
        ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf ≅
      ((b.changeBandHomFunctor φ V).obj
        (op ((F.map f.op.toLoc).toFunctor.obj x),
          (F.map f.op.toLoc).toFunctor.obj y)).sheaf :=
  { hom := (b.changeBandHomRestrictionTorsorIso φ f x y).hom.hom
    inv := (b.changeBandHomRestrictionTorsorIso φ f x y).inv.hom
    hom_inv_id := congrArg Sheaf.Torsor.Hom.hom
      (b.changeBandHomRestrictionTorsorIso φ f x y).hom_inv_id
    inv_hom_id := congrArg Sheaf.Torsor.Hom.hom
      (b.changeBandHomRestrictionTorsorIso φ f x y).inv_hom_id }

/-- The underlying sheaf morphism of the torsor comparison is the forward comparison
`changeBandHomRestrictionIso`, so the `changeBandHomRestrictionIso` lemmas apply to it. -/
@[simp]
lemma changeBandHomRestrictionTorsorIso_hom_hom :
    (b.changeBandHomRestrictionTorsorIso φ f x y).hom.hom =
      (b.changeBandHomRestrictionIso φ f x y).hom := by
  rfl

/-- The underlying sheaf morphism of the inverse torsor comparison is the inverse
comparison `changeBandHomRestrictionIso`. -/
@[simp]
lemma changeBandHomRestrictionTorsorIso_inv_hom :
    (b.changeBandHomRestrictionTorsorIso φ f x y).inv.hom =
      (b.changeBandHomRestrictionIso φ f x y).inv := by
  rfl

/-- The inverse comparison sends an original pulled-back arrow to the restriction of
its original representative before extension. -/
@[simp]
lemma changeBandHomRestrictionIso_inv_toMap (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom ((F.map f.op.toLoc).toFunctor.obj x)
      ((F.map f.op.toLoc).toFunctor.obj y)).obj T) :
    (b.changeBandHomRestrictionIso φ f x y).inv.hom.app T
        ((b.toChangeBandHom φ _ _).hom.app T p) =
      (b.toChangeBandHom φ x y).hom.app ((Over.map f).op.obj T)
        ((F.overMapCompPresheafHomIso x y f).inv.app T p) := by
  let e : (J.overMapPullback (Type v') f).obj (F.sheafHom J x y) ≅
      F.sheafHom J ((F.map f.op.toLoc).toFunctor.obj x)
        ((F.map f.op.toLoc).toFunctor.obj y) :=
    (fullyFaithfulSheafToPresheaf (J.over V) (Type v')).preimageIso
      (F.overMapCompPresheafHomIso x y f)
  let P := b.sheafHomTorsor x y (IsGerbe.exists_covering_iso x y)
  let P' := b.sheafHomTorsor ((F.map f.op.toLoc).toFunctor.obj x)
    ((F.map f.op.toLoc).toFunctor.obj y) (IsGerbe.exists_covering_iso _ _)
  let ψ := (abelianSheafToGrpSheaf (J.over U)).map
    ((J.overPullback AddCommGrpCat U).map φ)
  rw [toChangeBandHom_def, toChangeBandHom_def]
  -- The sheaf lift and the sectionwise compositions are hidden behind their API;
  -- state the composite of sheaf morphisms to apply the generator equation.
  change ((P'.toMap ((J.overMapPullback GrpCat f).map ψ)) ≫
      (b.restrictionComparison φ f x y).hom.hom).hom.app T p =
    (e.inv ≫
      (J.overMapPullback (Type v') f).map (P.toMap ψ)).hom.app T p
  exact congrArg (fun k ↦ k.hom.app T p)
    (P.toMap_mapRestrictIso_hom (K := J.over V) (Over.map f) ψ P'
      e.inv (b.overMapCompPresheafHomIso_inv_app_smul f
        (IsGerbe.exists_covering_iso x y) (IsGerbe.exists_covering_iso _ _)))

/-- The comparison commutes with the positive action of the new band. -/
lemma changeBandHomRestrictionIso_hom_smul (T : (Over V)ᵒᵖ)
    (a : Multiplicative (B.obj.obj (op T.unop.left)))
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj
      ((Over.map f).op.obj T)) :
    (b.changeBandHomRestrictionIso φ f x y).hom.hom.app T
        (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B)
          ((Over.map f).op.obj T) a • s) =
      abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat V).obj B) T a •
        (b.changeBandHomRestrictionIso φ f x y).hom.hom.app T s :=
  (b.changeBandHomRestrictionTorsorIso φ f x y).hom.map_smul T _ s

/-- The inverse comparison also commutes with the positive band action. -/
lemma changeBandHomRestrictionIso_inv_smul (T : (Over V)ᵒᵖ)
    (a : Multiplicative (B.obj.obj (op T.unop.left)))
    (s : ((b.changeBandHomFunctor φ V).obj
      (op ((F.map f.op.toLoc).toFunctor.obj x),
        (F.map f.op.toLoc).toFunctor.obj y)).sheaf.obj.obj T) :
    (b.changeBandHomRestrictionIso φ f x y).inv.hom.app T
        (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat V).obj B) T a • s) =
      (((b.changeBandHomFunctor φ U).obj (op x, y)).mulAction
        ((Over.map f).op.obj T)).smul
          (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B)
            ((Over.map f).op.obj T) a)
          ((b.changeBandHomRestrictionIso φ f x y).inv.hom.app T s) :=
  (b.changeBandHomRestrictionTorsorIso φ f x y).inv.map_smul T _ s

/-- The comparison intertwines the two canonical maps into extension of the band. -/
@[simp]
lemma changeBandHomRestrictionIso_hom_toMap (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom x y).obj (op ((Over.map f).obj T.unop))) :
    (b.changeBandHomRestrictionIso φ f x y).hom.hom.app T
        ((b.toChangeBandHom φ x y).hom.app (op ((Over.map f).obj T.unop)) p) =
      (b.toChangeBandHom φ _ _).hom.app T
        ((F.overMapCompPresheafHomIso x y f).hom.app T p) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((b.changeBandHomRestrictionIso φ f x y).inv.hom.app T)).1
  rw [changeBandHomRestrictionIso_inv_toMap]
  exact (Iso.hom_inv_id_app_apply
    ((sheafToPresheaf (J.over V) (Type v')).mapIso
      (b.changeBandHomRestrictionIso φ f x y)) T _).trans
        (congrArg ((b.toChangeBandHom φ x y).hom.app ((Over.map f).op.obj T))
          (Iso.hom_inv_id_app_apply (F.overMapCompPresheafHomIso x y f) T p)).symm

/-- Restriction of an extended representative includes the original pseudofunctor's
composition comparison and leaves the coefficient unchanged. -/
@[simp]
lemma changeBandHomRestrictionIso_hom_mk (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom x y).obj ((Over.map f).op.obj T))
    (c : B.obj.obj (op T.unop.left)) :
    (b.changeBandHomRestrictionIso φ f x y).hom.hom.app T
        (b.changeBandHomMk φ p c) =
      b.changeBandHomMk φ ((F.overMapCompPresheafHomIso x y f).hom.app T p) c := by
  rw [changeBandHomMk_def, changeBandHomMk_def]
  exact (b.changeBandHomRestrictionIso_hom_smul φ f x y T (.ofAdd c) _).trans
    (congrArg (abelianSheafToGrpSheafObjEquiv
      ((J.overPullback AddCommGrpCat V).obj B) T (.ofAdd c) • ·)
      (b.changeBandHomRestrictionIso_hom_toMap φ f x y T p))

/-- The inverse comparison has the corresponding formula on representatives. -/
@[simp]
lemma changeBandHomRestrictionIso_inv_mk (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom ((F.map f.op.toLoc).toFunctor.obj x)
      ((F.map f.op.toLoc).toFunctor.obj y)).obj T)
    (c : B.obj.obj (op T.unop.left)) :
    (b.changeBandHomRestrictionIso φ f x y).inv.hom.app T
        (b.changeBandHomMk φ p c) =
      b.changeBandHomMk φ ((F.overMapCompPresheafHomIso x y f).inv.app T p) c := by
  rw [changeBandHomMk_def, changeBandHomMk_def]
  exact (b.changeBandHomRestrictionIso_inv_smul φ f x y T (.ofAdd c) _).trans
    (congrArg ((((b.changeBandHomFunctor φ U).obj (op x, y)).mulAction
      ((Over.map f).op.obj T)).smul
        (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B)
          ((Over.map f).op.obj T) (.ofAdd c)))
      (b.changeBandHomRestrictionIso_inv_toMap φ f x y T p))

omit [HasWeakSheafify (J.over V) (Type v')]
  [(J.over V).WEqualsLocallyBijective (Type v')] in
/-- Maps out of the restricted extended Hom sheaf are determined on restricted representatives. -/
@[ext]
lemma changeBandHomRestriction_hom_ext {Q : Sheaf (J.over V) (Type v')}
    {g h : (J.overMapPullback (Type v') f).obj
      ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf ⟶ Q}
    (hgh : ∀ (T : (Over V)ᵒᵖ) (p : (F.presheafHom x y).obj ((Over.map f).op.obj T))
      (c : B.obj.obj (op T.unop.left)),
      g.hom.app T (b.changeBandHomMk φ p c) = h.hom.app T (b.changeBandHomMk φ p c)) :
    g = h := by
  let k := (J.overMapPullback (Type v') f).map (b.changeBandHomPairing φ x y)
  have : Sheaf.IsLocallySurjective k := by
    dsimp only [k, GrothendieckTopology.overMapPullback]
    infer_instance
  apply (cancel_epi k).1
  ext T ⟨p, c⟩
  -- The restricted cartesian tensor has pairs as its sections, evaluated along `Over.map f`.
  change g.hom.app T ((b.changeBandHomPairing φ x y).hom.app ((Over.map f).op.obj T)
      (p, c)) =
    h.hom.app T ((b.changeBandHomPairing φ x y).hom.app ((Over.map f).op.obj T) (p, c))
  erw [b.changeBandHomPairing_hom_app]
  exact hgh T p c

variable (z : F.obj (.mk (op U)))

private lemma restriction_inv_changeBandComp_mk (T : (Over V)ᵒᵖ)
    (p : (F.presheafHom ((F.map f.op.toLoc).toFunctor.obj x)
      ((F.map f.op.toLoc).toFunctor.obj y)).obj T)
    (q : (F.presheafHom ((F.map f.op.toLoc).toFunctor.obj y)
      ((F.map f.op.toLoc).toFunctor.obj z)).obj T)
    (c d : B.obj.obj (op T.unop.left)) :
    (b.changeBandHomRestrictionIso φ f x z).inv.hom.app T
        ((b.changeBandComp φ _ _ _).hom.app T
          (b.changeBandHomMk φ p c, b.changeBandHomMk φ q d)) =
      (b.changeBandComp φ x y z).hom.app ((Over.map f).op.obj T)
        ((b.changeBandHomRestrictionIso φ f x y).inv.hom.app T (b.changeBandHomMk φ p c),
          (b.changeBandHomRestrictionIso φ f y z).inv.hom.app T
            (b.changeBandHomMk φ q d)) := by
  simp only [b.changeBandComp_mk φ, b.changeBandHomRestrictionIso_inv_mk]
  congr 1
  -- The component API expresses the inverse comparison as conjugation.
  simp only [overMapCompPresheafHomIso_inv_app]
  let e := Cat.Hom.toNatIso (F.mapComp' f.op.toLoc T.unop.hom.op.toLoc
    ((Over.map f).obj T.unop).hom.op.toLoc)
  exact Iso.homCongr_comp (e.app x).symm (e.app y).symm (e.app z).symm p q

/-- The inverse comparison preserves composition of arbitrary sections of the
extended Hom sheaves. -/
lemma changeBandHomRestrictionIso_inv_changeBandComp (T : (Over V)ᵒᵖ)
    (s : ((b.changeBandHomFunctor φ V).obj
      (op ((F.map f.op.toLoc).toFunctor.obj x),
        (F.map f.op.toLoc).toFunctor.obj y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ V).obj
      (op ((F.map f.op.toLoc).toFunctor.obj y),
        (F.map f.op.toLoc).toFunctor.obj z)).sheaf.obj.obj T) :
    (b.changeBandHomRestrictionIso φ f x z).inv.hom.app T
        ((b.changeBandComp φ _ _ _).hom.app T (s, t)) =
      (b.changeBandComp φ x y z).hom.app ((Over.map f).op.obj T)
        ((b.changeBandHomRestrictionIso φ f x y).inv.hom.app T s,
          (b.changeBandHomRestrictionIso φ f y z).inv.hom.app T t) := by
  let x' := (F.map f.op.toLoc).toFunctor.obj x
  let y' := (F.map f.op.toLoc).toFunctor.obj y
  let z' := (F.map f.op.toLoc).toFunctor.obj z
  let L := b.changeBandComp φ x' y' z' ≫ (b.changeBandHomRestrictionIso φ f x z).inv
  let R := ((b.changeBandHomRestrictionIso φ f x y).inv ⊗ₘ
    (b.changeBandHomRestrictionIso φ f y z).inv) ≫
      (J.overMapPullback (Type v') f).map (b.changeBandComp φ x y z)
  have h : L = R := by
    let k := b.changeBandHomPairing φ x' y' ⊗ₘ b.changeBandHomPairing φ y' z'
    have : Sheaf.IsLocallySurjective k := by
      -- The cartesian tensor of sheaf maps has the pointwise product of their components.
      change Presheaf.IsLocallySurjective (J.over V)
        ((b.changeBandHomPairing φ x' y').hom ⊗ₘ
          (b.changeBandHomPairing φ y' z').hom)
      infer_instance
    apply (cancel_epi k).1
    ext W ⟨⟨p, c⟩, ⟨q, d⟩⟩
    -- Evaluate the tensor maps on pairs before applying the representative formula.
    change (b.changeBandHomRestrictionIso φ f x z).inv.hom.app W
        ((b.changeBandComp φ x' y' z').hom.app W
          ((b.changeBandHomPairing φ x' y').hom.app W (p, c),
            (b.changeBandHomPairing φ y' z').hom.app W (q, d))) =
      (b.changeBandComp φ x y z).hom.app ((Over.map f).op.obj W)
        ((b.changeBandHomRestrictionIso φ f x y).inv.hom.app W
          ((b.changeBandHomPairing φ x' y').hom.app W (p, c)),
          (b.changeBandHomRestrictionIso φ f y z).inv.hom.app W
            ((b.changeBandHomPairing φ y' z').hom.app W (q, d)))
    erw [b.changeBandHomPairing_hom_app, b.changeBandHomPairing_hom_app]
    exact b.restriction_inv_changeBandComp_mk φ f x y z W p q c d
  exact congrArg (fun k ↦ k.hom.app T (s, t)) h

omit y z in
/-- The inverse comparison preserves the identity section. -/
lemma changeBandHomRestrictionIso_inv_changeBandId (T : (Over V)ᵒᵖ) :
    (b.changeBandHomRestrictionIso φ f x x).inv.hom.app T
        ((b.changeBandId φ ((F.map f.op.toLoc).toFunctor.obj x)).hom.app T PUnit.unit) =
      (b.changeBandId φ x).hom.app ((Over.map f).op.obj T) PUnit.unit := by
  rw [b.changeBandId_app, b.changeBandHomRestrictionIso_inv_toMap, b.changeBandId_app]
  congr 1
  rw [overMapCompPresheafHomIso_inv_app]
  simp
  rfl

/-- The forward restriction comparison preserves composition. -/
lemma changeBandHomRestrictionIso_hom_changeBandComp (T : (Over V)ᵒᵖ)
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj
      ((Over.map f).op.obj T))
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj
      ((Over.map f).op.obj T)) :
    (b.changeBandHomRestrictionIso φ f x z).hom.hom.app T
        ((b.changeBandComp φ x y z).hom.app ((Over.map f).op.obj T) (s, t)) =
      (b.changeBandComp φ _ _ _).hom.app T
        ((b.changeBandHomRestrictionIso φ f x y).hom.hom.app T s,
          (b.changeBandHomRestrictionIso φ f y z).hom.hom.app T t) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((b.changeBandHomRestrictionIso φ f x z).inv.hom.app T)).1
  rw [b.changeBandHomRestrictionIso_inv_changeBandComp φ f x y z]
  have h₁ := Iso.hom_inv_id_app_apply
    ((sheafToPresheaf (J.over V) (Type v')).mapIso
      (b.changeBandHomRestrictionIso φ f x z)) T
        ((b.changeBandComp φ x y z).hom.app ((Over.map f).op.obj T) (s, t))
  have h₂ := Iso.hom_inv_id_app_apply
    ((sheafToPresheaf (J.over V) (Type v')).mapIso
      (b.changeBandHomRestrictionIso φ f x y)) T s
  have h₃ := Iso.hom_inv_id_app_apply
    ((sheafToPresheaf (J.over V) (Type v')).mapIso
      (b.changeBandHomRestrictionIso φ f y z)) T t
  exact h₁.trans (congrArg ((b.changeBandComp φ x y z).hom.app
    ((Over.map f).op.obj T)) (Prod.ext h₂ h₃)).symm

omit y z in
/-- The forward comparison preserves the identity section. -/
lemma changeBandHomRestrictionIso_hom_changeBandId (T : (Over V)ᵒᵖ) :
    (b.changeBandHomRestrictionIso φ f x x).hom.hom.app T
        ((b.changeBandId φ x).hom.app ((Over.map f).op.obj T) PUnit.unit) =
      (b.changeBandId φ ((F.map f.op.toLoc).toFunctor.obj x)).hom.app T PUnit.unit := by
  apply (ConcreteCategory.bijective_of_isIso
    ((b.changeBandHomRestrictionIso φ f x x).inv.hom.app T)).1
  rw [b.changeBandHomRestrictionIso_inv_changeBandId]
  exact Iso.hom_inv_id_app_apply ((sheafToPresheaf (J.over V) (Type v')).mapIso
    (b.changeBandHomRestrictionIso φ f x x)) T _

/-- The inverse comparison commutes with the canonical maps into extension of the band. -/
@[reassoc (attr := simp)]
lemma toChangeBandHom_changeBandHomRestrictionIso_inv :
    b.toChangeBandHom φ ((F.map f.op.toLoc).toFunctor.obj x)
        ((F.map f.op.toLoc).toFunctor.obj y) ≫ (b.changeBandHomRestrictionIso φ f x y).inv =
      ((fullyFaithfulSheafToPresheaf (J.over V) (Type v')).preimageIso
        (X := (J.overMapPullback (Type v') f).obj (F.sheafHom J x y))
        (Y := F.sheafHom J ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj y)) (F.overMapCompPresheafHomIso x y f)).inv ≫
          (J.overMapPullback (Type v') f).map (b.toChangeBandHom φ x y) := by
  ext T p
  exact b.changeBandHomRestrictionIso_inv_toMap φ f x y T p

/-- The forward comparison commutes with the canonical maps into extension of the band. -/
@[reassoc (attr := simp)]
lemma toChangeBandHom_changeBandHomRestrictionIso_hom :
    (J.overMapPullback (Type v') f).map (b.toChangeBandHom φ x y) ≫
        (b.changeBandHomRestrictionIso φ f x y).hom =
      ((fullyFaithfulSheafToPresheaf (J.over V) (Type v')).preimageIso
        (X := (J.overMapPullback (Type v') f).obj (F.sheafHom J x y))
        (Y := F.sheafHom J ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj y)) (F.overMapCompPresheafHomIso x y f)).hom ≫
          b.toChangeBandHom φ ((F.map f.op.toLoc).toFunctor.obj x)
            ((F.map f.op.toLoc).toFunctor.obj y) := by
  ext T p
  exact b.changeBandHomRestrictionIso_hom_toMap φ f x y T p

/-- The inverse comparison intertwines the composition morphisms of extended Hom sheaves. -/
@[reassoc]
lemma changeBandComp_changeBandHomRestrictionIso_inv :
    b.changeBandComp φ ((F.map f.op.toLoc).toFunctor.obj x)
        ((F.map f.op.toLoc).toFunctor.obj y) ((F.map f.op.toLoc).toFunctor.obj z) ≫
        (b.changeBandHomRestrictionIso φ f x z).inv =
      ((b.changeBandHomRestrictionIso φ f x y).inv ⊗ₘ
        (b.changeBandHomRestrictionIso φ f y z).inv) ≫
          (J.overMapPullback (Type v') f).map (b.changeBandComp φ x y z) := by
  ext T ⟨s, t⟩
  exact b.changeBandHomRestrictionIso_inv_changeBandComp φ f x y z T s t

/-- The forward comparison intertwines the composition morphisms of extended Hom sheaves. -/
@[reassoc]
lemma changeBandComp_changeBandHomRestrictionIso_hom :
    (J.overMapPullback (Type v') f).map (b.changeBandComp φ x y z) ≫
        (b.changeBandHomRestrictionIso φ f x z).hom =
      ((b.changeBandHomRestrictionIso φ f x y).hom ⊗ₘ
        (b.changeBandHomRestrictionIso φ f y z).hom) ≫
          b.changeBandComp φ ((F.map f.op.toLoc).toFunctor.obj x)
            ((F.map f.op.toLoc).toFunctor.obj y) ((F.map f.op.toLoc).toFunctor.obj z) := by
  ext T ⟨s, t⟩
  exact b.changeBandHomRestrictionIso_hom_changeBandComp φ f x y z T s t

omit y z in
/-- The inverse comparison intertwines the identity morphisms of extended Hom sheaves. -/
@[reassoc]
lemma changeBandId_changeBandHomRestrictionIso_inv :
    b.changeBandId φ ((F.map f.op.toLoc).toFunctor.obj x) ≫
        (b.changeBandHomRestrictionIso φ f x x).inv =
      (J.overMapPullback (Type v') f).map (b.changeBandId φ x) := by
  ext T ⟨⟩
  exact b.changeBandHomRestrictionIso_inv_changeBandId φ f x T

omit y z in
/-- The forward comparison intertwines the identity morphisms of extended Hom sheaves. -/
@[reassoc]
lemma changeBandId_changeBandHomRestrictionIso_hom :
    (J.overMapPullback (Type v') f).map (b.changeBandId φ x) ≫
        (b.changeBandHomRestrictionIso φ f x x).hom =
      b.changeBandId φ ((F.map f.op.toLoc).toFunctor.obj x) := by
  ext T ⟨⟩
  exact b.changeBandHomRestrictionIso_hom_changeBandId φ f x T

end restriction

section coherence

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {A B : Sheaf J AddCommGrpCat.{v'}}
  (b : F.AbelianBanding J A) [F.IsGerbe J] (φ : A ⟶ B) {U : C}
  [HasWeakSheafify (J.over U) (Type v')] [(J.over U).WEqualsLocallyBijective (Type v')]
  (x y : F.obj (.mk (op U)))

/-- The comparison of the restriction of an extended Hom sheaf along the identity with the
extended Hom sheaf of the pulled-back objects is transport along the unit isomorphism of `F` at
the endpoints. -/
lemma changeBandHomRestrictionIso_hom_hom_mapId' :
    (b.changeBandHomRestrictionIso φ (𝟙 U) x y).hom.hom =
      Functor.whiskerRight (NatTrans.op (Over.mapId U).inv)
          ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj ≫
        (b.changeBandHomMap φ ((F.mapId' (𝟙 U).op.toLoc (by simp)).hom.toNatTrans.app x)
          ((F.mapId' (𝟙 U).op.toLoc (by simp)).inv.toNatTrans.app y)).hom := by
  let R : (J.overMapPullback (Type v') (𝟙 U)).obj
        ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf ⟶
      ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf :=
    ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (Over.mapId U).inv)
      ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj)
  let t := b.changeBandHomMap φ ((F.mapId' (𝟙 U).op.toLoc (by simp)).hom.toNatTrans.app x)
    ((F.mapId' (𝟙 U).op.toLoc (by simp)).inv.toNatTrans.app y)
  suffices h : (b.changeBandHomRestrictionIso φ (𝟙 U) x y).hom = R ≫ t from
    congrArg (fun k ↦ k.hom) h
  apply b.changeBandHomRestriction_hom_ext φ (𝟙 U) x y
  intro T p c
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.overMapCompPresheafHomIso_hom_id x y) T) p
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    presheafHomPrecomp_app_apply] at h
  refine (b.changeBandHomRestrictionIso_hom_mk φ (𝟙 U) x y T p c).trans ?_
  refine (congrArg (b.changeBandHomMk φ · c) h).trans ?_
  refine Eq.trans ?_ (congrArg (t.hom.app T) (b.changeBandHom_map_mk φ
    ((Over.mapId U).inv.app T.unop).op p c)).symm
  refine Eq.trans ?_ (b.changeBandHomFunctor_map_mk φ (p := (op x, y))
    (q := (op ((F.map (𝟙 U).op.toLoc).toFunctor.obj x), (F.map (𝟙 U).op.toLoc).toFunctor.obj y))
    (((F.mapId' (𝟙 U).op.toLoc (by simp)).hom.toNatTrans.app x).op,
      (F.mapId' (𝟙 U).op.toLoc (by simp)).inv.toNatTrans.app y) T _ _).symm
  have hc : B.obj.map ((Over.mapId U).inv.app T.unop).left.op c = c := by
    simp
  rw [presheafHomPostcomp_app_apply]
  exact congrArg (b.changeBandHomMk φ _) hc.symm

/-- Maps out of an extended Hom sheaf restricted twice are determined on representatives. -/
private lemma changeBandHomRestriction_comp_hom_ext {V W : C} (f : V ⟶ U) (g : W ⟶ V)
    {Q : Sheaf (J.over W) (Type v')}
    {k l : (J.overMapPullback (Type v') g).obj ((J.overMapPullback (Type v') f).obj
      ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf) ⟶ Q}
    (h : ∀ (T : (Over W)ᵒᵖ)
      (p : (F.presheafHom x y).obj ((Over.map f).op.obj ((Over.map g).op.obj T)))
      (c : B.obj.obj (op T.unop.left)),
      k.hom.app T (b.changeBandHomMk φ p c) = l.hom.app T (b.changeBandHomMk φ p c)) :
    k = l := by
  let m := (J.overMapPullback (Type v') g).map
    ((J.overMapPullback (Type v') f).map (b.changeBandHomPairing φ x y))
  have : Sheaf.IsLocallySurjective m := by
    dsimp only [m, GrothendieckTopology.overMapPullback]
    infer_instance
  apply (cancel_epi m).1
  ext T ⟨p, c⟩
  -- The restricted cartesian tensor has pairs as its sections, evaluated along `Over.map`.
  change k.hom.app T ((b.changeBandHomPairing φ x y).hom.app
      ((Over.map f).op.obj ((Over.map g).op.obj T)) (p, c)) =
    l.hom.app T ((b.changeBandHomPairing φ x y).hom.app
      ((Over.map f).op.obj ((Over.map g).op.obj T)) (p, c))
  rw [b.changeBandHomPairing_hom_app φ x y ((Over.map f).op.obj ((Over.map g).op.obj T)) p c]
  exact h T p c

/-- Restricting an extended Hom sheaf along `f : V ⟶ U` and then along `g : W ⟶ V` is restricting it
along their composite `gf`, up to transport along the composition isomorphisms of `F` at the
endpoints. -/
lemma changeBandHomRestrictionIso_hom_hom_mapComp' {V W : C}
    [HasWeakSheafify (J.over V) (Type v')] [(J.over V).WEqualsLocallyBijective (Type v')]
    [HasWeakSheafify (J.over W) (Type v')] [(J.over W).WEqualsLocallyBijective (Type v')]
    (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U) (h : g ≫ f = gf) :
    Functor.whiskerLeft (Over.map g).op (b.changeBandHomRestrictionIso φ f x y).hom.hom ≫
      (b.changeBandHomRestrictionIso φ g ((F.map f.op.toLoc).toFunctor.obj x)
        ((F.map f.op.toLoc).toFunctor.obj y)).hom.hom ≫
      (b.changeBandHomMap φ
        ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x)
        ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
          (by rw [← h]; rfl)).inv.toNatTrans.app y)).hom =
      Functor.whiskerRight
          (NatTrans.op (Over.mapCompOfHom (Over.homMk g h : Over.mk gf ⟶ Over.mk f)).hom)
          ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj ≫
        (b.changeBandHomRestrictionIso φ gf x y).hom.hom := by
  let E := ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf
  let p : Over.mk gf ⟶ Over.mk f := Over.homMk g h
  let R : (J.overMapPullback (Type v') g).obj ((J.overMapPullback (Type v') f).obj E) ⟶
      (J.overMapPullback (Type v') gf).obj E :=
    ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (Over.mapCompOfHom p).hom) E.obj)
  let t := b.changeBandHomMap φ
    ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x)
    ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app y)
  suffices hs : (J.overMapPullback (Type v') g).map
      (b.changeBandHomRestrictionIso φ f x y).hom ≫
        (b.changeBandHomRestrictionIso φ g ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj y)).hom ≫ t =
      R ≫ (b.changeBandHomRestrictionIso φ gf x y).hom from congrArg (fun k ↦ k.hom) hs
  apply b.changeBandHomRestriction_comp_hom_ext φ x y f g
  intro Z q c
  -- The coherence of `F` at `q`, with `(Over.mk f).hom` and `p.left` written as `f` and `g`.
  have hq : (F.presheafHomPrecomp ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app x) _).app Z
      ((F.presheafHomPostcomp _ ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app y)).app Z
        ((F.overMapCompPresheafHomIso _ _ g).hom.app Z
          ((F.overMapCompPresheafHomIso x y f).hom.app ((Over.map g).op.obj Z) q))) =
      (F.overMapCompPresheafHomIso x y gf).hom.app Z
        ((F.presheafHom x y).map ((Over.mapCompOfHom p).hom.app Z.unop).op q) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.overMapCompPresheafHomIso_hom_comp x y p) Z) q
  rw [presheafHomPrecomp_app_apply, presheafHomPostcomp_app_apply] at hq
  have hc : B.obj.map ((Over.mapCompOfHom p).hom.app Z.unop).left.op c = c := by
    simp
  refine (congrArg (fun k ↦ t.hom.app Z ((b.changeBandHomRestrictionIso φ g _ _).hom.hom.app Z
    k)) (b.changeBandHomRestrictionIso_hom_mk φ f x y ((Over.map g).op.obj Z) q c)).trans ?_
  refine (congrArg (t.hom.app Z) (b.changeBandHomRestrictionIso_hom_mk φ g _ _ Z _ c)).trans ?_
  refine (b.changeBandHomFunctor_map_mk φ (q := (op ((F.map gf.op.toLoc).toFunctor.obj x),
    (F.map gf.op.toLoc).toFunctor.obj y)) (_, _) Z _ c).trans ?_
  refine Eq.trans ?_ (congrArg ((b.changeBandHomRestrictionIso φ gf x y).hom.hom.app Z)
    (b.changeBandHom_map_mk φ ((Over.mapCompOfHom p).hom.app Z.unop).op q c)).symm
  refine Eq.trans ?_ (b.changeBandHomRestrictionIso_hom_mk φ gf x y Z _ _).symm
  exact congrArg₂ (b.changeBandHomMk φ) hq hc.symm

end coherence

end CategoryTheory.Pseudofunctor.AbelianBanding
