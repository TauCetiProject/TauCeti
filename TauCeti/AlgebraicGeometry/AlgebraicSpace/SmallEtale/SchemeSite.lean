/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.Basic
import Mathlib.CategoryTheory.Sites.Equivalence
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Schemes étale over an algebraic space

For an algebraic space `F`, the schemes étale over `F` form a full subcategory
`Spaces.AlgSpace.SmallEtaleScheme F` of the small étale site of `F`, with the topology
`Spaces.AlgSpace.smallEtaleSchemeTopology F` in which the coverings are the jointly surjective
families (Stacks, Definition 66.18.1 (03ED)). Every algebraic space étale over `F` has an étale
atlas, so restriction to this subcategory is an equivalence of categories of sheaves
(`Spaces.AlgSpace.smallEtaleSchemeSheafEquiv`; Stacks, Lemma 66.18.3 (03G1)). The construction of
the site and of this equivalence follows Mathlib's small affine étale site,
`AlgebraicGeometry.Scheme.AffineEtale` and `AlgebraicGeometry.Scheme.AffineEtale.sheafEquiv`.

For the algebraic space `h_X` of a scheme `X`, the schemes étale over `h_X` are the schemes étale
over `X`, with the same coverings, so that sheaves on the small étale site of `h_X` are sheaves on
the small étale site of `X` (`Spaces.AlgSpace.etaleSheafEquiv`).

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtaleScheme`: the category of schemes étale over
  `F`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtaleScheme.toSmallEtale`: its inclusion into the
  small étale site, a fully faithful functor whose image consists of the representable objects.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.smallEtaleSchemeTopology`: the étale topology on
  schemes étale over `F`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.smallEtaleSchemeSheafEquiv`: the equivalence of
  categories of sheaves.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.etaleEquivalence` and
  `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.etaleSheafEquiv`: the comparison with the small étale
  site of a scheme.

## References

* [Stacks Project, Definition 66.18.1](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Lemma 66.18.3](https://stacks.math.columbia.edu/tag/03G1)
* `Mathlib/AlgebraicGeometry/Sites/AffineEtale.lean`, by Christian Merten and Joël Riou
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces.AlgSpace

open _root_.AlgebraicGeometry

universe v w u

variable (F : AlgSpace.{u})

/-- The category of schemes étale over the algebraic space `F`, with morphisms over `F`
(Stacks, Definition 66.18.1 (03ED)). -/
@[stacks 03ED]
abbrev SmallEtaleScheme : Type (u + 1) :=
  (IsEtaleSpace.inverseImage toPresheaf.{u}).CostructuredArrow ⊤ ofScheme.{u} F

variable {F}

namespace SmallEtaleScheme

/-- The object of `SmallEtaleScheme F` given by an étale morphism `f : h_U ⟶ F` from a scheme. -/
abbrev mk {U : Scheme.{u}} (f : ofScheme.obj U ⟶ F) (hf : IsEtaleSpace f.hom) :
    SmallEtaleScheme F :=
  MorphismProperty.CostructuredArrow.mk ⊤ f hf

/-- Every morphism of schemes étale over `F` is étale. -/
theorem etale_left {U V : SmallEtaleScheme F} (f : U ⟶ V) : Etale f.left :=
  IsEtaleSpace.yoneda_map_iff.1 <| SmallEtale.isEtaleSpace_left
    ((MorphismProperty.CostructuredArrow.toOver _ _ F).map f)

variable (F)

/-- The inclusion of the schemes étale over `F` into the algebraic spaces étale over `F`. -/
@[expose, simps! obj_left obj_hom map_left]
def toSmallEtale : SmallEtaleScheme F ⥤ SmallEtale F :=
  MorphismProperty.CostructuredArrow.toOver _ _ F

instance full_toSmallEtale : (toSmallEtale F).Full :=
  inferInstanceAs (MorphismProperty.CostructuredArrow.toOver _ _ F).Full

instance faithful_toSmallEtale : (toSmallEtale F).Faithful :=
  inferInstanceAs (MorphismProperty.CostructuredArrow.toOver _ _ F).Faithful

/-- The inclusion of schemes into the small étale site preserves fibre products. -/
instance preservesPullbacks_toSmallEtale :
    PreservesLimitsOfShape WalkingCospan (toSmallEtale F) :=
  inferInstanceAs
    (PreservesLimitsOfShape WalkingCospan (MorphismProperty.CostructuredArrow.toOver _ _ F))

/-- The underlying scheme of a scheme étale over `F`. -/
abbrev forget : SmallEtaleScheme F ⥤ Scheme.{u} :=
  MorphismProperty.CostructuredArrow.forget _ ⊤ ofScheme F ⋙ CostructuredArrow.proj ofScheme F

variable {F}

/-- An algebraic space étale over `F` comes from a scheme étale over `F` if and only if it is
representable. -/
theorem essImage_toSmallEtale_iff {V : SmallEtale F} :
    (toSmallEtale F).essImage V ↔ V.left.obj.IsRepresentable := by
  refine ⟨fun ⟨U, ⟨e⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact .mk' ((MorphismProperty.Over.forget _ ⊤ F ⋙ Over.forget F ⋙ toPresheaf).mapIso e)
  · let e : ofScheme.obj V.left.obj.reprX ≅ V.left :=
      ObjectProperty.isoMk _ V.left.obj.reprW
    refine ⟨mk (e.hom ≫ V.hom) ?_, ⟨MorphismProperty.Over.isoMk e⟩⟩
    exact (MorphismProperty.cancel_left_of_respectsIso
      (IsEtaleSpace.inverseImage toPresheaf) e.hom V.hom).2 V.prop

/-- An étale morphism `a : h_U ⟶ V` from a scheme to an algebraic space `V` étale over `F` makes
`U` a scheme étale over `F`. -/
abbrev chart {V : SmallEtale F} {U : Scheme.{u}} (a : yoneda.obj U ⟶ V.left.obj)
    (ha : IsEtaleSpace a) : SmallEtaleScheme F :=
  mk (ObjectProperty.homMk a ≫ V.hom) (ha.comp V.prop)

/-- An étale morphism `a : h_U ⟶ V` from a scheme to an algebraic space `V` étale over `F`, as a
morphism of the small étale site. -/
def chartHom {V : SmallEtale F} {U : Scheme.{u}} (a : yoneda.obj U ⟶ V.left.obj)
    (ha : IsEtaleSpace a) : (toSmallEtale F).obj (chart a ha) ⟶ V :=
  MorphismProperty.Over.homMk (ObjectProperty.homMk a)

@[simp]
theorem chartHom_left_hom {V : SmallEtale F} {U : Scheme.{u}} (a : yoneda.obj U ⟶ V.left.obj)
    (ha : IsEtaleSpace a) : (chartHom a ha).left.hom = a :=
  (rfl)

/-- Every algebraic space étale over `F` is covered by a scheme étale over `F`. -/
theorem exists_surjectiveOnPoints (V : SmallEtale F) :
    ∃ (U : SmallEtaleScheme F) (a : (toSmallEtale F).obj U ⟶ V),
      SurjectiveOnPoints a.left.hom :=
  have ⟨_, a, ha⟩ := V.left.property.exists_etaleAtlas
  ⟨chart a (.of_etale ha.etale), chartHom a _, ha.surjectiveOnPoints⟩

instance isCoverDense_toSmallEtale : (toSmallEtale F).IsCoverDense (smallEtaleTopology F) :=
  Functor.isCoverDense_of_generate_singleton_functor_π_mem _ _ fun V ↦
    have ⟨U, a, ha⟩ := exists_surjectiveOnPoints V
    ⟨U, a, (generate_singleton_mem_smallEtaleTopology_iff a).2 ha⟩

end SmallEtaleScheme

open SmallEtaleScheme

variable (F)

/-- The étale topology on the schemes étale over `F`, induced from the small étale site of `F`.
The covering families are the jointly surjective ones, `mem_smallEtaleSchemeTopology_iff`. -/
noncomputable def smallEtaleSchemeTopology : GrothendieckTopology (SmallEtaleScheme F) :=
  (toSmallEtale F).inducedTopology (smallEtaleTopology F)

instance isDenseSubsite_toSmallEtale :
    (toSmallEtale F).IsDenseSubsite (smallEtaleSchemeTopology F) (smallEtaleTopology F) :=
  inferInstanceAs ((toSmallEtale F).IsDenseSubsite ((toSmallEtale F).inducedTopology _) _)

/-- Every algebraic space étale over `F` has a `1`-hypercover with two terms, both schemes étale
over `F`. -/
instance isOneHypercoverDense_toSmallEtale : (toSmallEtale F).IsOneHypercoverDense.{w}
    (smallEtaleSchemeTopology F) (smallEtaleTopology F) :=
  .of_hasPullbacks fun V ↦
    have ⟨U, a, ha⟩ := exists_surjectiveOnPoints V
    ⟨PUnit, fun _ ↦ U, fun _ ↦ a, by
      rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
      exact (generate_singleton_mem_smallEtaleTopology_iff a).2 ha⟩

variable {F}

/-- A sieve on a scheme `U` étale over `F` is a covering sieve if and only if every point of `U` is
the image of a point under a member of the sieve. -/
theorem mem_smallEtaleSchemeTopology_iff {U : SmallEtaleScheme F} (S : Sieve U) :
    S ∈ smallEtaleSchemeTopology F U ↔ ∀ x : U.left, ∃ (W : SmallEtaleScheme F) (f : W ⟶ U)
      (y : W.left), S f ∧ f.left y = x := by
  rw [smallEtaleSchemeTopology, Functor.mem_inducedTopology_iff_of_isCoverDense,
    mem_smallEtaleTopology_iff]
  refine ⟨fun h x ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨W, _, q, ⟨Z, g, k, hg, rfl⟩, hq⟩ := h (pointSet.homeomorphOfScheme U.left x)
    obtain ⟨z, hz⟩ := (pointSet.homeomorphOfScheme Z.left).surjective (pointSet.map k.left.hom q)
    refine ⟨Z, g, z, hg, (pointSet.homeomorphOfScheme U.left).injective ?_⟩
    rw [← hq, ← pointSet.map_yoneda_map_homeomorphOfScheme, hz]
    exact pointSet.map_map _ _ q
  · obtain ⟨x, rfl⟩ := (pointSet.homeomorphOfScheme U.left).surjective p
    obtain ⟨W, f, y, hf, rfl⟩ := h x
    exact ⟨_, (toSmallEtale F).map f, pointSet.homeomorphOfScheme W.left y,
      Sieve.image_mem_functorPushforward _ _ hf,
      pointSet.map_yoneda_map_homeomorphOfScheme f.left y⟩

/-- A family of morphisms of schemes étale over `F` generates a covering sieve if and only if it is
jointly surjective. -/
theorem ofArrows_mem_smallEtaleSchemeTopology_iff {ι : Type*} {U : SmallEtaleScheme F}
    {W : ι → SmallEtaleScheme F} (f : ∀ i, W i ⟶ U) :
    Sieve.ofArrows W f ∈ smallEtaleSchemeTopology F U ↔
      ⋃ i, Set.range (f i).left = .univ := by
  rw [mem_smallEtaleSchemeTopology_iff, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, Set.mem_range, Sieve.mem_ofArrows_iff]
  refine forall_congr' fun x ↦ ⟨?_, fun ⟨i, y, hy⟩ ↦ ⟨_, f i, y, ⟨i, 𝟙 _, by simp⟩, hy⟩⟩
  rintro ⟨W', _, y, ⟨i, a, rfl⟩, rfl⟩
  exact ⟨i, a.left y, (Scheme.Hom.comp_apply a.left (f i).left y).symm⟩

variable (F)

/-- The functor from schemes étale over `F` to schemes sends coverings to étale coverings. -/
theorem coverPreserving_smallEtaleScheme_forget :
    CoverPreserving (smallEtaleSchemeTopology F) Scheme.etaleTopology (forget F) where
  cover_preserve {U S} hS := by
    choose W f y hf hy using (mem_smallEtaleSchemeTopology_iff S).1 hS
    have h : Presieve.ofArrows (fun x ↦ (W x).left) (fun x ↦ (f x).left) ∈
        Scheme.etalePrecoverage U.left :=
      (Scheme.ofArrows_mem_precoverage_iff _).2
        ⟨fun x ↦ ⟨x, y x, hy x⟩, fun x ↦ etale_left (f x)⟩
    refine Scheme.etaleTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck h)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨x⟩
    exact Sieve.image_mem_functorPushforward (forget F) S (hf x)

/-- The functor from schemes étale over `F` to schemes is continuous for the étale topologies. -/
instance isContinuous_smallEtaleScheme_forget :
    (forget F).IsContinuous (smallEtaleSchemeTopology F) Scheme.etaleTopology :=
  have : Functor.PreservesOneHypercovers.{u + 1} (forget F) (smallEtaleSchemeTopology F)
      Scheme.etaleTopology :=
    Functor.PreservesOneHypercovers.of_coverPreserving
      (coverPreserving_smallEtaleScheme_forget F)
  inferInstance

section Sheaves

variable (A : Type v) [Category.{w} A] [HasLimitsOfSize.{0, 0} A]

instance isEquivalence_sheafPushforwardContinuous_toSmallEtale :
    ((toSmallEtale F).sheafPushforwardContinuous A (smallEtaleSchemeTopology F)
      (smallEtaleTopology F)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense.{0} _ _ _ A

/-- **Sheaves on the small étale site of `F` are sheaves on the schemes étale over `F`.** The
inverse functor restricts a sheaf to schemes (Stacks, Lemma 66.18.3 (03G1)). -/
@[expose, stacks 03G1]
noncomputable def smallEtaleSchemeSheafEquiv :
    Sheaf (smallEtaleSchemeTopology F) A ≌ Sheaf (smallEtaleTopology F) A :=
  Functor.IsDenseSubsite.sheafEquiv _ _ (toSmallEtale F) A

@[simp]
theorem smallEtaleSchemeSheafEquiv_inverse :
    (smallEtaleSchemeSheafEquiv F A).inverse = (toSmallEtale F).sheafPushforwardContinuous A
      (smallEtaleSchemeTopology F) (smallEtaleTopology F) :=
  (rfl)

variable {F A} in
/-- The extension of a sheaf `G` from the schemes étale over `F` to the small étale site of `F`
restricts to `G`. -/
noncomputable def smallEtaleSchemeSheafEquivFunctorIso
    (G : Sheaf (smallEtaleSchemeTopology F) A) :
    (toSmallEtale F).op ⋙ ((smallEtaleSchemeSheafEquiv F A).functor.obj G).obj ≅ G.obj :=
  Functor.IsDenseSubsite.sheafEquivFunctorIso (toSmallEtale F) G

variable {F A} in
/-- The morphism from the restriction of the extension of `G` to `G` is the inverse of the unit of
the equivalence `smallEtaleSchemeSheafEquiv`. -/
theorem smallEtaleSchemeSheafEquivFunctorIso_hom (G : Sheaf (smallEtaleSchemeTopology F) A) :
    (smallEtaleSchemeSheafEquivFunctorIso G).hom =
      ((smallEtaleSchemeSheafEquiv F A).unitIso.inv.app G).hom :=
  Functor.IsDenseSubsite.sheafEquivFunctorIso_hom (toSmallEtale F) G

variable {F A} in
/-- The morphism from `G` to the restriction of its extension is the unit of the equivalence
`smallEtaleSchemeSheafEquiv`. -/
theorem smallEtaleSchemeSheafEquivFunctorIso_inv (G : Sheaf (smallEtaleSchemeTopology F) A) :
    (smallEtaleSchemeSheafEquivFunctorIso G).inv =
      ((smallEtaleSchemeSheafEquiv F A).unitIso.hom.app G).hom :=
  Functor.IsDenseSubsite.sheafEquivFunctorIso_inv (toSmallEtale F) G

variable {F A} in
/-- The isomorphism `smallEtaleSchemeSheafEquivFunctorIso` is natural: the extension of a morphism
of sheaves `φ` to the small étale site of `F` restricts to `φ`. -/
@[reassoc]
theorem smallEtaleSchemeSheafEquivFunctorIso_hom_naturality
    {G G' : Sheaf (smallEtaleSchemeTopology F) A} (φ : G ⟶ G') :
    Functor.whiskerLeft (toSmallEtale F).op ((smallEtaleSchemeSheafEquiv F A).functor.map φ).hom ≫
        (smallEtaleSchemeSheafEquivFunctorIso G').hom =
      (smallEtaleSchemeSheafEquivFunctorIso G).hom ≫ φ.hom :=
  Functor.IsDenseSubsite.sheafEquivFunctorIso_hom_naturality (toSmallEtale F) φ

end Sheaves

/-! ### Comparison with the small étale site of a scheme -/

section Scheme

variable (X : Scheme.{u})

/-- The functor from schemes étale over `X` to schemes étale over the algebraic space `h_X`. -/
@[expose, simps! obj_left map_left]
def ofEtale : X.Etale ⥤ SmallEtaleScheme (ofScheme.obj X) where
  obj U := .mk (ofScheme.map U.hom) (IsEtaleSpace.yoneda_map_iff.2 U.prop)
  map f := MorphismProperty.CostructuredArrow.homMk f.left trivial
    ((ofScheme.map_comp _ _).symm.trans (congrArg ofScheme.map (MorphismProperty.Over.w f)))

@[simp]
theorem ofEtale_obj_hom (U : X.Etale) : ((ofEtale X).obj U).hom = ofScheme.map U.hom :=
  (rfl)

instance faithful_ofEtale : (ofEtale X).Faithful where
  map_injective h := MorphismProperty.Over.Hom.ext congr($(h).left)

instance full_ofEtale : (ofEtale X).Full where
  map_surjective f := ⟨MorphismProperty.Over.homMk f.left
    (ofScheme.map_injective ((ofScheme.map_comp _ _).trans (f.w.trans (Category.comp_id _)))),
    by ext; rfl⟩

instance essSurj_ofEtale : (ofEtale X).EssSurj where
  mem_essImage V := by
    have h : ofScheme.map (ofScheme.preimage V.hom) = V.hom := ofScheme.map_preimage _
    have : Etale (ofScheme.preimage V.hom) :=
      IsEtaleSpace.yoneda_map_iff.1 (by rw [← ofScheme_map_hom, h]; exact V.prop)
    exact ⟨Scheme.Etale.mk (ofScheme.preimage V.hom),
      ⟨MorphismProperty.CostructuredArrow.isoMk (Iso.refl _) trivial trivial
        (((congrArg (· ≫ V.hom) (ofScheme.map_id _)).trans (Category.id_comp _)).trans h.symm)⟩⟩

instance isEquivalence_ofEtale : (ofEtale X).IsEquivalence where

/-- **The schemes étale over the algebraic space `h_X` are the schemes étale over `X`.** -/
noncomputable def etaleEquivalence : X.Etale ≌ SmallEtaleScheme (ofScheme.obj X) :=
  (ofEtale X).asEquivalence

@[simp]
theorem etaleEquivalence_functor : (etaleEquivalence X).functor = ofEtale X :=
  (rfl)

/-- The equivalence of a scheme's small étale site with the schemes étale over its algebraic space
identifies the two étale topologies. -/
instance isDenseSubsite_ofEtale : (ofEtale X).IsDenseSubsite X.smallEtaleTopology
    (smallEtaleSchemeTopology (ofScheme.obj X)) where
  functorPushforward_mem_iff {U S} := by
    rw [mem_smallEtaleSchemeTopology_iff, Scheme.mem_smallEtaleTopology_iff]
    refine forall_congr' fun x ↦ ⟨?_, fun ⟨W, f, y, hf, hy⟩ ↦
      ⟨_, (ofEtale X).map f, y, Sieve.image_mem_functorPushforward _ _ hf, hy⟩⟩
    rintro ⟨W, _, y, ⟨Z, g, k, hg, rfl⟩, rfl⟩
    exact ⟨Z, g, k.left y, hg, (Scheme.Hom.comp_apply k.left g.left y).symm⟩

variable (A : Type v) [Category.{w} A] [HasLimitsOfSize.{0, 0} A]

/-- **Sheaves on the small étale site of the algebraic space `h_X` are sheaves on the small étale
site of the scheme `X`.** The inverse functor restricts a sheaf along
`ofEtale X ⋙ toSmallEtale (ofScheme.obj X)`, which regards a scheme étale over `X` as an algebraic
space étale over `h_X`. -/
noncomputable def etaleSheafEquiv :
    Sheaf X.smallEtaleTopology A ≌ Sheaf (smallEtaleTopology (ofScheme.obj X)) A :=
  -- `Equivalence.sheafCongr` looks for the instance `isDenseSubsite_ofEtale X` in this form.
  haveI : (etaleEquivalence X).symm.inverse.IsDenseSubsite X.smallEtaleTopology
      (smallEtaleSchemeTopology (ofScheme.obj X)) := by
    rw [Equivalence.symm_inverse, etaleEquivalence_functor]
    exact isDenseSubsite_ofEtale X
  ((etaleEquivalence X).symm.sheafCongr _ _ A).symm.trans
    (smallEtaleSchemeSheafEquiv (ofScheme.obj X) A)

/-- The inverse of `etaleSheafEquiv` restricts sheaves, and morphisms of sheaves, first to schemes
étale over `h_X` and then to schemes étale over `X`. -/
@[simp]
theorem etaleSheafEquiv_inverse :
    (etaleSheafEquiv X A).inverse =
      (toSmallEtale (ofScheme.obj X)).sheafPushforwardContinuous A
          (smallEtaleSchemeTopology (ofScheme.obj X)) (smallEtaleTopology (ofScheme.obj X)) ⋙
        (ofEtale X).sheafPushforwardContinuous A X.smallEtaleTopology
          (smallEtaleSchemeTopology (ofScheme.obj X)) :=
  (rfl)

theorem etaleSheafEquiv_inverse_obj_obj (G : Sheaf (smallEtaleTopology (ofScheme.obj X)) A) :
    ((etaleSheafEquiv X A).inverse.obj G).obj =
      (ofEtale X ⋙ toSmallEtale (ofScheme.obj X)).op ⋙ G.obj :=
  (rfl)

end Scheme

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
