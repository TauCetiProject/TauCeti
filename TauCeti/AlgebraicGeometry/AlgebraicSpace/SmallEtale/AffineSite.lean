/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.SchemeSite

import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import TauCeti.Algebra.Category.Ring.Small
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Compact
import TauCeti.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# The affine étale site of an algebraic space

For an algebraic space `F` over `Scheme.{u}`, the affine schemes étale over `F` form a full
subcategory `Spaces.AlgSpace.SmallEtaleAffine F` of the small étale site of `F`. Its objects are the
commutative rings `R` with an étale morphism `h_{Spec R} ⟶ F`. Every algebraic space étale over `F`
is covered by a `u`-small family of such objects, so restriction to this subcategory, with the
induced topology, is an equivalence of categories of sheaves with values in a category with
`u`-small limits (`Spaces.AlgSpace.smallEtaleAffineSheafEquiv`).

Unlike the small étale site itself, this category is essentially `u`-small
(`Spaces.AlgSpace.SmallEtaleAffine.essentiallySmall`). Indeed, let `h_U ⟶ F` be an étale atlas. If
`Spec R` is étale over `F`, then `U ×_F Spec R` is étale over `U` and covers `Spec R`, so there is
an affine scheme `Spec B` étale over `U` with a surjective étale morphism to `Spec R`. Then `R` is a
subring of `B`, and the rings `B` form an essentially small class because Mathlib's affine étale
site `AlgebraicGeometry.Scheme.AffineEtale U` is essentially small.

The construction follows that of Mathlib's affine étale site of a scheme.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtaleAffine`: the category of affine schemes étale
  over `F`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtaleAffine.toSmallEtale`: its inclusion into the
  small étale site.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtaleAffine.essentiallySmall`: it is essentially
  small.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.smallEtaleAffineTopology`: the étale topology on it.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.smallEtaleAffineSheafEquiv`: the equivalence of
  categories of sheaves, for coefficients with `u`-small limits, and
  `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.smallEtaleAffineSheafEquivFunctorIso`: the extension of
  a sheaf from affine schemes restricts to it.

## References

* `Mathlib/AlgebraicGeometry/Sites/AffineEtale.lean`, by Christian Merten and Joël Riou
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.Spaces.AlgSpace

open _root_.AlgebraicGeometry

universe v w u

variable (F : AlgSpace.{u})

/-- The category of affine schemes étale over the algebraic space `F`: its objects are the
commutative rings `R` with an étale morphism `h_{Spec R} ⟶ F`. -/
noncomputable abbrev SmallEtaleAffine : Type (u + 1) :=
  (IsEtaleSpace.inverseImage toPresheaf.{u}).CostructuredArrow ⊤ (Scheme.Spec.{u} ⋙ ofScheme.{u}) F

variable {F}

namespace SmallEtaleAffine

/-- The object of `SmallEtaleAffine F` given by an étale morphism `f : h_{Spec R} ⟶ F`. -/
noncomputable abbrev mk {R : CommRingCat.{u}} (f : ofScheme.obj (Spec R) ⟶ F)
    (hf : IsEtaleSpace f.hom) :
    SmallEtaleAffine F :=
  MorphismProperty.CostructuredArrow.mk ⊤ (A := op R) f hf

variable (F)

/-- The inclusion of the affine schemes étale over `F` into the algebraic spaces étale over `F`. -/
@[expose, simps! obj_left obj_hom map_left]
noncomputable def toSmallEtale : SmallEtaleAffine F ⥤ SmallEtale F :=
  MorphismProperty.CostructuredArrow.toOver _ _ F

instance full_toSmallEtale : (toSmallEtale F).Full :=
  inferInstanceAs (MorphismProperty.CostructuredArrow.toOver _ _ F).Full

instance faithful_toSmallEtale : (toSmallEtale F).Faithful :=
  inferInstanceAs (MorphismProperty.CostructuredArrow.toOver _ _ F).Faithful

variable {F}

/-- Every algebraic space étale over `F` has a covering by a small family of affine schemes étale
over `F`. -/
theorem exists_ofArrows_mem_smallEtaleTopology (V : SmallEtale F) :
    ∃ (ι : Type u) (U : ι → SmallEtaleAffine F) (f : ∀ i, (toSmallEtale F).obj (U i) ⟶ V),
      Sieve.ofArrows _ f ∈ smallEtaleTopology F V := by
  obtain ⟨U, a, ha⟩ := SmallEtaleScheme.exists_surjectiveOnPoints V
  let 𝒰 := U.left.affineOpenCover
  let j (i : 𝒰.I₀) : ofScheme.obj (Spec (𝒰.X i)) ⟶ ofScheme.obj U.left := ofScheme.map (𝒰.f i)
  have hj (i : 𝒰.I₀) : IsEtaleSpace (j i).hom := IsEtaleSpace.yoneda_map_iff.2 inferInstance
  refine ⟨𝒰.I₀, fun i ↦ mk (j i ≫ U.hom) ((hj i).comp U.prop),
    fun i ↦ MorphismProperty.Over.homMk (j i ≫ a.left) ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg (j i ≫ ·) (MorphismProperty.Over.w a))
  refine (ofArrows_mem_smallEtaleTopology_iff _).2 (Set.eq_univ_of_forall fun p ↦ ?_)
  obtain ⟨q, rfl⟩ := SurjectiveOnPoints.iff_surjective_map.1 ha p
  obtain ⟨x, rfl⟩ := (pointSet.homeomorphOfScheme U.left).surjective q
  obtain ⟨i, y, rfl⟩ := 𝒰.openCover.exists_eq x
  refine Set.mem_iUnion.2 ⟨i, pointSet.homeomorphOfScheme _ y, ?_⟩
  rw [← pointSet.map_yoneda_map_homeomorphOfScheme]
  exact (pointSet.map_map (j i).hom a.left.hom _).symm

instance isCoverDense_toSmallEtale : (toSmallEtale F).IsCoverDense (smallEtaleTopology F) :=
  Functor.isCoverDense_of_exists_ofArrows_mem _ _ exists_ofArrows_mem_smallEtaleTopology

/-- If `Spec R` is étale over `F` and `h_U ⟶ F` is an étale atlas, then `R` embeds into a ring `B`
with `Spec B` étale over `U`. -/
private theorem exists_affineEtale_injective {U : Scheme.{u}} {a : yoneda.obj U ⟶ F.obj}
    (ha : EtaleAtlas a) {R : CommRingCat.{u}} (f : yoneda.obj (Spec R) ⟶ F.obj)
    (hf : IsEtaleSpace f) :
    ∃ (B : U.AffineEtale) (φ : R ⟶ B.left.unop), Function.Injective φ := by
  have hr := ha.relativelyRepresentable
  -- The fibre product `U ×_F Spec R` is an étale cover of `Spec R`; refine it by an affine one.
  have hsnd : EtaleAtlas (yoneda.map (hr.snd f)) :=
    (etaleAtlas_yoneda_map_iff _).2 ⟨ha.etale_snd f, ha.surjective_snd f⟩
  have : CompactSpace (pointSet (yoneda.obj (Spec R))) :=
    (pointSet.homeomorphOfScheme (Spec R)).compactSpace
  obtain ⟨W, v, _, hW⟩ := hsnd.exists_isAffine
  rw [← Functor.map_comp, etaleAtlas_yoneda_map_iff] at hW
  obtain ⟨_, _⟩ := hW
  -- This affine cover is étale over `U`, because its composition with the atlas is étale.
  have hfst : Etale (v ≫ hr.fst' f) := by
    refine IsEtaleSpace.yoneda_map_iff.1 (.of_comp ⟨W, 𝟙 _, .of_isIso _⟩ ?_ (.of_etale ha.etale))
    rw [Functor.map_comp, Category.assoc, (hr.isPullback' f).w, ← Functor.map_comp_assoc]
    exact (IsEtaleSpace.yoneda_map_iff.2 inferInstance).comp hf
  let g : Spec Γ(W, ⊤) ⟶ Spec R := W.isoSpec.inv ≫ v ≫ hr.snd f
  refine ⟨Scheme.AffineEtale.mk (W.isoSpec.inv ≫ v ≫ hr.fst' f), Spec.preimage g, ?_⟩
  have hg : Flat g ∧ Surjective g := ⟨inferInstance, inferInstance⟩
  rw [← Spec.map_preimage g, flat_and_surjective_SpecMap_iff] at hg
  exact hg.injective

/-- **The category of affine schemes étale over an algebraic space is essentially small.** -/
instance essentiallySmall : EssentiallySmall.{u} (SmallEtaleAffine F) := by
  obtain ⟨U, a, ha⟩ := F.property.exists_etaleAtlas
  let G : SmallEtaleAffine F ⥤ CommRingCat.{u}ᵒᵖ :=
    MorphismProperty.CostructuredArrow.forget _ ⊤ _ F ⋙ CostructuredArrow.proj _ F
  let G' : U.AffineEtale ⥤ CommRingCat.{u}ᵒᵖ :=
    MorphismProperty.CostructuredArrow.forget _ ⊤ _ U ⋙ CostructuredArrow.proj _ U
  refine .of_functor G ?_ fun R ↦ ?_
  · rw [← ObjectProperty.essentiallySmall_unop_iff]
    refine CommRingCat.essentiallySmall_of_injective (Q := G'.essImage.unop) ?_
    rintro R ⟨V, ⟨e⟩⟩
    obtain ⟨B, φ, hφ⟩ := exists_affineEtale_injective ha V.hom.hom V.prop
    exact ⟨_, G'.obj_mem_essImage B, e.hom.unop ≫ φ,
      (hφ.comp (ConcreteCategory.bijective_of_isIso e.hom.unop).injective :)⟩
  · -- The étale morphisms `h_{Spec R} ⟶ F` form a small set, as they are elements of `F(Spec R)`.
    have : Small.{u} {f : ofScheme.obj (Spec R.unop) ⟶ F // IsEtaleSpace f.hom} :=
      small_of_injective ((homFromSchemeEquiv _ F).injective.comp Subtype.val_injective)
    refine ⟨.ofObj fun f : {f : ofScheme.obj (Spec R.unop) ⟶ F // IsEtaleSpace f.hom} ↦
      mk f.val f.property, inferInstance, fun V ⟨e⟩ ↦ ?_⟩
    let i : ofScheme.obj (Spec R.unop) ≅ ofScheme.obj (Spec V.left.unop) :=
      (Scheme.Spec ⋙ ofScheme).mapIso e.symm
    refine ⟨_, ⟨⟨i.hom ≫ V.hom, ?_⟩⟩,
      ⟨MorphismProperty.CostructuredArrow.isoMk e trivial trivial (i.inv_hom_id_assoc _)⟩⟩
    exact (MorphismProperty.cancel_left_of_respectsIso
      (IsEtaleSpace.inverseImage toPresheaf) i.hom V.hom).2 V.prop

end SmallEtaleAffine

open SmallEtaleAffine

variable (F)

/-- The étale topology on the affine schemes étale over `F`, induced from the small étale site of
`F`. The covering families are the jointly surjective ones,
`ofArrows_mem_smallEtaleAffineTopology_iff`. -/
noncomputable def smallEtaleAffineTopology : GrothendieckTopology (SmallEtaleAffine F) :=
  (toSmallEtale F).inducedTopology (smallEtaleTopology F)

instance isDenseSubsite_smallEtaleAffine_toSmallEtale :
    (toSmallEtale F).IsDenseSubsite (smallEtaleAffineTopology F) (smallEtaleTopology F) :=
  inferInstanceAs ((toSmallEtale F).IsDenseSubsite ((toSmallEtale F).inducedTopology _) _)

/-- Every algebraic space étale over `F` has a small `1`-hypercover by affine schemes étale over
`F`. -/
instance isOneHypercoverDense_smallEtaleAffine_toSmallEtale :
    (toSmallEtale F).IsOneHypercoverDense.{u} (smallEtaleAffineTopology F) (smallEtaleTopology F) :=
  .of_hasPullbacks exists_ofArrows_mem_smallEtaleTopology

variable {F}

/-- A sieve on an affine scheme étale over `F` is a covering sieve if and only if it generates a
covering sieve of the small étale site. -/
theorem mem_smallEtaleAffineTopology_iff {U : SmallEtaleAffine F} (S : Sieve U) :
    S ∈ smallEtaleAffineTopology F U ↔
      S.functorPushforward (toSmallEtale F) ∈ smallEtaleTopology F ((toSmallEtale F).obj U) :=
  Functor.mem_inducedTopology_iff_of_isCoverDense _ _ S

/-- A family of morphisms of affine schemes étale over `F` generates a covering sieve if and only if
it is jointly surjective. -/
theorem ofArrows_mem_smallEtaleAffineTopology_iff {ι : Type*} {U : SmallEtaleAffine F}
    {W : ι → SmallEtaleAffine F} (f : ∀ i, W i ⟶ U) :
    Sieve.ofArrows W f ∈ smallEtaleAffineTopology F U ↔
      ⋃ i, Set.range (Spec.map (f i).left.unop) = .univ := by
  have h (i : ι) (y : Spec (W i).left.unop) :
      pointSet.map ((toSmallEtale F).map (f i)).left.hom (pointSet.homeomorphOfScheme _ y) =
        pointSet.homeomorphOfScheme (Spec U.left.unop) (Spec.map (f i).left.unop y) :=
    pointSet.map_yoneda_map_homeomorphOfScheme (Spec.map (f i).left.unop) y
  rw [mem_smallEtaleAffineTopology_iff, Sieve.functorPushforward_ofArrows,
    ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨fun hf x ↦ ?_, fun hf p ↦ ?_⟩
  · obtain ⟨i, q, hq⟩ := hf (pointSet.homeomorphOfScheme (Spec U.left.unop) x)
    obtain ⟨y, rfl⟩ := (pointSet.homeomorphOfScheme (Spec (W i).left.unop)).surjective q
    exact ⟨i, y, (pointSet.homeomorphOfScheme _).injective ((h i y).symm.trans hq)⟩
  · obtain ⟨x, rfl⟩ := (pointSet.homeomorphOfScheme (Spec U.left.unop)).surjective p
    obtain ⟨i, y, rfl⟩ := hf x
    exact ⟨i, _, h i y⟩

section Sheaves

variable (F) (A : Type v) [Category.{w} A] [HasLimitsOfSize.{u, u} A]

instance isEquivalence_sheafPushforwardContinuous_smallEtaleAffine_toSmallEtale :
    ((toSmallEtale F).sheafPushforwardContinuous A (smallEtaleAffineTopology F)
      (smallEtaleTopology F)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ A

/-- **Sheaves on the small étale site of `F` are sheaves on the affine schemes étale over `F`**, for
values in a category with `u`-small limits. The inverse functor restricts a sheaf to affine
schemes. -/
@[expose]
noncomputable def smallEtaleAffineSheafEquiv :
    Sheaf (smallEtaleAffineTopology F) A ≌ Sheaf (smallEtaleTopology F) A :=
  Functor.IsDenseSubsite.sheafEquiv _ _ (toSmallEtale F) A

@[simp]
theorem smallEtaleAffineSheafEquiv_inverse :
    (smallEtaleAffineSheafEquiv F A).inverse = (toSmallEtale F).sheafPushforwardContinuous A
      (smallEtaleAffineTopology F) (smallEtaleTopology F) :=
  (rfl)

variable {F A} in
/-- The extension of a sheaf `G` from the affine schemes étale over `F` to the small étale site of
`F` restricts to `G`. -/
noncomputable def smallEtaleAffineSheafEquivFunctorIso
    (G : Sheaf (smallEtaleAffineTopology F) A) :
    (toSmallEtale F).op ⋙ ((smallEtaleAffineSheafEquiv F A).functor.obj G).obj ≅ G.obj :=
  Functor.IsDenseSubsite.sheafEquivFunctorIso (toSmallEtale F) G

variable {F A} in
/-- The morphism from the restriction of the extension of `G` to `G` is the inverse of the unit of
the equivalence `smallEtaleAffineSheafEquiv`. -/
theorem smallEtaleAffineSheafEquivFunctorIso_hom (G : Sheaf (smallEtaleAffineTopology F) A) :
    (smallEtaleAffineSheafEquivFunctorIso G).hom =
      ((smallEtaleAffineSheafEquiv F A).unitIso.inv.app G).hom :=
  Functor.IsDenseSubsite.sheafEquivFunctorIso_hom (toSmallEtale F) G

variable {F A} in
/-- The morphism from `G` to the restriction of its extension is the unit of the equivalence
`smallEtaleAffineSheafEquiv`. -/
theorem smallEtaleAffineSheafEquivFunctorIso_inv (G : Sheaf (smallEtaleAffineTopology F) A) :
    (smallEtaleAffineSheafEquivFunctorIso G).inv =
      ((smallEtaleAffineSheafEquiv F A).unitIso.hom.app G).hom :=
  Functor.IsDenseSubsite.sheafEquivFunctorIso_inv (toSmallEtale F) G

variable {F A} in
/-- The isomorphism `smallEtaleAffineSheafEquivFunctorIso` is natural: the extension of a morphism
of sheaves `φ` to the small étale site of `F` restricts to `φ`. -/
@[reassoc]
theorem smallEtaleAffineSheafEquivFunctorIso_hom_naturality
    {G G' : Sheaf (smallEtaleAffineTopology F) A} (φ : G ⟶ G') :
    Functor.whiskerLeft (toSmallEtale F).op ((smallEtaleAffineSheafEquiv F A).functor.map φ).hom ≫
        (smallEtaleAffineSheafEquivFunctorIso G').hom =
      (smallEtaleAffineSheafEquivFunctorIso G).hom ≫ φ.hom :=
  Functor.IsDenseSubsite.sheafEquivFunctorIso_hom_naturality (toSmallEtale F) φ

end Sheaves

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
