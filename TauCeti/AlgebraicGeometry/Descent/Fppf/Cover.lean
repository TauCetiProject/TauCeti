/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import TauCeti.AlgebraicGeometry.Descent.Fppf.Basic
public import TauCeti.AlgebraicGeometry.Descent.Representable

import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.MorphismProperty.Representable.Over

/-!
# Descent of representability along fppf covering families

Let `F` be an fppf sheaf on schemes with a morphism `f : F ⟶ h_S` to a scheme, and let `Q` be a
property of morphisms of schemes which is stable under base change and Zariski local on the target.
Suppose that `Q` satisfies effective descent for sheaves along a single surjective flat morphism
`p : S' ⟶ S` locally of finite presentation: a sheaf on schemes over `S` whose restriction to
schemes over `S'` is represented by a scheme with `Q` over `S'` is represented by a scheme with `Q`
over `S`. Then the same holds for covering families: if the base changes of `f` to the members of an
fppf covering of `S` are representable by morphisms with `Q`, so is `f`
(`TauCeti.AlgebraicGeometry.presheaf_of_isSheaf_of_fppfCover_of_effective`).

The proof replaces the covering `{Sᵢ ⟶ S}` by the single morphism `∐ Sᵢ ⟶ S`: the schemes which
represent the `F ×_S Sᵢ` glue to a scheme over `∐ Sᵢ`.

Affine morphisms satisfy effective descent for sheaves
(`AlgebraicGeometry.Scheme.Hom.exists_isAffineHom_nonempty_representableBy`). So a sheaf over `S`
that is fppf locally on `S` a scheme affine over the base is a scheme affine over `S`, and it has
over `S` every property `P` of affine morphisms which descends along fppf coverings, such as being
smooth and affine, if it has it locally
(`TauCeti.AlgebraicGeometry.presheaf_of_isSheaf_of_fppfCover_of_le_isAffineHom`). For a morphism
known to be representable, `P` descends without the condition on affineness
(`CategoryTheory.Functor.relativelyRepresentable.property_snd_of_fppfCover`,
`CategoryTheory.Functor.relativelyRepresentable.presheaf_of_fppfCover`). Separated locally
quasi-finite morphisms are treated in `TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Representable`.

## References

* [Stacks Project, Lemma 35.37.1](https://stacks.math.columbia.edu/tag/0245), effective descent of
  affine schemes.
* [Stacks Project, Lemma 35.39.1](https://stacks.math.columbia.edu/tag/02W5), the passage from
  descent data to sheaves.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- **Descent of representability along covering families.** Let `Q` be a property of morphisms of
schemes, stable under base change and local on the target, which satisfies effective descent for
sheaves along every surjective flat morphism locally of finite presentation (`heff`). Let `F` be an
fppf sheaf on schemes with a morphism `f : F ⟶ h_S`. If the base changes of `f` to the members of an
fppf covering of `S` are representable by morphisms of schemes with `Q`, then so is `f`. -/
theorem presheaf_of_isSheaf_of_fppfCover_of_effective {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]
    (heff : ∀ ⦃S S' : Scheme.{u}⦄ (p : S' ⟶ S) [Surjective p] [Flat p]
      [LocallyOfFinitePresentation p] (F : Sheaf (Scheme.fppfTopology.over S) (Type u))
      (X : Over S'), Q X.hom → ((Over.map p).op ⋙ F.obj).RepresentableBy X →
        ∃ X₀ : Over S, Q X₀.hom ∧ Nonempty (F.obj.RepresentableBy X₀))
    {S : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) (f : F ⟶ yoneda.obj S)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, Q.presheaf (pullback.snd f (yoneda.map (𝒰.f i)))) : Q.presheaf f := by
  -- The members of the covering assemble into a single morphism `p : ∐ Sᵢ ⟶ S`, the member of
  -- the one-member covering `𝒰.sigma`. Instance search does not see `Scheme.fppfPrecoverage` as
  -- the precoverage of flat morphisms locally of finite presentation, so the type of `𝒱` says it.
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S := 𝒰
  let p : ∐ 𝒰.X ⟶ S := Sigma.desc 𝒰.f
  have hp (i : 𝒰.I₀) : Sigma.ι 𝒰.X i ≫ p = 𝒰.f i := Sigma.ι_comp_desc _ _
  obtain ⟨_, _⟩ : Flat p ∧ LocallyOfFinitePresentation p := 𝒱.sigma.map_prop ⟨⟩
  have : Surjective p := inferInstanceAs (Surjective (Sigma.desc 𝒱.f))
  -- The sheaf on schemes over `S` attached to `f`.
  let Φ : Sheaf (Scheme.fppfTopology.over S) (Type u) :=
    ⟨(overYonedaEquivPresheafOver S).functor.obj (Over.mk f),
      (Over.isSheaf_fppfTopology_overYonedaEquivPresheafOver_iff _).2 hF⟩
  -- Its restriction to schemes over `Sᵢ` is represented by the scheme representing `F ×_S Sᵢ`.
  have hrep (i : 𝒰.I₀) : ∃ Y : Over (𝒰.X i),
      Q Y.hom ∧ Nonempty (((Over.map (𝒰.f i)).op ⋙ Φ.obj).RepresentableBy Y) := by
    have hpb := ((h i).rep.isPullback (𝟙 (yoneda.obj (𝒰.X i)))).paste_horiz
      (IsPullback.of_hasPullback f (yoneda.map (𝒰.f i)))
    rw [Category.id_comp] at hpb
    exact ⟨Over.mk ((h i).rep.snd (𝟙 _)), (h i).property_snd _, ⟨hpb.representableByOverMap⟩⟩
  choose Y hY eY using hrep
  -- These schemes glue to a scheme over `∐ Sᵢ`, representing the restriction of `Φ`.
  let Φ' := (Scheme.fppfTopology.overMapPullback (Type u) p).obj Φ
  have hΦ' : Presieve.IsSheaf (Scheme.zariskiTopology.over (∐ 𝒰.X)) Φ'.obj :=
    Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono
      (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _)
      ((isSheaf_iff_isSheaf_of_type _ _).1 Φ'.property)
  let c (i : 𝒰.I₀) : (Over.map (𝒰.f i)).op ≅ (Over.map (Sigma.ι 𝒰.X i) ⋙ Over.map p).op :=
    NatIso.op ((Over.mapComp _ _).symm ≪≫ Over.mapCongr _ _ (hp i))
  obtain ⟨X, hX, ⟨e⟩⟩ := Scheme.OpenCover.exists_hom_mem_nonempty_representableBy
    (sigmaOpenCover 𝒰.X) hΦ'
    (fun i ↦ (eY i).some.ofIso (Functor.isoWhiskerRight (c i) Φ.obj)) Q hY
  obtain ⟨X₀, hX₀, ⟨e₀⟩⟩ := heff p Φ X hX e
  exact e₀.presheaf_of_hom_mem _ hX₀

/-- **Fppf descent for the schemes representing a morphism.** Let `P` be a property of morphisms of
schemes which is local on the target and satisfies fppf descent, let `f : F ⟶ G` be a morphism of
presheaves on schemes which is representable by schemes, and let `x : h_T ⟶ G`. If the base changes
of `f` to the members of an fppf covering of `T` are representable by morphisms of schemes with `P`,
then the morphism of schemes representing the base change of `f` along `x` has `P`. -/
theorem _root_.CategoryTheory.Functor.relativelyRepresentable.property_snd_of_fppfCover
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {F G : Scheme.{u}ᵒᵖ ⥤ Type u} {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f)
    {T : Scheme.{u}} (x : yoneda.obj T ⟶ G) (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T)
    (h : ∀ i, P.presheaf (pullback.snd f (yoneda.map (𝒰.f i) ≫ x))) : P (hf.snd x) := by
  refine MorphismProperty.of_pullback_snd_of_fppfCover _ 𝒰 fun i ↦
    MorphismProperty.of_relative_map (F := yoneda) ?_
  have e := ((IsPullback.of_hasPullback (hf.snd x) (𝒰.f i)).map yoneda).paste_horiz
    (hf.isPullback x)
  rw [← e.isoPullback_hom_snd]
  exact (P.presheaf.cancel_left_of_respectsIso _ _).2 (h i)

/-- **Fppf descent of properties of representable morphisms.** Let `P` be a property of morphisms of
schemes which is local on the target and satisfies fppf descent, and let `f : F ⟶ h_S` be a morphism
of presheaves on schemes which is representable by schemes. If the base changes of `f` to the
members of an fppf covering of `S` are representable by morphisms of schemes with `P`, then so is
`f`. -/
theorem _root_.CategoryTheory.Functor.relativelyRepresentable.presheaf_of_fppfCover
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {S : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u} {f : F ⟶ yoneda.obj S}
    (hf : yoneda.relativelyRepresentable f) (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, P.presheaf (pullback.snd f (yoneda.map (𝒰.f i)))) : P.presheaf f := by
  refine MorphismProperty.relative_of_snd hf fun T x ↦ ?_
  obtain ⟨g, rfl⟩ := yoneda.map_surjective x
  -- Over the pulled back covering of `T`, the base changes of `f` are those of the given ones.
  refine hf.property_snd_of_fppfCover _ (𝒰.pullback₁ g) fun i ↦ ?_
  have e {y : yoneda.obj ((𝒰.pullback₁ g).X i) ⟶ yoneda.obj S}
      (hy : yoneda.map ((𝒰.pullback₁ g).f i) ≫ yoneda.map g = y) :
      IsPullback (pullback.fst f (yoneda.map ((𝒰.pullback₁ g).f i) ≫ yoneda.map g))
        (pullback.snd f (yoneda.map ((𝒰.pullback₁ g).f i) ≫ yoneda.map g)) f y := by
    subst hy
    exact .of_hasPullback _ _
  have hbc := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) P
  exact hbc.of_isPullback (.of_right' (e (((IsPullback.of_hasPullback g (𝒰.f i)).map yoneda).w))
    (.of_hasPullback f (yoneda.map (𝒰.f i)))) (h i)

/-- **Fppf descent of affine morphisms to sheaves.** Let `P` be a property of affine morphisms of
schemes which is local on the target and satisfies fppf descent. Let `F` be an fppf sheaf on schemes
with a morphism `f : F ⟶ h_S`. If the base changes of `f` to the members of an fppf covering of `S`
are representable by morphisms of schemes with `P`, then so is `f`. -/
theorem presheaf_of_isSheaf_of_fppfCover_of_le_isAffineHom {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hP : P ≤ @IsAffineHom) {S : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) (f : F ⟶ yoneda.obj S)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, P.presheaf (pullback.snd f (yoneda.map (𝒰.f i)))) : P.presheaf f := by
  have hf : MorphismProperty.presheaf @IsAffineHom f :=
    presheaf_of_isSheaf_of_fppfCover_of_effective
      (fun _ _ p _ _ _ Φ X hX e ↦
        have : IsAffineHom X.hom := hX
        p.exists_isAffineHom_nonempty_representableBy Φ e) hF f 𝒰
      fun i ↦ MorphismProperty.relative_monotone hP _ (h i)
  exact hf.rep.presheaf_of_fppfCover 𝒰 h

end TauCeti.AlgebraicGeometry
