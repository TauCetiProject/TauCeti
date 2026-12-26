/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import TauCeti.AlgebraicGeometry.Descent.Fppf
public import TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Basic
public import TauCeti.CategoryTheory.Subfunctor.Pullback

import TauCeti.AlgebraicGeometry.Sites.Big.Representability
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.EffectiveEpi.Representable
import TauCeti.CategoryTheory.MorphismProperty.Representable.Over

/-!
# Fppf descent of sheaves representable by separated locally quasi-finite morphisms

Let `F` be a sheaf for the fppf topology on schemes with a morphism `f : F ⟶ h_S` to a scheme `S`.
If every base change `F ×_S Sᵢ ⟶ Sᵢ` along an fppf covering `{Sᵢ ⟶ S}` is representable by a
morphism of schemes which is separated, locally of finite type and locally quasi-finite, then so is
`f`. This is
`presheaf_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated_of_isSheaf`, in the namespace
`TauCeti.AlgebraicGeometry`. No quasi-compactness is assumed.

The proof replaces the covering by the single morphism `p : ∐ Sᵢ ⟶ S`. The schemes which represent
the `F ×_S Sᵢ` form a scheme `X` over `∐ Sᵢ`, which represents the base change of `F`. The sheaf `F`
induces a descent datum on `X` relative to `p`
(`CategoryTheory.Functor.RepresentableBy.descentDatum`), which is effective by descent of separated
locally quasi-finite morphisms
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_locallyQuasiFinite`), and the descended scheme
represents `F` (`CategoryTheory.Functor.RepresentableBy.descend`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_nonempty_representableBy_of_locallyQuasiFinite`: the
  statement for a sheaf on the big fppf site of `S` and a single surjective flat morphism locally of
  finite presentation.
* `presheaf_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated_of_isSheaf`, in the
  namespace `TauCeti.AlgebraicGeometry`: the statement for a morphism of sheaves `f : F ⟶ h_S`
  and an fppf covering family.
* `TauCeti.AlgebraicGeometry.presheaf_of_isSheaf_of_fppfCover`: the same statement for every
  property of morphisms of schemes which is local on the target, satisfies fppf descent, and
  implies being locally of finite type, locally quasi-finite and separated.
* `TauCeti.AlgebraicGeometry.presheaf_of_isSheaf_of_forall_exists_fppfCover`: the same statement
  for a morphism of sheaves `F ⟶ G` whose target need not be a scheme, tested fppf locally on every
  scheme over `G`.
* `TauCeti.AlgebraicGeometry.presheaf_of_isPullback_of_isLocallySurjective`: the case where the base
  change of `F ⟶ G` along one fppf locally surjective morphism `h_U ⟶ G` is representable.
* `TauCeti.AlgebraicGeometry.presheaf_ι_of_isSheaf_of_fppfCover`: the case of a subsheaf of the
  functor of points of a scheme.

## References

* [Stacks Project, Lemma 37.57.1](https://stacks.math.columbia.edu/tag/02W8), effectivity.
* [Stacks Project, Lemma 35.39.1](https://stacks.math.columbia.edu/tag/02W5), the passage from
  descent data to sheaves.
* [Stacks Project, Lemma 80.5.2](https://stacks.math.columbia.edu/tag/046J), the statement for
  sheaves.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe w u

/-- **Fppf sheaves locally representable by separated locally quasi-finite schemes are
representable.** Let `p : S' ⟶ S` be surjective, flat and locally of finite presentation, and let
`F` be a sheaf on the big fppf site of `S`. If the restriction of `F` to schemes over `S'` is
represented by a scheme separated, locally of finite type and locally quasi-finite over `S'`, then
`F` is represented by a scheme over `S` with the same properties. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_nonempty_representableBy_of_locallyQuasiFinite
    {S S' : Scheme.{u}} (p : S' ⟶ S) [Surjective p] [Flat p] [LocallyOfFinitePresentation p]
    (F : Sheaf (Scheme.fppfTopology.over S) (Type w)) {X : Over S'} [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [LocallyQuasiFinite X.hom]
    (e : ((Over.map p).op ⋙ F.obj).RepresentableBy X) :
    ∃ X₀ : Over S, IsSeparated X₀.hom ∧ LocallyOfFiniteType X₀.hom ∧ LocallyQuasiFinite X₀.hom ∧
      Nonempty (F.obj.RepresentableBy X₀) := by
  obtain ⟨X₀, h₁, h₂, h₃, f, hf⟩ :=
    e.descentDatum.exists_baseChange_hom_isIso_of_locallyQuasiFinite
  exact ⟨X₀, h₁, h₂, h₃, ⟨e.descend (p.isSheafFor_singleton_counit F) f⟩⟩

namespace TauCeti.AlgebraicGeometry

/-- **Fppf descent of separated locally quasi-finite morphisms** (Stacks, Lemma 37.57.1 (02W8) and
Lemma 80.5.2 (046J)). Let `F` be an fppf sheaf on schemes with a morphism `f : F ⟶ h_S`, and let `𝒰`
be an fppf covering of `S`. If the base changes of `f` to the members of `𝒰` are representable by
morphisms of schemes which are locally of finite type, locally quasi-finite and separated, then so
is `f`. The Stacks Project includes local finite type in the definition of locally quasi-finite. -/
theorem presheaf_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated_of_isSheaf
    {S : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) (f : F ⟶ yoneda.obj S)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, MorphismProperty.presheaf
      (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated : MorphismProperty Scheme.{u})
      (pullback.snd f (yoneda.map (𝒰.f i)))) :
    MorphismProperty.presheaf
      (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated : MorphismProperty Scheme.{u})
      f := by
  -- The members of the covering assemble into a single morphism `p : ∐ Sᵢ ⟶ S`, the member of
  -- the one-member covering `𝒰.sigma`. Instance search does not see `Scheme.fppfPrecoverage` as
  -- the precoverage of flat morphisms locally of finite presentation, nor apply Mathlib's locality
  -- instances to these two properties, so both are supplied by name.
  have : IsZariskiLocalAtSource (@Flat.{u} ⊓ @LocallyOfFinitePresentation) :=
    have : IsZariskiLocalAtSource @Flat.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
    have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
    .inf _ _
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
      (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated : MorphismProperty Scheme.{u})
        Y.hom ∧ Nonempty (((Over.map (𝒰.f i)).op ⋙ Φ.obj).RepresentableBy Y) := by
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
  obtain ⟨X, ⟨⟨_, _⟩, _⟩, ⟨e⟩⟩ := Scheme.OpenCover.exists_hom_mem_nonempty_representableBy
    (sigmaOpenCover 𝒰.X) hΦ'
    (fun i ↦ (eY i).some.ofIso (Functor.isoWhiskerRight (c i) Φ.obj)) _ hY
  obtain ⟨X₀, h₁, h₂, h₃, ⟨e₀⟩⟩ :=
    p.exists_nonempty_representableBy_of_locallyQuasiFinite Φ e
  exact e₀.presheaf_of_hom_mem _ ⟨⟨h₂, h₃⟩, h₁⟩

/-- **Fppf descent of representability over a sheaf.** Let `P` be a property of morphisms of schemes
which is local on the target, satisfies fppf descent, and implies being locally of finite type,
locally quasi-finite and separated. Let `f : F ⟶ G` be a morphism of fppf sheaves on schemes. If for
every `x : h_T ⟶ G` the base changes of `f` to the members of some fppf covering of `T` are
representable by morphisms of schemes with `P`, then so is `f`. -/
theorem presheaf_of_isSheaf_of_forall_exists_fppfCover {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hP : P ≤ (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}))
    {F G : Scheme.{u}ᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hG : Presheaf.IsSheaf Scheme.fppfTopology G) (f : F ⟶ G)
    (h : ∀ ⦃T : Scheme.{u}⦄ (x : yoneda.obj T ⟶ G),
      ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T,
        ∀ i, P.presheaf (pullback.snd f (yoneda.map (𝒰.f i) ≫ x))) :
    P.presheaf f := by
  -- The base change of `f` to a scheme over `G` is a morphism from a sheaf to a scheme.
  have hr : yoneda.relativelyRepresentable f := fun T x ↦ by
    obtain ⟨𝒰, h𝒰⟩ := h x
    have hT : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj T) :=
      (Scheme.fppfTopology.yoneda.obj T).property
    have key := presheaf_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated_of_isSheaf
      (ObjectProperty.prop_limit (Presheaf.IsSheaf Scheme.fppfTopology (A := Type u))
        (cospan f x) (by rintro (_ | _ | _); exacts [hG, hF, hT])) (pullback.snd f x) 𝒰 fun i ↦ by
      have e := (IsPullback.of_hasPullback (pullback.snd f x) (yoneda.map (𝒰.f i))).paste_horiz
        (IsPullback.of_hasPullback f x)
      rw [← e.isoPullback_hom_snd]
      exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
        (MorphismProperty.relative_monotone hP _ (h𝒰 i))
    exact ⟨_, _, _, by
      simpa using (key.rep.isPullback (𝟙 _)).paste_horiz (IsPullback.of_hasPullback f x)⟩
  refine MorphismProperty.relative_of_snd hr fun T x ↦ ?_
  obtain ⟨𝒰, h𝒰⟩ := h x
  refine MorphismProperty.of_pullback_snd_of_fppfCover _ 𝒰 fun i ↦
    MorphismProperty.of_relative_map (F := yoneda) ?_
  have e := ((IsPullback.of_hasPullback (hr.snd x) (𝒰.f i)).map yoneda).paste_horiz
    (hr.isPullback x)
  rw [← e.isoPullback_hom_snd]
  exact (P.presheaf.cancel_left_of_respectsIso _ _).2 (h𝒰 i)

/-- **Fppf descent of representability along a locally surjective morphism**
(cf. Stacks, Lemma 80.5.2 (046J)). Let `P` be as in
`presheaf_of_isSheaf_of_forall_exists_fppfCover`. Let `f : F ⟶ G` be a morphism of fppf sheaves on
schemes and `a : h_U ⟶ G` an fppf locally surjective morphism. If the base change of `f` along `a`
is representable by morphisms of schemes with `P`, then so is `f`. -/
theorem presheaf_of_isPullback_of_isLocallySurjective {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hP : P ≤ (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}))
    {F G W : Scheme.{u}ᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hG : Presheaf.IsSheaf Scheme.fppfTopology G) {f : F ⟶ G} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ G} [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    {fst : W ⟶ F} {snd : W ⟶ yoneda.obj U} (h : IsPullback fst snd f a)
    (hsnd : P.presheaf snd) : P.presheaf f := by
  refine presheaf_of_isSheaf_of_forall_exists_fppfCover hP hF hG f fun T x ↦ ?_
  -- On a covering of `T`, the morphism `x` lifts to `U`.
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_fppfCover_yoneda_map_comp_eq (a := a) x x
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨v, -, hv, -⟩ := h𝒰 i
  have hi : IsPullback (pullback.fst f (yoneda.map (𝒰.f i) ≫ x))
      (pullback.snd f (yoneda.map (𝒰.f i) ≫ x)) f (yoneda.map v ≫ a) := by
    rw [hv]
    exact .of_hasPullback _ _
  exact P.relative_isStableUnderBaseChange.of_isPullback (.of_right' hi h) hsnd

/-- **Fppf descent of representability.** Let `P` be a property of morphisms of schemes which is
local on the target, satisfies fppf descent, and implies being locally of finite type, locally
quasi-finite and separated. Let `F` be an fppf sheaf on schemes and `f : F ⟶ h_S` a morphism. If the
base changes of `f` to the members of an fppf covering of `S` are representable by morphisms of
schemes with `P`, then so is `f`. -/
theorem presheaf_of_isSheaf_of_fppfCover {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hP : P ≤ (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}))
    {S : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (f : F ⟶ yoneda.obj S) (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, P.presheaf (pullback.snd f (yoneda.map (𝒰.f i)))) : P.presheaf f := by
  refine presheaf_of_isSheaf_of_forall_exists_fppfCover hP hF
    (Scheme.fppfTopology.yoneda.obj S).property f fun T x ↦ ?_
  obtain ⟨g, rfl⟩ := yoneda.map_surjective x
  -- Over the pulled back covering of `T`, the base changes of `f` are those of the given ones.
  refine ⟨𝒰.pullback₁ g, fun i ↦ ?_⟩
  have e {y : yoneda.obj ((𝒰.pullback₁ g).X i) ⟶ yoneda.obj S}
      (hy : yoneda.map ((𝒰.pullback₁ g).f i) ≫ yoneda.map g = y) :
      IsPullback (pullback.fst f (yoneda.map ((𝒰.pullback₁ g).f i) ≫ yoneda.map g))
        (pullback.snd f (yoneda.map ((𝒰.pullback₁ g).f i) ≫ yoneda.map g)) f y := by
    subst hy
    exact .of_hasPullback _ _
  have hbc := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) P
  exact hbc.of_isPullback (.of_right' (e (((IsPullback.of_hasPullback g (𝒰.f i)).map yoneda).w))
    (.of_hasPullback f (yoneda.map (𝒰.f i)))) (h i)

/-- Let `P` be a property of morphisms of schemes which is local on the target, satisfies fppf
descent, and implies being locally of finite type, locally quasi-finite and separated. If the
restrictions of a subsheaf `G ⊆ h_S` to the members of an fppf covering of `S` are representable by
morphisms with `P`, then so is `G`. -/
theorem presheaf_ι_of_isSheaf_of_fppfCover {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hP : P ≤ (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}))
    {S : Scheme.{u}} (G : Subfunctor (yoneda.obj S))
    (hG : Presheaf.IsSheaf Scheme.fppfTopology G.toFunctor)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, P.presheaf (G.preimage (yoneda.map (𝒰.f i))).ι) : P.presheaf G.ι := by
  refine presheaf_of_isSheaf_of_fppfCover hP hG G.ι 𝒰 fun i ↦ ?_
  have hpb := (G.isPullback_fromPreimage (yoneda.map (𝒰.f i))).flip
  rw [← hpb.isoPullback_inv_snd]
  exact (P.presheaf.cancel_left_of_respectsIso _ _).2 (h i)

end TauCeti.AlgebraicGeometry
