/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Basic

import TauCeti.AlgebraicGeometry.Sites.Big.Representability
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Comma.Presheaf.OverYonedaRepresentable
import TauCeti.CategoryTheory.EffectiveEpi.Representable

/-!
# Fppf descent of sheaves representable by separated locally quasi-finite morphisms

Let `F` be a sheaf for the fppf topology on schemes with a morphism `f : F ⟶ h_S` to a scheme `S`.
If every base change `F ×_S Sᵢ ⟶ Sᵢ` along an fppf covering `{Sᵢ ⟶ S}` is representable by a
morphism of schemes which is separated, locally of finite type and locally quasi-finite, then so is
`f` (`TauCeti.AlgebraicGeometry.quasiFiniteDescent`). No quasi-compactness is assumed.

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
* `TauCeti.AlgebraicGeometry.quasiFiniteDescent`: the statement for a morphism of sheaves
  `f : F ⟶ h_S` and an fppf covering family.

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

/-! Instance search does not find the locality and stability of the intersection of the three
properties, because they are not written as bundled morphism properties; it is supplied by name. -/

private theorem isZariskiLocalAtTarget_inf_isSeparated :
    IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}) :=
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFiniteType
  have : IsZariskiLocalAtTarget @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyQuasiFinite
  have : IsZariskiLocalAtTarget
      (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u}) := .inf _ _
  .inf _ _

private theorem isStableUnderBaseChange_inf_isSeparated :
    MorphismProperty.IsStableUnderBaseChange (@LocallyOfFiniteType.{u} ⊓
      @LocallyQuasiFinite ⊓ @IsSeparated : MorphismProperty Scheme.{u}) :=
  have : MorphismProperty.IsStableUnderBaseChange @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.isStableUnderBaseChange RingHom.finiteType_isStableUnderBaseChange
  have : MorphismProperty.IsStableUnderBaseChange @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.isStableUnderBaseChange RingHom.QuasiFinite.isStableUnderBaseChange
  have : MorphismProperty.IsStableUnderBaseChange
      (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u}) := .inf
  .inf

/-- An fppf covering assembles into a single surjective flat morphism locally of finite
presentation `∐ Sᵢ ⟶ S`. -/
private theorem sigmaDesc_of_fppfCover {S : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S) :
    Surjective (Sigma.desc 𝒰.f) ∧ Flat (Sigma.desc 𝒰.f) ∧
      LocallyOfFinitePresentation (Sigma.desc 𝒰.f) := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  refine ⟨?_, IsZariskiLocalAtSource.sigmaDesc (P := @Flat) fun i ↦ (𝒰.map_prop i).1,
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFinitePresentation) fun i ↦
      (𝒰.map_prop i).2⟩
  -- `Scheme.fppfPrecoverage` is the precoverage of jointly surjective families of flat morphisms
  -- locally of finite presentation; instance search does not unfold it.
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S := 𝒰
  exact inferInstanceAs (Surjective (Sigma.desc 𝒱.f))

/-- **Fppf descent of separated locally quasi-finite morphisms** (Stacks, Lemma 37.57.1 (02W8) and
Lemma 80.5.2 (046J)). Let `F` be an fppf sheaf on schemes with a morphism `f : F ⟶ h_S`, and let `𝒰`
be an fppf covering of `S`. If the base changes of `f` to the members of `𝒰` are representable by
morphisms of schemes which are locally of finite type, locally quasi-finite and separated, then so
is `f`. The Stacks Project includes local finite type in the definition of locally quasi-finite. -/
theorem quasiFiniteDescent {S : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) (f : F ⟶ yoneda.obj S)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, MorphismProperty.presheaf
      (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated : MorphismProperty Scheme.{u})
      (pullback.snd f (yoneda.map (𝒰.f i)))) :
    MorphismProperty.presheaf
      (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated : MorphismProperty Scheme.{u})
      f := by
  have := isZariskiLocalAtTarget_inf_isSeparated.{u}
  have := isStableUnderBaseChange_inf_isSeparated.{u}
  -- The members of the covering assemble into a single morphism `p : ∐ Sᵢ ⟶ S`.
  let p : ∐ 𝒰.X ⟶ S := Sigma.desc 𝒰.f
  have hp (i : 𝒰.I₀) : Sigma.ι 𝒰.X i ≫ p = 𝒰.f i := Sigma.ι_comp_desc _ _
  obtain ⟨_, _, _⟩ : Surjective p ∧ Flat p ∧ LocallyOfFinitePresentation p :=
    sigmaDesc_of_fppfCover 𝒰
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

end TauCeti.AlgebraicGeometry
