/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic

import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Algebraic spaces

An *algebraic space* is a presheaf of sets `F` on the big category of schemes which is a sheaf
for the fppf topology, whose diagonal `F ⟶ F ⨯ F` is representable by schemes, and which admits
an *étale atlas*: a scheme `U` with a morphism `h_U ⟶ F` that is representable by schemes and
whose base change along every `h_T ⟶ F` is an étale surjective morphism of schemes (Stacks,
Definition 65.6.1 (025Y)). This file defines the three predicates and their elementary API.

Representability of a morphism of presheaves is Mathlib's `Functor.relativelyRepresentable` for
the Yoneda embedding, and being étale and surjective after every base change is Mathlib's
`MorphismProperty.presheaf`. By Mathlib's `Functor.relativelyRepresentable.diag_iff`, the diagonal
of `F` is representable exactly when every morphism `h_U ⟶ F` from a scheme is. Every scheme is
an algebraic space, with no separatedness hypothesis.

## Main definitions

* `TauCeti.AlgebraicGeometry.SchemePresheaf`: presheaves of sets on the category of schemes.
* `TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal F`: the diagonal of `F` is representable
  by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas a`: a morphism `a : h_U ⟶ F` from a scheme is
  representable by étale surjective morphisms of schemes.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace F`: `F` is an fppf sheaf with representable
  diagonal and an étale atlas.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.representableDiagonal_iff`: the diagonal of `F` is
  representable if and only if every morphism from a scheme to `F` is.
* `TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.pullback_diagonal`: if `F` has
  representable diagonal, so has every morphism `F ⟶ G`.
* `TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.of_mono`: a presheaf with a monomorphism
  to a presheaf with representable diagonal has representable diagonal.
* `TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.monomorphisms_diag`: a representable
  diagonal is representable by monomorphisms of schemes.
* `TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff`: for a morphism of schemes `f`,
  `h_f` is an étale atlas if and only if `f` is étale and surjective.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.comp`: composing an étale atlas with a morphism
  whose base changes are étale and surjective gives an étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.isLocallySurjective`: an étale atlas of a presheaf is
  fppf locally surjective.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.hom_ext`: morphisms to an fppf separated presheaf
  agree if they agree on an étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.yoneda_map_comp`: precomposing an étale atlas with
  an étale surjective morphism of schemes gives an étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.exists_commSq`: over étale atlases of its source
  and target, a morphism of presheaves is covered by a morphism of schemes.
* `TauCeti.AlgebraicGeometry.Spaces.exists_mono_etale_comp_eq_snd`: the projection from the
  self-pullback of an étale chart of a monomorphism is a monomorphism followed by an étale morphism.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj` and
  `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_isRepresentable`: every scheme, and every
  representable presheaf, is an algebraic space.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_iso`: being an algebraic space is
  invariant under isomorphism of presheaves.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isSheaf_zariskiTopology`: an algebraic space
  is a Zariski sheaf.

## References

* [Stacks Project, Definition 65.6.1](https://stacks.math.columbia.edu/tag/025Y)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- Presheaves of sets on the category of schemes. Algebraic spaces are the presheaves
satisfying `Spaces.IsAlgebraicSpace`. -/
abbrev SchemePresheaf := Scheme.{u}ᵒᵖ ⥤ Type u

namespace Spaces

/-- The diagonal `F ⟶ F ⨯ F` of a presheaf on schemes is representable by schemes: its base
change along every morphism `h_T ⟶ F ⨯ F` from a scheme is a morphism of schemes. -/
def RepresentableDiagonal (F : SchemePresheaf.{u}) : Prop :=
  yoneda.relativelyRepresentable (diag F)

/-- Unfolds `RepresentableDiagonal F` to its defining statement about the diagonal `diag F`. -/
theorem representableDiagonal_iff_diag {F : SchemePresheaf.{u}} :
    RepresentableDiagonal F ↔ yoneda.relativelyRepresentable (diag F) :=
  Iff.rfl

/-- The diagonal of `F` is representable exactly when every morphism from a scheme to `F` is
representable by schemes. -/
theorem representableDiagonal_iff {F : SchemePresheaf.{u}} :
    RepresentableDiagonal F ↔
      ∀ ⦃U : Scheme.{u}⦄ (g : yoneda.obj U ⟶ F), yoneda.relativelyRepresentable g :=
  Functor.relativelyRepresentable.diag_iff

/-- If the diagonal of `F` is representable, then every morphism from a scheme to `F` is
representable by schemes. -/
theorem RepresentableDiagonal.relativelyRepresentable {F : SchemePresheaf.{u}}
    (hF : RepresentableDiagonal F) {U : Scheme.{u}} (g : yoneda.obj U ⟶ F) :
    yoneda.relativelyRepresentable g :=
  representableDiagonal_iff.1 hF g

/-- If `F` has representable diagonal, then so has every morphism `f : F ⟶ G`: the relative diagonal
`F ⟶ F ×_G F` is representable by schemes. -/
theorem RepresentableDiagonal.pullback_diagonal {F G : SchemePresheaf.{u}}
    (hF : RepresentableDiagonal F) (f : F ⟶ G) :
    yoneda.relativelyRepresentable (pullback.diagonal f) :=
  (representableDiagonal_iff_diag.1 hF).pullback_diagonal f

/-- The functor of points of a scheme has representable diagonal. No separatedness hypothesis
is needed: the base changes of the diagonal are fibre products of schemes. -/
theorem RepresentableDiagonal.yoneda_obj (X : Scheme.{u}) :
    RepresentableDiagonal (yoneda.obj X) :=
  representableDiagonal_iff.2 fun _ g ↦ by
    simpa using Functor.relativelyRepresentable.map yoneda (yoneda.preimage g)

/-- A presheaf `G` with a monomorphism to a presheaf `F` with representable diagonal has
representable diagonal: a pullback of `h_U ⟶ G` and `h_V ⟶ G` is one of their composites with the
monomorphism `G ⟶ F`. -/
theorem RepresentableDiagonal.of_mono {F G : SchemePresheaf.{u}} (hF : RepresentableDiagonal F)
    (ι : G ⟶ F) [Mono ι] : RepresentableDiagonal G := by
  refine representableDiagonal_iff.2 fun U g V h ↦ ?_
  obtain ⟨W, snd, fst', hW⟩ := hF.relativelyRepresentable (g ≫ ι) (h ≫ ι)
  exact ⟨W, snd, fst', IsPullback.of_isLimit (PullbackCone.isLimitOfFactors (g ≫ ι) (h ≫ ι) ι g h
    rfl rfl _ hW.isLimit)⟩

/-- Having representable diagonal is invariant under isomorphism of presheaves. -/
theorem RepresentableDiagonal.of_iso {F G : SchemePresheaf.{u}} (e : F ≅ G)
    (hF : RepresentableDiagonal F) : RepresentableDiagonal G :=
  hF.of_mono e.inv

/-- A representable diagonal is representable by monomorphisms of schemes. -/
theorem RepresentableDiagonal.monomorphisms_diag {F : SchemePresheaf.{u}}
    (hF : RepresentableDiagonal F) :
    MorphismProperty.presheaf (MorphismProperty.monomorphisms Scheme.{u}) (diag F) :=
  MorphismProperty.relative_monomorphisms_of_mono (representableDiagonal_iff_diag.1 hF)

/-- A morphism `a : h_U ⟶ F` from a scheme is an *étale atlas* if it is representable by schemes
and its base change along every morphism `h_T ⟶ F` from a scheme is an étale surjective morphism
of schemes. -/
structure EtaleAtlas {F : SchemePresheaf.{u}} {U : Scheme.{u}} (a : yoneda.obj U ⟶ F) : Prop where
  /-- The base changes of an étale atlas along morphisms from schemes are étale. -/
  etale : MorphismProperty.presheaf @Etale a
  /-- The base changes of an étale atlas along morphisms from schemes are surjective. -/
  surjective : MorphismProperty.presheaf @Surjective a

namespace EtaleAtlas

variable {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}

/-- An étale atlas is representable by schemes. -/
theorem relativelyRepresentable (ha : EtaleAtlas a) : yoneda.relativelyRepresentable a :=
  ha.etale.rep

/-- The base change of an étale atlas along a morphism from a scheme is étale. -/
theorem etale_snd (ha : EtaleAtlas a) {T : Scheme.{u}} (g : yoneda.obj T ⟶ F) :
    Etale (ha.relativelyRepresentable.snd g) :=
  ha.etale.property_snd g

/-- The base change of an étale atlas along a morphism from a scheme is surjective. -/
theorem surjective_snd (ha : EtaleAtlas a) {T : Scheme.{u}} (g : yoneda.obj T ⟶ F) :
    Surjective (ha.relativelyRepresentable.snd g) :=
  ha.surjective.property_snd g

/-- An étale atlas is representable by étale surjections. -/
theorem presheaf_surjective_inf_etale (ha : EtaleAtlas a) :
    MorphismProperty.presheaf (@Surjective ⊓ @Etale) a :=
  ⟨ha.relativelyRepresentable, fun _ _ g fst snd sq ↦
    ⟨ha.surjective.property g fst snd sq, ha.etale.property g fst snd sq⟩⟩

/-- A morphism from a scheme that is representable by schemes, with étale and surjective base
changes along every morphism from a scheme, is an étale atlas. -/
theorem of_snd (hr : yoneda.relativelyRepresentable a)
    (he : ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ F), Etale (hr.snd g))
    (hs : ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ F), Surjective (hr.snd g)) :
    EtaleAtlas a :=
  -- Instance search does not derive `RespectsIso` for étale morphisms from their stability
  -- under base change.
  have : MorphismProperty.RespectsIso @Etale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  ⟨MorphismProperty.relative_of_snd hr he, MorphismProperty.relative_of_snd hr hs⟩

/-- Composing an étale atlas with an isomorphism of presheaves gives an étale atlas. -/
theorem comp_iso (ha : EtaleAtlas a) {G : SchemePresheaf.{u}} (e : F ≅ G) :
    EtaleAtlas (a ≫ e.hom) :=
  ⟨(MorphismProperty.relative_respectsIso _).postcomp _ e.hom _ ha.etale,
    (MorphismProperty.relative_respectsIso _).postcomp _ e.hom _ ha.surjective⟩

/-- Composing an étale atlas `a : h_U ⟶ F` with a morphism `g : F ⟶ G` whose base changes along
morphisms from schemes are étale and surjective gives an étale atlas. -/
theorem comp (ha : EtaleAtlas a) {G : SchemePresheaf.{u}} {g : F ⟶ G}
    (he : MorphismProperty.presheaf @Etale g) (hs : MorphismProperty.presheaf @Surjective g) :
    EtaleAtlas (a ≫ g) := by
  -- Instance search does not recover the parents `IsStableUnderComposition` of the
  -- `IsMultiplicative` instances of étale and surjective morphisms, nor see through
  -- `MorphismProperty.presheaf`, so provide the relative instances locally.
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
  exact ⟨MorphismProperty.comp_mem _ _ _ ha.etale he,
    MorphismProperty.comp_mem _ _ _ ha.surjective hs⟩

/-- An étale atlas of the pullback of a representable étale surjection along a morphism of
presheaves, composed with the pullback projection, is an étale atlas of the source. -/
theorem comp_of_isPullback {A G P : SchemePresheaf.{u}} {a : A ⟶ F} {ι : G ⟶ F}
    {p₁ : P ⟶ A} {p₂ : P ⟶ G} {V : Scheme.{u}} {b : yoneda.obj V ⟶ P}
    (hb : EtaleAtlas b) (he : MorphismProperty.presheaf @Etale a)
    (hs : MorphismProperty.presheaf @Surjective a) (hP : IsPullback p₁ p₂ a ι) :
    EtaleAtlas (b ≫ p₂) := by
  -- Mathlib's `relative_isStableUnderBaseChange` is a lemma rather than an instance.
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact hb.comp (MorphismProperty.of_isPullback hP he)
    (MorphismProperty.of_isPullback hP hs)

/-- **An étale atlas is fppf locally surjective.** For an étale atlas `a : h_U ⟶ F` of a presheaf
`F`, every `T`-point of `F` lifts to `U` after pulling back along the étale surjective base change
`U ×_F T ⟶ T`, which is an fppf covering. -/
theorem isLocallySurjective (ha : EtaleAtlas a) :
    Presheaf.IsLocallySurjective Scheme.fppfTopology a where
  imageSieve_mem {T} x := by
    let g : yoneda.obj T ⟶ F := yonedaEquiv.symm x
    have hr := ha.relativelyRepresentable
    have := ha.etale_snd g
    have := ha.surjective_snd g
    refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
      (hr.snd g).singleton_mem_fppfPrecoverage)
    rintro T' f ⟨W, b, c, ⟨⟩, rfl⟩
    refine ⟨b ≫ hr.fst' g, ?_⟩
    have hw := congrArg (fun φ ↦ yonedaEquiv (yoneda.map b ≫ φ)) (hr.isPullback' g).w
    simp only [← Functor.map_comp_assoc, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hw
    exact hw.trans (yonedaEquiv_symm_app_apply _ _ _)

/-- Two morphisms to an fppf separated presheaf, for instance to an algebraic space, agree if they
agree on an étale atlas. -/
theorem hom_ext (ha : EtaleAtlas a) {G : SchemePresheaf.{u}}
    (hG : Presieve.IsSeparated Scheme.fppfTopology G) {f g : F ⟶ G} (h : a ≫ f = a ≫ g) : f = g :=
  have := ha.isLocallySurjective
  Presheaf.hom_ext_of_isLocallySurjective Scheme.fppfTopology a hG h

end EtaleAtlas

/-- For a morphism of schemes `f : U ⟶ X`, the induced morphism of functors of points
`h_U ⟶ h_X` is an étale atlas if and only if `f` is étale and surjective. -/
@[simp]
theorem etaleAtlas_yoneda_map_iff {U X : Scheme.{u}} (f : U ⟶ X) :
    EtaleAtlas (yoneda.map f) ↔ Etale f ∧ Surjective f :=
  ⟨fun ha ↦ ⟨MorphismProperty.of_relative_map ha.etale,
      MorphismProperty.of_relative_map ha.surjective⟩,
    fun ⟨hf, hs⟩ ↦ ⟨MorphismProperty.relative_map hf, MorphismProperty.relative_map hs⟩⟩

/-- An isomorphism from the functor of points of a scheme is an étale atlas. -/
theorem EtaleAtlas.of_isIso {F : SchemePresheaf.{u}} {U : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    [IsIso a] : EtaleAtlas a := by
  simpa using ((etaleAtlas_yoneda_map_iff (𝟙 U)).2 ⟨inferInstance, inferInstance⟩).comp_iso
    (asIso a)

/-- Precomposing an étale atlas with an étale surjective morphism of schemes gives an étale
atlas. -/
theorem EtaleAtlas.yoneda_map_comp {F : SchemePresheaf.{u}} {U V : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) (f : V ⟶ U) [Etale f] [Surjective f] :
    EtaleAtlas (yoneda.map f ≫ a) :=
  ((etaleAtlas_yoneda_map_iff f).2 ⟨‹_›, ‹_›⟩).comp ha.etale ha.surjective

/-- Over étale atlases `a : h_U₀ ⟶ F` and `b : h_V ⟶ G`, every morphism `f : F ⟶ G` is covered by a
morphism of schemes `h : U ⟶ V`, with `U` an étale atlas of `F` refining `U₀`: take
`U = U₀ ×_G V`. -/
theorem EtaleAtlas.exists_commSq {F G : SchemePresheaf.{u}} {U₀ V : Scheme.{u}}
    {a : yoneda.obj U₀ ⟶ F} {b : yoneda.obj V ⟶ G} (ha : EtaleAtlas a) (hb : EtaleAtlas b)
    (f : F ⟶ G) :
    ∃ (U : Scheme.{u}) (p : U ⟶ U₀) (h : U ⟶ V),
      EtaleAtlas (yoneda.map p ≫ a) ∧ (yoneda.map p ≫ a) ≫ f = yoneda.map h ≫ b :=
  have hr := hb.relativelyRepresentable
  have := hb.etale_snd (a ≫ f)
  have := hb.surjective_snd (a ≫ f)
  ⟨_, hr.snd (a ≫ f), hr.fst' (a ≫ f), ha.yoneda_map_comp _, by
    simpa using (hr.isPullback' (a ≫ f)).w.symm⟩

/-- Let `a ≫ f = h ≫ b` be a square with `f` a monomorphism, `a` an étale morphism from a
scheme `U` and `h : U ⟶ V` a morphism of schemes. Then the projection `U ×_V U ⟶ U` factors as a
monomorphism to some scheme followed by an étale morphism. -/
theorem exists_mono_etale_comp_eq_snd {F G : SchemePresheaf.{u}} {f : F ⟶ G} [Mono f]
    {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ G} {h : U ⟶ V}
    (ha : MorphismProperty.presheaf @Etale a) (w : a ≫ f = yoneda.map h ≫ b) :
    ∃ (R : Scheme.{u}) (k : pullback h h ⟶ R) (e : R ⟶ U),
      Mono k ∧ Etale e ∧ k ≫ e = pullback.snd h h := by
  have hr := ha.rep
  have hpq : yoneda.map (pullback.fst h h) ≫ a = yoneda.map (pullback.snd h h) ≫ a := by
    rw [← cancel_mono f, Category.assoc, Category.assoc, w, ← Functor.map_comp_assoc,
      pullback.condition, Functor.map_comp_assoc]
  -- The scheme is `U ×_F U`, and the comparison `k : U ×_V U ⟶ U ×_F U` is compatible with both
  -- projections to `U`.
  have hk₁ := hr.lift'_fst (pullback.fst h h) (pullback.snd h h) hpq
  have hk₂ := hr.lift'_snd (pullback.fst h h) (pullback.snd h h) hpq
  exact ⟨_, hr.lift' (pullback.fst h h) (pullback.snd h h) hpq, hr.snd a, ⟨fun x y hxy ↦
    pullback.hom_ext (by rw [← hk₁, reassoc_of% hxy]) (by rw [← hk₂, reassoc_of% hxy])⟩,
    ha.property_snd a, hk₂⟩

/-- A presheaf on schemes is an *algebraic space* if it is a sheaf for the fppf topology, its
diagonal is representable by schemes, and it admits an étale atlas (Stacks, Definition 65.6.1
(025Y)). -/
structure IsAlgebraicSpace (F : SchemePresheaf.{u}) : Prop where
  /-- An algebraic space is a sheaf for the fppf topology. -/
  isSheaf : Presheaf.IsSheaf Scheme.fppfTopology F
  /-- An algebraic space has representable diagonal. -/
  representableDiagonal : RepresentableDiagonal F
  /-- An algebraic space admits an étale atlas. -/
  exists_etaleAtlas : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a

namespace IsAlgebraicSpace

/-- Being an algebraic space is invariant under isomorphism of presheaves. -/
theorem of_iso {F G : SchemePresheaf.{u}} (e : F ≅ G) (hF : IsAlgebraicSpace F) :
    IsAlgebraicSpace G where
  isSheaf := (Presheaf.isSheaf_of_iso_iff e).1 hF.isSheaf
  representableDiagonal := hF.representableDiagonal.of_iso e
  exists_etaleAtlas := by
    obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
    exact ⟨U, a ≫ e.hom, ha.comp_iso e⟩

/-- The functor of points of a scheme is an algebraic space. -/
theorem yoneda_obj (X : Scheme.{u}) : IsAlgebraicSpace (yoneda.obj X) where
  isSheaf := (Scheme.fppfTopology.yoneda.obj X).property
  representableDiagonal := .yoneda_obj X
  exists_etaleAtlas := ⟨X, 𝟙 _, .of_isIso _⟩

/-- A representable presheaf on schemes is an algebraic space. -/
theorem of_isRepresentable (F : SchemePresheaf.{u}) [F.IsRepresentable] : IsAlgebraicSpace F :=
  (yoneda_obj F.reprX).of_iso F.reprW

/-- An algebraic space is a Zariski sheaf, since the Zariski topology is coarser than the fppf
topology. -/
theorem isSheaf_zariskiTopology {F : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F) :
    Presheaf.IsSheaf Scheme.zariskiTopology F :=
  hF.isSheaf.of_le (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage)

end IsAlgebraicSpace

end Spaces

end TauCeti.AlgebraicGeometry
