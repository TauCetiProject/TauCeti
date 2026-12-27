/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Covering families of the fppf precoverage

Isomorphisms form singleton coverings in `AlgebraicGeometry.Scheme.fppfPrecoverage`
(`AlgebraicGeometry.Scheme.hasIsos_fppfPrecoverage`), and the fppf precoverage of `Scheme.{u}` is
`u`-small (`AlgebraicGeometry.Scheme.small_fppfPrecoverage`) and jointly surjective
(`AlgebraicGeometry.Scheme.jointlySurjective_fppfPrecoverage`). The property defining it, being flat
and locally of finite presentation, is stable under base change and multiplicative, so Mathlib's
`AlgebraicGeometry.Scheme.exists_cover_of_mem_grothendieckTopology` extracts a cover from every
covering sieve of the fppf topology. A finite map between field spectra is
a singleton fppf cover. The pullback of a singleton fppf cover is again a cover, so sheaves
satisfy the sheaf condition for the base change counit.

Two morphisms from `yoneda.obj T` to a presheaf `F` lift, over the members of an fppf covering of
`T`, along any fppf locally surjective morphism `yoneda.obj U ⟶ F`
(`AlgebraicGeometry.Scheme.exists_fppfCover_yoneda_map_comp_eq`). Hence joint surjectivity of a
family of representable morphisms to `F` can be checked after base change along `yoneda.obj U ⟶ F`
(`AlgebraicGeometry.Scheme.exists_mem_range_snd_of_isLocallySurjective`).

An fppf covering sieve of a scheme with quasi-compact underlying space contains the members of a
finite affine flat cover by morphisms locally of finite presentation
(`AlgebraicGeometry.Scheme.exists_affineCover_flat_of_mem_fppfTopology`): the members of an fppf
cover are open maps, so finitely many affine opens of them already cover the scheme.

An fppf sheaf on `Over S` satisfies the sheaf condition for a topology on schemes if it does so
after restriction to a flat, surjective base change locally of finite presentation
(`AlgebraicGeometry.Scheme.Hom.isSheaf_of_isSheaf_over_map_op_comp`).
-/

public section

universe u v

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Singletons of isomorphisms are fppf coverings. -/
instance hasIsos_fppfPrecoverage : fppfPrecoverage.{u}.HasIsos :=
  ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩

/-- The fppf precoverage is `u`-small: its covering families can be indexed by the points of the
target. Instance search does not see `fppfPrecoverage` as `precoverage _`. -/
instance small_fppfPrecoverage : Precoverage.Small.{u} fppfPrecoverage.{u} :=
  inferInstanceAs (Precoverage.Small.{u} (precoverage _))

/-- Fppf covering families are jointly surjective. Instance search does not see `fppfPrecoverage`
as `precoverage _`. -/
instance jointlySurjective_fppfPrecoverage : JointlySurjective fppfPrecoverage.{u} :=
  inferInstanceAs (JointlySurjective (precoverage _))

/-- A subset of a scheme is open exactly when its preimage on each member of an fppf
cover is open. -/
theorem Cover.isOpen_iff_of_fppf {S : Scheme.{u}} (𝒰 : Cover.{v} fppfPrecoverage S)
    {U : Set S} : IsOpen U ↔ ∀ i, IsOpen (𝒰.f i ⁻¹' U) := by
  refine ⟨fun h i ↦ h.preimage (𝒰.f i).continuous, fun hU ↦ ?_⟩
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  obtain ⟨i, t, rfl⟩ := Cover.exists_eq
    (K := precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) 𝒰 s
  obtain ⟨hf, hp⟩ := Cover.map_prop (P := @Flat ⊓ @LocallyOfFinitePresentation) 𝒰 i
  exact ⟨_, Set.image_preimage_subset (𝒰.f i) U, (𝒰.f i).isOpenMap _ (hU i), t, hs, rfl⟩

/-- Flat morphisms locally of finite presentation are stable under base change. Instance search does
not find this from the instance for an infimum of two properties. -/
instance isStableUnderBaseChange_flat_inf_locallyOfFinitePresentation :
    (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
  .inf (P := @Flat) (Q := @LocallyOfFinitePresentation)

/-- Flat morphisms locally of finite presentation contain the identities and are stable under
composition. Instance search does not find this from the instance for an infimum of two
properties. -/
instance isMultiplicative_flat_inf_locallyOfFinitePresentation :
    (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsMultiplicative :=
  .inf (P := @Flat) (Q := @LocallyOfFinitePresentation)

section Singleton

variable {S : Scheme.{u}}

/-- A single flat, surjective, locally finitely presented map is a cover in the big fppf site. -/
theorem generate_singleton_mem_fppfTopology_over {U V : Over S} (d : U ⟶ V)
    [Flat d.left] [Surjective d.left] [LocallyOfFinitePresentation d.left] :
    Sieve.generate (Presieve.singleton d) ∈ (fppfTopology.over S) V :=
  (fppfTopology.generate_singleton_mem_over_iff d).2
    (Precoverage.generate_mem_toGrothendieck d.left.singleton_mem_fppfPrecoverage)

/-- A finite morphism between spectra of fields gives a single fppf cover over the base. -/
theorem generate_singleton_mem_fppfTopology_over_of_isFinite {L K : Type u} [Field L] [Field K]
    {a : Spec (.of K) ⟶ S} {b : Spec (.of L) ⟶ S}
    (j : Over.mk a ⟶ Over.mk b) [IsFinite j.left] :
    Sieve.generate (Presieve.singleton j) ∈ (fppfTopology.over S) (Over.mk b) := by
  let e : Spec (.of K) ⟶ Spec (.of L) := j.left
  -- `Over.mk` has these field spectra as its left objects; use that presentation for
  -- instance search on their underlying morphism.
  have : IsFinite e := inferInstanceAs (IsFinite j.left)
  have : Flat j.left := inferInstanceAs (Flat e)
  have : Surjective j.left := inferInstanceAs (Surjective e)
  have hfp : LocallyOfFinitePresentation e :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation j.left := hfp
  exact generate_singleton_mem_fppfTopology_over j

/-- A finite map of field spectra and its compatibility with the maps to the base determine a
singleton cover in the big fppf site. -/
theorem generate_singleton_mem_fppfTopology_over_homMk_of_isFinite
    {L K : Type u} [Field L] [Field K] {a : Spec (.of K) ⟶ S} {b : Spec (.of L) ⟶ S}
    (e : Spec (.of K) ⟶ Spec (.of L)) [IsFinite e] (w : e ≫ b = a) :
    Sieve.generate (Presieve.singleton (Over.homMk e w : Over.mk a ⟶ Over.mk b)) ∈
      (fppfTopology.over S) (Over.mk b) := by
  have : IsFinite (Over.homMk e w : Over.mk a ⟶ Over.mk b).left := by
    simpa only [Over.homMk_left] using (inferInstance : IsFinite e)
  exact generate_singleton_mem_fppfTopology_over_of_isFinite (Over.homMk e w)

end Singleton

/-- Let `a : h_U ⟶ F` be an fppf locally surjective morphism of presheaves, where `h_U` is
`yoneda.obj U`. For two morphisms `x, y : h_T ⟶ F` there is an fppf covering of `T` over whose
members both lift to `U`. -/
theorem exists_fppfCover_yoneda_map_comp_eq {F : Scheme.{u}ᵒᵖ ⥤ Type u} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} [Presheaf.IsLocallySurjective fppfTopology a] {T : Scheme.{u}}
    (x y : yoneda.obj T ⟶ F) :
    ∃ 𝒰 : Scheme.Cover.{u} fppfPrecoverage T, ∀ i, ∃ v w : 𝒰.X i ⟶ U,
      yoneda.map v ≫ a = yoneda.map (𝒰.f i) ≫ x ∧ yoneda.map w ≫ a = yoneda.map (𝒰.f i) ≫ y := by
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_grothendieckTopology
    (P := @Flat ⊓ @LocallyOfFinitePresentation)
    (fppfTopology.intersection_covering
      (Presheaf.imageSieve_mem fppfTopology a (yonedaEquiv x))
      (Presheaf.imageSieve_mem fppfTopology a (yonedaEquiv y)))
  -- A point `v` of `U` with image the restriction of `z` gives a lift of `h_T' ⟶ h_T ⟶ F`.
  have key {T' : Scheme.{u}} {f : T' ⟶ T} {z : yoneda.obj T ⟶ F} {v : T' ⟶ U}
      (hv : a.app (.op T') v = F.map f.op (yonedaEquiv z)) :
      yoneda.map v ≫ a = yoneda.map f ≫ z :=
    yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
      ((congrArg _ (yonedaEquiv_yoneda_map v)).trans (hv.trans (yonedaEquiv_naturality _ _))))
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨⟨v, hv⟩, w, hw⟩ := h𝒰 _ _ ⟨i⟩
  exact ⟨v, w, key hv, key hw⟩

/-- **Joint surjectivity descends along fppf locally surjective morphisms.** Let `f i : G i ⟶ F` be
morphisms of presheaves on schemes, each of them representable by schemes, and let `a : h_U ⟶ F` be
fppf locally surjective. If the base changes of the `f i` along `a` are jointly surjective onto `U`,
then their base changes along every morphism `g : h_T ⟶ F` are jointly surjective onto `T`. -/
theorem exists_mem_range_snd_of_isLocallySurjective {F : Scheme.{u}ᵒᵖ ⥤ Type u} {ι : Type*}
    {G : ι → Scheme.{u}ᵒᵖ ⥤ Type u} {f : ∀ i, G i ⟶ F}
    (hf : ∀ i, yoneda.relativelyRepresentable (f i)) {U : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective fppfTopology a]
    (ha : ∀ x : U, ∃ i, x ∈ Set.range ((hf i).snd a)) {T : Scheme.{u}} (g : yoneda.obj T ⟶ F)
    (x : T) : ∃ i, x ∈ Set.range ((hf i).snd g) := by
  -- Lift `g` to a morphism `v` to `U` on a member of a covering whose image contains `x`.
  obtain ⟨𝒰, h𝒰⟩ := exists_fppfCover_yoneda_map_comp_eq (a := a) g g
  obtain ⟨j, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨v, -, hv, -⟩ := h𝒰 j
  obtain ⟨i, z, hz⟩ := ha (v y)
  obtain ⟨c, -, rfl⟩ := Pullback.exists_preimage_pullback z y hz
  have h : (yoneda.map (Limits.pullback.fst ((hf i).snd a) v) ≫ (hf i).fst a) ≫ f i =
      yoneda.map (Limits.pullback.snd ((hf i).snd a) v ≫ 𝒰.f j) ≫ g := calc
    _ = yoneda.map (Limits.pullback.fst ((hf i).snd a) v ≫ (hf i).snd a) ≫ a := by
      rw [Category.assoc, (hf i).w, Functor.map_comp_assoc]
    _ = yoneda.map (Limits.pullback.snd ((hf i).snd a) v ≫ v) ≫ a := by
      rw [Limits.pullback.condition]
    _ = _ := by rw [Functor.map_comp_assoc, hv, Functor.map_comp_assoc]
  exact ⟨i, (hf i).lift _ _ h c, by rw [← Hom.comp_apply, (hf i).lift_snd, Hom.comp_apply]⟩

/-- **Finite affine refinement of fppf coverings.** Every fppf covering sieve `R` of a scheme `X`
with quasi-compact underlying space contains the members of a finite affine flat cover of `X`
whose members are locally of finite presentation. -/
theorem exists_affineCover_flat_of_mem_fppfTopology {X : Scheme.{u}} [CompactSpace X]
    {R : Sieve X} (hR : R ∈ fppfTopology X) :
    ∃ 𝒱 : AffineCover.{u} (@Flat : MorphismProperty Scheme.{u}) X, Finite 𝒱.I₀ ∧
      ∀ j, LocallyOfFinitePresentation (𝒱.f j) ∧ R (𝒱.f j) := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨Q, hQ, hle⟩ := hR
  rw [fppfPrecoverage_eq_inf] at hQ
  -- Name the two morphism properties: instance search does not unify them with `@Flat` and
  -- `@LocallyOfFinitePresentation` regarded as morphism properties.
  let P : MorphismProperty Scheme.{u} := @Flat
  let P' : MorphismProperty Scheme.{u} := @LocallyOfFinitePresentation
  obtain ⟨(𝒰 : Scheme.Cover _ _), rfl⟩ :=
    (Precoverage.mem_iff_exists_zeroHypercover (J := precoverage P)).mp hQ.1
  have h𝒰 (i : 𝒰.I₀) : P' (𝒰.f i) := hQ.2.2 (Presieve.ofArrows.mk i)
  -- The members of the cover are flat and locally of finite presentation, hence open maps, so
  -- the cover is quasi-compact and has a finite affine refinement.
  let 𝒲 : Scheme.Cover.{u} (precoverage P) X := 𝒰.ulift
  have : QuasiCompactCover 𝒲.toPreZeroHypercover := .of_isOpenMap fun i ↦ by
    have : Flat (𝒲.f i) := 𝒲.map_prop i
    have : LocallyOfFinitePresentation (𝒲.f i) := h𝒰 _
    exact (𝒲.f i).isOpenMap
  have : IsZariskiLocalAtSource P :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : IsZariskiLocalAtSource P' :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  have : MorphismProperty.RespectsLeft P @IsOpenImmersion :=
    IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
  have : MorphismProperty.RespectsLeft P' @IsOpenImmersion :=
    IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
  obtain ⟨𝒱, φ, h𝒱, hφ⟩ := QuasiCompactCover.exists_hom.{u} 𝒲
  refine ⟨𝒱, h𝒱, fun j ↦ ?_⟩
  -- Each member of the refinement factors through a member of the cover.
  have e : 𝒱.f j = φ.h₀ j ≫ 𝒲.f (φ.s₀ j) := (φ.w₀ j).symm
  rw [e]
  exact ⟨MorphismProperty.RespectsLeft.precomp (Q := @IsOpenImmersion) _ (hφ j) _ (h𝒰 _),
    R.downward_closed (hle _ _ (Presieve.ofArrows.mk (𝒰.idx (φ.s₀ j)))) _⟩

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open Limits

universe w

variable {S S' : Scheme.{u}} (p : S' ⟶ S)

/-- The base change `T ×_S S' ⟶ T` of a surjective flat morphism `p : S' ⟶ S`, locally of finite
presentation, generates a covering sieve of `T` on the big fppf site of `S`. -/
theorem generate_singleton_counit_mem_fppfTopology_over [Surjective p] [Flat p]
    [LocallyOfFinitePresentation p] (T : Over S) :
    Sieve.generate (.singleton ((Over.mapPullbackAdj p).counit.app T)) ∈
      (fppfTopology.over S) T := by
  rw [← Presieve.ofArrows_pUnit.{0}, GrothendieckTopology.mem_over_iff,
    Sieve.overEquiv_ofArrows]
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Presieve.ofArrows_pUnit, Over.mapPullbackAdj_counit_app]
  exact (pullback.fst T.hom p).singleton_mem_fppfPrecoverage

/-- A sheaf on the big fppf site of `S` satisfies the sheaf condition for the base change
`T ×_S S' ⟶ T` of a surjective flat morphism `p : S' ⟶ S`, locally of finite presentation. -/
theorem isSheafFor_singleton_counit [Surjective p] [Flat p] [LocallyOfFinitePresentation p]
    (F : Sheaf (fppfTopology.over S) (Type w)) (T : Over S) :
    Presieve.IsSheafFor F.obj (.singleton ((Over.mapPullbackAdj p).counit.app T)) :=
  ((isSheaf_iff_isSheaf_of_type _ _).1 F.property).isSheafFor _
    (p.generate_singleton_counit_mem_fppfTopology_over T)

/-- An fppf sheaf satisfies the sheaf condition for `J` if it does so after restriction along
a flat, surjective morphism locally of finite presentation. -/
theorem isSheaf_of_isSheaf_over_map_op_comp [Flat p] [Surjective p] [LocallyOfFinitePresentation p]
    (J : GrothendieckTopology Scheme.{u})
    (F : Sheaf (fppfTopology.over S) (Type w))
    (hF : Presieve.IsSheaf (J.over S') ((Over.map p).op ⋙ F.obj)) :
    Presieve.IsSheaf (J.over S) F.obj := by
  intro T R hR
  let π := (Over.mapPullbackAdj p).counit.app T
  have hπ := p.generate_singleton_counit_mem_fppfTopology_over T
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp F.property
  refine Presieve.isSheafFor_trans F.obj _ R (h _ hπ)
    (fun _ a _ ↦ (h _ ((fppfTopology.over S).pullback_stable a hπ)).isSeparatedFor) ?_
  intro V a ha
  obtain ⟨U, b, _, ⟨⟩, rfl⟩ := ha
  exact Presieve.isSheafFor_of_isSheaf_over_map_op_comp J p hF _
    ((J.over S).pullback_stable (b ≫ π) hR)
    (b.left ≫ pullback.snd T.hom p) (by rw [Category.assoc, ← Over.w b]; rfl)

end AlgebraicGeometry.Scheme.Hom
