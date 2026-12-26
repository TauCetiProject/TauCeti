/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology

import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Detection

/-!
# Local effacement on the big fppf site

Every positive-degree fppf cohomology class of an `S`-scheme `T` with quasi-compact underlying
scheme vanishes after restriction along a single flat, surjective, locally finitely presented
morphism `W ⟶ T` with `W` affine
(`AlgebraicGeometry.Scheme.fppfCohomology.exists_isAffine_restrict_eq_zero`). A covering sieve
kills the class by local vanishing; it contains an fppf cover of `T`, whose members are open maps,
so finitely many affine opens of its members already cover `T`. The disjoint union `W` of these
spectra is affine, and restriction to the members of a disjoint union detects zero cohomology
classes, since every fppf sheaf takes a disjoint union to the product of its sections on the
members (`AlgebraicGeometry.Scheme.isLimitSectionsSigmaOver`). This follows the small étale case,
`CategoryTheory.Sheaf.exists_affine_surjective_etale_restriction_eq_zero` and
`AlgebraicGeometry.Scheme.Etale.isLimitSectionsDisjointCover`.

This is the local step in the computation of the fppf cohomology of quasi-coherent modules on
affine schemes, which then reduces to the Čech complex of a single faithfully flat cover.

## Main declarations

* `AlgebraicGeometry.Scheme.exists_affineCover_flat_of_mem_fppfTopology`: an fppf covering sieve
  of a quasi-compact scheme contains a finite affine flat cover by morphisms locally of finite
  presentation.
* `AlgebraicGeometry.Scheme.isLimitSectionsSigmaOver`: the sections of an fppf sheaf over a
  disjoint union of `S`-schemes are the product of its sections over the members.
* `AlgebraicGeometry.Scheme.fppfCohomology.exists_isAffine_restrict_eq_zero`: a positive-degree
  class is killed by one flat, surjective, locally finitely presented map with affine source.

## References

* The Stacks Project, Proposition 35.9.3 (tag 03DW), whose proof uses this reduction to standard
  fppf coverings of affine schemes, and Section 21.10 (tag 03AV), *Čech cohomology and
  cohomology*.
-/

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-! ### Disjoint unions -/

section Sigma

variable {S : Scheme.{u}} {ι : Type*} [Small.{u} ι] (V : ι → Over S)

/-- The disjoint union, over `S`, of a family of `S`-schemes: the coproduct `∐ (V i).left` of the
underlying schemes, with the structure morphism induced by those of the `V i`. -/
abbrev sigmaOver : Over S :=
  Over.mk (Sigma.desc fun i ↦ (V i).hom)

/-- The inclusion of a member of a family of `S`-schemes into its disjoint union. -/
abbrev sigmaOverι (i : ι) : V i ⟶ sigmaOver V :=
  Over.homMk (Sigma.ι (fun i ↦ (V i).left) i)

/-- **Sections on a disjoint union.** Restriction to the members of a disjoint union of
`S`-schemes exhibits the sections of an fppf sheaf as a product. -/
def isLimitSectionsSigmaOver {A : Type*} [Category* A] (G : Sheaf (fppfTopology.over S) A) :
    IsLimit (Fan.mk (G.obj.obj (op (sigmaOver V))) fun i ↦ G.obj.map (sigmaOverι V i).op) := by
  have hf : Sieve.ofArrows V (sigmaOverι V) ∈ (fppfTopology.over S) (sigmaOver V) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact zariskiTopology_le_fppfTopology _
      (sigmaOpenCover fun i ↦ (V i).left).mem_grothendieckTopology
  have compat {B : A} (s : ∀ i, B ⟶ G.obj.obj (op (V i))) {W : Over S} {i j : ι}
      (a : W ⟶ V i) (b : W ⟶ V j) (e : a ≫ sigmaOverι V i = b ≫ sigmaOverι V j) :
      s i ≫ G.obj.map a.op = s j ≫ G.obj.map b.op := by
    have e' : a.left ≫ Sigma.ι (fun i ↦ (V i).left) i = b.left ≫ Sigma.ι (fun i ↦ (V i).left) j :=
      by simpa only [Over.comp_left, Over.homMk_left] using congrArg CommaMorphism.left e
    by_cases hij : i = j
    · subst j
      rw [Over.OverMorphism.ext ((cancel_mono _).mp e')]
    · have : IsEmpty W.left := isEmpty_of_commSq_sigmaι_of_ne ⟨e'⟩ hij
      refine (G.isTerminalOfBotCover W ?_).hom_ext _ _
      rw [GrothendieckTopology.mem_over_iff, OrderIso.map_bot]
      exact zariskiTopology_le_fppfTopology _ (bot_mem_grothendieckTopology _)
  refine Fan.IsLimit.mk _
    (fun s ↦ G.property.amalgamateOfArrows _ hf s.proj fun {_ _ _} a b e ↦ compat s.proj a b e)
    (fun s i ↦ G.property.amalgamateOfArrows_map _ hf s.proj _ i) (fun s m hm ↦ ?_)
  exact G.property.hom_ext_ofArrows _ hf fun i ↦
    (hm i).trans (G.property.amalgamateOfArrows_map _ hf s.proj _ i).symm

end Sigma

/-! ### Effacement -/

section Effacement

variable {S : Scheme.{u}}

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

/-- **Fppf-local effacement on a single affine cover.** Every positive-degree fppf cohomology
class of an `S`-scheme `T` with quasi-compact underlying scheme vanishes after restriction along a
single flat, surjective, locally finitely presented morphism `W ⟶ T` with `W` affine. -/
theorem fppfCohomology.exists_isAffine_restrict_eq_zero
    (G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) {T : Over S} [CompactSpace T.left]
    {n : ℕ} (x : fppfCohomology G T (n + 1)) :
    ∃ (W : Over S) (f : W ⟶ T), IsAffine W.left ∧ Flat f.left ∧ Surjective f.left ∧
      LocallyOfFinitePresentation f.left ∧ fppfCohomology.restrict G f (n + 1) x = 0 := by
  -- A covering sieve kills `x`; take a finite affine fppf cover of `T.left` inside it, and let
  -- `W` be the disjoint union of its members.
  obtain ⟨R, hR, hx⟩ := exists_mem_ext_uliftFreeYonedaSheaf_restrict_eq_zero x
  obtain ⟨𝒱, h𝒱, h𝒱R⟩ := exists_affineCover_flat_of_mem_fppfTopology
    ((GrothendieckTopology.mem_over_iff _ R).mp hR)
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  let V (j : 𝒱.I₀) : Over S := Over.mk (𝒱.f j ≫ T.hom)
  let f : sigmaOver V ⟶ T := Over.homMk (Sigma.desc 𝒱.f)
    (Sigma.hom_ext _ _ fun j ↦ by simp [V])
  have hf (j : 𝒱.I₀) : sigmaOverι V j ≫ f = Over.homMk (𝒱.f j) :=
    Over.OverMorphism.ext (by simp [f])
  refine ⟨sigmaOver V, f, ?_, IsZariskiLocalAtSource.sigmaDesc 𝒱.map_prop,
    Surjective.sigmaDesc_of_union_range_eq_univ
      (Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.2 ⟨𝒱.idx t, 𝒱.covers t⟩),
    IsZariskiLocalAtSource.sigmaDesc fun j ↦ (h𝒱R j).1, ?_⟩
  · have : Finite 𝒱.I₀ := h𝒱
    exact inferInstanceAs (IsAffine (∐ fun j ↦ Spec (𝒱.X j)))
  · refine ext_uliftFreeYonedaSheaf_eq_zero_of_isLimit_restrictions (sigmaOverι V)
      (isLimitSectionsSigmaOver V) _ fun j ↦ ?_
    rw [fppfCohomology.restrict_apply, Abelian.Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, hf j]
    exact hx _ ((Sieve.overEquiv_iff R (𝒱.f j)).mp (h𝒱R j).2)

end Effacement

end AlgebraicGeometry.Scheme
