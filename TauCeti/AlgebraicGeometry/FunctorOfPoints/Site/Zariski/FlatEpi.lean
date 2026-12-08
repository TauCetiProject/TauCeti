/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Finite
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
import Mathlib.Algebra.Category.Ring.Instances
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.RingTheory.Localization.FlatEpi
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The flat epimorphism presentation of the affine Zariski topology

Finite families of finitely presented ring epimorphisms with faithfully flat product
map generate the algebraic Zariski topology. Each principal-localization cover is such a
family. Conversely, the product condition gives a prime above each point of the base,
and `RingHom.exists_bijective_awayMap_of_flat_epi` gives a principal neighbourhood there
whose localization arrow factors through the corresponding family member.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R]

variable (R) in
/-- The precoverage of finite families of finitely presented ring epimorphisms whose product
map is faithfully flat. Faithful flatness of the finite product implies flatness of each map. -/
def flatEpiZariskiPrecoverage : Precoverage (CommAlgCat.{u} R)ᵒᵖ :=
  Precoverage.finite _ ⊓ (fppfPrecoverageAlgebraic R ⊓
    ((MorphismProperty.epimorphisms CommRingCat.{u}).inverseImage
      (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})).op.precoverage)

/-- A covering presieve for the flat epimorphism presentation is a finite algebraic fppf
covering presieve whose arrows come from ring epimorphisms. -/
theorem mem_flatEpiZariskiPrecoverage_iff {X : (CommAlgCat.{u} R)ᵒᵖ} {S : Presieve X} :
    S ∈ flatEpiZariskiPrecoverage R X ↔
      S.uncurry.Finite ∧ S ∈ fppfPrecoverageAlgebraic R X ∧
        ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ ⦃f : Y ⟶ X⦄,
          S f → Epi (CommRingCat.ofHom f.unop.hom.toRingHom) :=
  Iff.rfl

/-- A finite family covers for the flat epimorphism presentation iff its product is faithfully
flat and each arrow is a finitely presented ring epimorphism. -/
theorem ofArrows_mem_flatEpiZariskiPrecoverage_iff {ι : Type*} [_root_.Finite ι]
    {X : (CommAlgCat.{u} R)ᵒᵖ} {Y : ι → (CommAlgCat.{u} R)ᵒᵖ} (f : ∀ i, Y i ⟶ X) :
    Presieve.ofArrows Y f ∈ flatEpiZariskiPrecoverage R X ↔
      (RingHom.pi fun i ↦ (f i).unop.hom.toRingHom).FaithfullyFlat ∧
      (∀ i, (f i).unop.hom.toRingHom.FinitePresentation) ∧
      ∀ i, Epi (CommRingCat.ofHom (f i).unop.hom.toRingHom) := by
  rw [mem_flatEpiZariskiPrecoverage_iff, ofArrows_mem_fppfPrecoverageAlgebraic_iff]
  refine ⟨fun ⟨_, ⟨hff, hfp⟩, he⟩ ↦ ⟨hff, hfp, fun i ↦ he ⟨i⟩⟩,
    fun ⟨hff, hfp, he⟩ ↦ ⟨Precoverage.ofArrows_mem_finite Y f, ⟨hff, hfp⟩, ?_⟩⟩
  rintro _ _ ⟨i⟩
  exact he i

/-- A principal-localization family whose denominators generate the unit ideal covers for the
flat epimorphism presentation. -/
theorem principalLocalizationPresieve_mem_flatEpiZariskiPrecoverage
    {A : CommAlgCat.{u} R} {n : ℕ} {a : Fin n → A} (ha : Ideal.span (Set.range a) = ⊤) :
    principalLocalizationPresieve A a ∈ flatEpiZariskiPrecoverage R (op A) := by
  rw [principalLocalizationPresieve_eq_ofArrows, ofArrows_mem_flatEpiZariskiPrecoverage_iff]
  simp only [Quiver.Hom.unop_op]
  have hmap (i : Fin n) : (principalLocalizationMap A (a i)).hom.toRingHom =
      algebraMap A (Localization.Away (a i)) := principalLocalizationMap_hom_toRingHom A (a i)
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [funext hmap]
    exact RingHom.FaithfullyFlat.pi_algebraMap_localizationAway a ha
  · rw [hmap i, RingHom.finitePresentation_algebraMap]
    exact IsLocalization.Away.finitePresentation (a i)
  · rw [hmap i]
    infer_instance

/-- On a principal neighbourhood of the contraction of a prime, the localization arrow
factors through the given finitely presented flat ring epimorphism. -/
private theorem exists_comp_eq_principalLocalizationMap_of_flat_epi {A B : CommAlgCat.{u} R}
    (f : A ⟶ B) [Epi (CommRingCat.ofHom f.hom.toRingHom)]
    (hflat : f.hom.toRingHom.Flat) (hfp : f.hom.toRingHom.FinitePresentation)
    (q : PrimeSpectrum B) :
    ∃ a ∉ (q.comap f.hom.toRingHom).asIdeal,
      ∃ g : B ⟶ of R (Localization.Away a), f ≫ g = principalLocalizationMap A a := by
  have := q.isPrime
  obtain ⟨a, ha, hbij⟩ := f.hom.toRingHom.exists_bijective_awayMap_of_flat_epi hflat hfp q.asIdeal
  have hAway : IsIso (awayMap f a) := by
    apply (ConcreteCategory.isIso_iff_bijective (awayMap f a)).mpr
    rw [← awayMap_hom_toRingHom] at hbij
    exact hbij
  refine ⟨a, ha, principalLocalizationMap B (f a) ≫ inv (awayMap f a), ?_⟩
  rw [← principalLocalizationMap_comp_awayMap_assoc]
  simp

/-- A finite family of finitely presented ring epimorphisms with faithfully flat product
is refined by a principal-localization family whose denominators generate the unit ideal. -/
theorem exists_principalLocalization_refinement_of_flat_epi {A : CommAlgCat.{u} R} {n : ℕ}
    {B : Fin n → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i)
    (hff : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat)
    (hf : ∀ i, (f i).hom.toRingHom.FinitePresentation ∧
      Epi (CommRingCat.ofHom (f i).hom.toRingHom)) :
    ∃ (m : ℕ) (a : Fin m → A), Ideal.span (Set.range a) = ⊤ ∧
      ∀ j, ∃ (i : Fin n) (g : B i ⟶ of R (Localization.Away (a j))),
        f i ≫ g = principalLocalizationMap A (a j) := by
  let s : Set A := {a | ∃ (i : Fin n) (g : B i ⟶ of R (Localization.Away a)),
    f i ≫ g = principalLocalizationMap A a}
  obtain ⟨hflat, hsurj⟩ := (TauCeti.faithfullyFlat_pi_iff _).mp hff
  have hs : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle⟩ := (Ideal.span s).exists_le_maximal h
    obtain ⟨i, q, hq⟩ := hsurj ⟨p, hp.isPrime⟩
    have := (hf i).2
    obtain ⟨a, ha, g, hga⟩ :=
      exists_comp_eq_principalLocalizationMap_of_flat_epi (f i) (hflat i) (hf i).1 q
    exact ha (by rw [hq]; exact hle (Ideal.subset_span ⟨i, g, hga⟩))
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  have hrange : Set.range (fun j ↦ (e.symm j : A)) = (t : Set A) :=
    (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  exact ⟨m, fun j ↦ e.symm j, hrange ▸ ht, fun j ↦ hts (e.symm j).property⟩

/-- A sieve on an affine test object is Zariski-covering iff it contains a finite family of
finitely presented ring epimorphisms whose product is faithfully flat. -/
theorem mem_zariskiTopology_iff_exists_flat_epi {A : CommAlgCat.{u} R} {S : Sieve (op A)} :
    S ∈ zariskiTopology R (op A) ↔
      ∃ (n : ℕ) (B : Fin n → CommAlgCat.{u} R) (f : ∀ i, A ⟶ B i),
        (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat ∧
        ∀ i, (f i).hom.toRingHom.FinitePresentation ∧
          Epi (CommRingCat.ofHom (f i).hom.toRingHom) ∧ S (f i).op := by
  constructor
  · intro hS
    obtain ⟨n, a, ha, hmem⟩ := exists_away_of_mem_zariskiTopology hS
    have hc := principalLocalizationPresieve_mem_flatEpiZariskiPrecoverage ha
    rw [principalLocalizationPresieve_eq_ofArrows, ofArrows_mem_flatEpiZariskiPrecoverage_iff] at hc
    exact ⟨n, _, fun i ↦ principalLocalizationMap A (a i), hc.1,
      fun i ↦ ⟨hc.2.1 i, hc.2.2 i, hmem i⟩⟩
  · rintro ⟨n, B, f, hff, hf⟩
    obtain ⟨m, a, ha, hfac⟩ := exists_principalLocalization_refinement_of_flat_epi f hff
      (fun i ↦ ⟨(hf i).1, (hf i).2.1⟩)
    refine mem_zariskiTopology_of_away_mem a ha fun j ↦ ?_
    obtain ⟨i, g, hg⟩ := hfac j
    rw [← hg, op_comp]
    exact S.downward_closed (hf i).2.2 g.op

/-- Flat epimorphism covers and principal-localization covers generate the same topology. -/
theorem flatEpiZariskiPrecoverage_toGrothendieck (R : Type u) [CommRing R] :
    (flatEpiZariskiPrecoverage R).toGrothendieck = zariskiTopology R := by
  apply le_antisymm
  · apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro X S hS
    obtain ⟨_, hfppf, hepi⟩ := mem_flatEpiZariskiPrecoverage_iff.mp hS
    obtain ⟨hfpqc, hfp⟩ := mem_fppfPrecoverageAlgebraic_iff.mp hfppf
    obtain ⟨_, n, B, f, hmem, hff⟩ := mem_fpqcPrecoverage_iff.mp hfpqc
    exact mem_zariskiTopology_iff_exists_flat_epi.mpr
      ⟨n, B, f, hff, fun i ↦ ⟨(finitePresentation_iff _).mp (hfp (hmem i)), hepi (hmem i),
        Sieve.le_generate _ _ _ (hmem i)⟩⟩
  · rw [zariskiTopology_def]
    apply Precoverage.toGrothendieck_mono
    intro X S hS
    obtain ⟨n, a, ha, rfl⟩ := mem_zariskiPrecoverage_iff.mp hS
    exact principalLocalizationPresieve_mem_flatEpiZariskiPrecoverage ha

end TauCeti.CommAlgCat
