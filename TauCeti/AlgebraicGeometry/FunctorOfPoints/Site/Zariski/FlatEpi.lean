/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.RingTheory.Localization.FlatEpi
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The flat epimorphism description of the algebraic Zariski topology

A family of finitely presented flat ring epimorphisms covers precisely when the maps on
prime spectra are jointly surjective (`ofArrows_mem_zariskiTopology_iff_of_flat_epi`).
For finite families this amounts to faithful flatness of the map to the product.
The resulting basis is stable under base change and composition and generates the same
topology as principal localizations (`flatEpiPrecoverage_toGrothendieck`). In particular the
Zariski topology is coarser than the fppf and fpqc topologies
(`zariskiTopology_le_fppfTopologyAlgebraic`, `zariskiTopology_le_fpqcTopology`).

Since these families are fppf covering families, every Zariski cover is an algebraic fppf
cover (`zariskiTopology_le_fppfTopologyAlgebraic`), and hence an fpqc cover
(`zariskiTopology_le_fpqcTopology`).

The key refinement uses `RingHom.exists_bijective_awayMap_of_flat_epi`. Each prime lies under
a prime of some member, so on a principal neighbourhood of it that member becomes an
isomorphism. Finitely many such neighbourhoods suffice. This is the algebraic content of the
open immersion criterion of [Stacks, Tag 025G](https://stacks.math.columbia.edu/tag/025G).
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R]

variable (R) in
/-- The precoverage of finitely presented flat epimorphisms. As for
`fppfPrecoverageAlgebraic`, we allow extra arrows of the same kind alongside a finite
subfamily with faithfully flat product. -/
def flatEpiPrecoverage : Precoverage (CommAlgCat.{u} R)ᵒᵖ :=
  fppfPrecoverageAlgebraic R ⊓ (MorphismProperty.monomorphisms _).precoverage

/-- The additional condition on an algebraic fppf family is that each underlying map
be an epimorphism of commutative rings. -/
theorem mem_flatEpiPrecoverage_iff {X : (CommAlgCat.{u} R)ᵒᵖ} {S : Presieve X} :
    S ∈ flatEpiPrecoverage R X ↔ S ∈ fppfPrecoverageAlgebraic R X ∧
      ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ ⦃f : Y ⟶ X⦄, S f →
        Epi (CommRingCat.ofHom f.unop.hom.toRingHom) := by
  -- The forgetful functor preserves pushouts and is faithful, so it preserves and
  -- reflects epimorphisms.
  refine and_congr_right fun _ ↦ forall_congr' fun Y ↦ forall_congr' fun f ↦
    imp_congr_right fun _ ↦ ?_
  simpa only [forget₂_commRingCat_map, unop_epi_iff, MorphismProperty.monomorphisms.iff,
    AlgHom.toRingHom_eq_coe] using
    ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).epi_map_iff_epi f.unop).symm

/-- The finite covering families are exactly the finitely presented ring epimorphisms
with faithfully flat product. Faithful flatness of the product includes flatness of
every factor. -/
theorem ofArrows_mem_flatEpiPrecoverage_iff {ι : Type*} [_root_.Finite ι]
    {S : (CommAlgCat.{u} R)ᵒᵖ} {X : ι → (CommAlgCat.{u} R)ᵒᵖ} (f : ∀ i, X i ⟶ S) :
    Presieve.ofArrows X f ∈ flatEpiPrecoverage R S ↔
      (RingHom.pi fun i ↦ (f i).unop.hom.toRingHom).FaithfullyFlat ∧
        (∀ i, (f i).unop.hom.toRingHom.FinitePresentation) ∧
        ∀ i, Epi (CommRingCat.ofHom (f i).unop.hom.toRingHom) := by
  rw [mem_flatEpiPrecoverage_iff, ofArrows_mem_fppfPrecoverageAlgebraic_iff, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i ↦ h ⟨i⟩, fun h _ _ ⟨i⟩ ↦ h i⟩

instance : (flatEpiPrecoverage R).HasIsos := by
  unfold flatEpiPrecoverage
  infer_instance

instance : (flatEpiPrecoverage R).IsStableUnderBaseChange := by
  unfold flatEpiPrecoverage
  infer_instance

instance : (flatEpiPrecoverage R).IsStableUnderComposition := by
  unfold flatEpiPrecoverage
  infer_instance

variable (R) in
/-- Principal-localization covers are covers by finitely presented flat epimorphisms. -/
theorem zariskiPrecoverage_le_flatEpiPrecoverage :
    zariskiPrecoverage R ≤ flatEpiPrecoverage R := by
  intro X S hS
  obtain ⟨n, f, hf, rfl⟩ := mem_zariskiPrecoverage_iff.mp hS
  rw [principalLocalizationPresieve_eq_ofArrows, ofArrows_mem_flatEpiPrecoverage_iff]
  have h (i : Fin n) : (principalLocalizationMap X.unop (f i)).hom.toRingHom =
      algebraMap X.unop (Localization.Away (f i)) :=
    principalLocalizationMap_hom_toRingHom _ _
  simp only [Quiver.Hom.unop_op, h]
  exact ⟨RingHom.FaithfullyFlat.pi_algebraMap_localizationAway f hf,
    fun i ↦ RingHom.finitePresentation_algebraMap.mpr
      (IsLocalization.Away.finitePresentation (f i)),
    fun i ↦ IsLocalization.epi (Submonoid.powers (f i)) (Localization.Away (f i))⟩

variable (R) in
/-- The algebraic Zariski topology is coarser than the fppf topology. -/
theorem zariskiTopology_le_fppfTopologyAlgebraic :
    zariskiTopology R ≤ fppfTopologyAlgebraic R := by
  rw [zariskiTopology_def, fppfTopologyAlgebraic_def]
  exact Precoverage.toGrothendieck_mono fun _ _ hS ↦
    (mem_flatEpiPrecoverage_iff.mp (zariskiPrecoverage_le_flatEpiPrecoverage R _ hS)).1

variable (R) in
/-- The algebraic Zariski topology is coarser than the fpqc topology. -/
theorem zariskiTopology_le_fpqcTopology : zariskiTopology R ≤ fpqcTopology R :=
  (zariskiTopology_le_fppfTopologyAlgebraic R).trans (fppfTopologyAlgebraic_le_fpqcTopology R)

/-- A family of finitely presented flat epimorphisms that is jointly surjective on prime
spectra admits a finite principal refinement. Over each member of the refinement, one of the
original maps becomes an isomorphism. -/
theorem exists_away_of_flat_epi {ι : Type*} {A : CommAlgCat.{u} R}
    {B : ι → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i)
    (hflat : ∀ i, (f i).hom.toRingHom.Flat)
    (hfp : ∀ i, (f i).hom.toRingHom.FinitePresentation)
    (hepi : ∀ i, Epi (CommRingCat.ofHom (f i).hom.toRingHom))
    (hcov : ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i),
      q.comap (f i).hom.toRingHom = p) :
    ∃ (n : ℕ) (g : Fin n → A), Ideal.span (Set.range g) = ⊤ ∧
      ∀ j, ∃ i, IsIso (awayMap (f i) (g j)) := by
  let T := {a : A | ∃ i, IsIso (awayMap (f i) a)}
  have hT : Ideal.span T = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨i, q, hq⟩ := hcov ⟨m, hm.isPrime⟩
    obtain ⟨a, ha, hbij⟩ := (f i).hom.toRingHom.exists_bijective_awayMap_of_flat_epi
      (hflat i) (hfp i) q.asIdeal
    rw [← awayMap_hom_toRingHom] at hbij
    have hma : a ∈ m := hle (Ideal.subset_span (s := T)
      ⟨i, (ConcreteCategory.isIso_iff_bijective _).mpr hbij⟩)
    have hqm : q.asIdeal.comap (f i).hom.toRingHom = m := congrArg PrimeSpectrum.asIdeal hq
    exact ha (hqm.symm ▸ hma)
  obtain ⟨s, hs, hspan⟩ := (Ideal.span_eq_top_iff_finite T).mp hT
  refine ⟨s.card, Subtype.val ∘ s.equivFin.symm, ?_, fun j ↦ hs (s.equivFin.symm j).property⟩
  rw [EquivLike.range_comp, Subtype.range_val_subtype, Finset.setOfPred_mem]
  exact hspan

/-- A sieve covers if it contains a family of finitely presented flat epimorphisms
that is jointly surjective on prime spectra. -/
theorem mem_zariskiTopology_of_flat_epi {ι : Type*} {A : CommAlgCat.{u} R}
    {B : ι → CommAlgCat.{u} R} {S : Sieve (op A)} (f : ∀ i, A ⟶ B i)
    (hflat : ∀ i, (f i).hom.toRingHom.Flat)
    (hfp : ∀ i, (f i).hom.toRingHom.FinitePresentation)
    (hepi : ∀ i, Epi (CommRingCat.ofHom (f i).hom.toRingHom))
    (hcov : ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i),
      q.comap (f i).hom.toRingHom = p)
    (hS : ∀ i, S (f i).op) : S ∈ zariskiTopology R (op A) := by
  obtain ⟨n, g, hg, hiso⟩ := exists_away_of_flat_epi f hflat hfp hepi hcov
  refine mem_zariskiTopology_of_away_mem g hg fun j ↦ ?_
  obtain ⟨i, hi⟩ := hiso j
  rw [← Sieve.comp_mem_iff (awayMap (f i) (g j)).op, ← op_comp,
    principalLocalizationMap_comp_awayMap, op_comp]
  exact S.downward_closed (hS i) _

/-- A sieve covers in the Zariski topology iff it contains a finite family of finitely
presented ring epimorphisms whose product is faithfully flat. -/
theorem mem_zariskiTopology_iff_flat_epi {A : CommAlgCat.{u} R} {S : Sieve (op A)} :
    S ∈ zariskiTopology R (op A) ↔ ∃ (n : ℕ) (B : Fin n → CommAlgCat.{u} R) (f : ∀ i, A ⟶ B i),
      (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat ∧
      (∀ i, (f i).hom.toRingHom.FinitePresentation) ∧
      (∀ i, Epi (CommRingCat.ofHom (f i).hom.toRingHom)) ∧ ∀ i, S (f i).op := by
  constructor
  · intro h
    obtain ⟨n, g, hg, hS⟩ := exists_away_of_mem_zariskiTopology h
    have hmem := zariskiPrecoverage_le_flatEpiPrecoverage R _
      (principalLocalizationPresieve_mem_zariskiPrecoverage hg)
    rw [principalLocalizationPresieve_eq_ofArrows, ofArrows_mem_flatEpiPrecoverage_iff] at hmem
    exact ⟨n, _, fun i ↦ principalLocalizationMap A (g i), hmem.1, hmem.2.1, hmem.2.2, hS⟩
  · rintro ⟨n, B, f, hff, hfp, hepi, hS⟩
    obtain ⟨hflat, hcov⟩ := (TauCeti.faithfullyFlat_pi_iff _).mp hff
    exact mem_zariskiTopology_of_flat_epi f hflat hfp hepi hcov hS

/-- A family of finitely presented flat ring epimorphisms generates a covering sieve iff
the maps on prime spectra are jointly surjective. The family need not be finite. -/
theorem ofArrows_mem_zariskiTopology_iff_of_flat_epi {ι : Type*} {A : CommAlgCat.{u} R}
    {B : ι → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i)
    (hflat : ∀ i, (f i).hom.toRingHom.Flat)
    (hfp : ∀ i, (f i).hom.toRingHom.FinitePresentation)
    (hepi : ∀ i, Epi (CommRingCat.ofHom (f i).hom.toRingHom)) :
    Sieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ∈ zariskiTopology R (op A) ↔
      ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i), q.comap (f i).hom.toRingHom = p := by
  refine ⟨fun h p ↦ ?_, fun h ↦
    mem_zariskiTopology_of_flat_epi f hflat hfp hepi h (Sieve.ofArrows_mk _ _)⟩
  obtain ⟨n, C, g, hff, -, -, hg⟩ := mem_zariskiTopology_iff_flat_epi.mp h
  obtain ⟨j, q, rfl⟩ := ((TauCeti.faithfullyFlat_pi_iff _).mp hff).2 p
  obtain ⟨i, k, hk⟩ := Sieve.ofArrows.exists (hg j)
  have hfac : g j = f i ≫ k.unop := congr($(hk).unop)
  refine ⟨i, q.comap k.unop.hom.toRingHom, ?_⟩
  rw [hfac, Hom.toRingHom_comp, PrimeSpectrum.comap_comp_apply]

variable (R) in
/-- Finitely presented flat epimorphisms with faithfully flat product generate exactly
the algebraic Zariski topology. -/
@[simp]
theorem flatEpiPrecoverage_toGrothendieck :
    (flatEpiPrecoverage R).toGrothendieck = zariskiTopology R := by
  refine le_antisymm ?_ ((zariskiTopology_def R).trans_le
    (Precoverage.toGrothendieck_mono (zariskiPrecoverage_le_flatEpiPrecoverage R)))
  rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
  intro X S hS
  obtain ⟨hfppf, hepi⟩ := mem_flatEpiPrecoverage_iff.mp hS
  obtain ⟨hfpqc, hfp⟩ := mem_fppfPrecoverageAlgebraic_iff.mp hfppf
  obtain ⟨-, n, B, f, hf, hff⟩ := mem_fpqcPrecoverage_iff.mp hfpqc
  exact mem_zariskiTopology_iff_flat_epi.mpr ⟨n, B, f, hff,
    fun i ↦ (finitePresentation_iff _).mp (hfp (hf i)), fun i ↦ hepi (hf i),
    fun i ↦ Sieve.le_generate S _ _ (hf i)⟩

/-! ### Comparison with the fppf and fpqc topologies -/

variable (R) in
/-- **Every Zariski cover is an fppf cover.** Principal localizations are flat and of finite
presentation, so the finitely presented flat epimorphisms generating the Zariski topology are
in particular algebraic fppf covering families. -/
theorem zariskiTopology_le_fppfTopologyAlgebraic :
    zariskiTopology R ≤ fppfTopologyAlgebraic R := by
  rw [← flatEpiPrecoverage_toGrothendieck, fppfTopologyAlgebraic_def]
  exact Precoverage.toGrothendieck_mono fun _ _ hS ↦ (mem_flatEpiPrecoverage_iff.mp hS).1

variable (R) in
/-- **Every Zariski cover is an fpqc cover.** -/
theorem zariskiTopology_le_fpqcTopology : zariskiTopology R ≤ fpqcTopology R :=
  (zariskiTopology_le_fppfTopologyAlgebraic R).trans (fppfTopologyAlgebraic_le_fpqcTopology R)

end TauCeti.CommAlgCat
