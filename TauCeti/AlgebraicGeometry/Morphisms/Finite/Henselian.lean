/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Henselian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import TauCeti.RingTheory.Henselian.QuasiFinite

/-!
# The finite part over a Henselian local base

Let `A` be a Henselian local ring and `f : X ⟶ Spec A` separated, locally of finite type and
locally quasi-finite, with finite closed fibre. Then `X` has an open and closed subscheme which is
finite over `A` and contains the closed fibre. Its complement therefore has empty closed fibre.

## Main results

* `TauCeti.AlgebraicGeometry.exists_isClopen_isFinite_of_henselianLocalRing`

## References

* A. Grothendieck, *EGA IV₄*, Théorème 18.5.11.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

variable {A : CommRingCat.{u}} [HenselianLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec A)
  [IsSeparated f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]

omit [IsSeparated f] in
/-- A point of the closed fibre has an affine open neighbourhood which is finite over `A`. -/
private lemma exists_isOpenImmersion_isFinite {x : X} (hx : f x = closedPoint A) :
    ∃ (C : CommRingCat.{u}) (g : Spec C ⟶ X), IsOpenImmersion g ∧ IsFinite (g ≫ f) ∧
      x ∈ Set.range g := by
  obtain ⟨B, j, _, ⟨y, rfl⟩, -⟩ := X.exists_affine_mem_range_and_range_subset
    (x := x) (U := ⊤) trivial
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
  have hft : φ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hφ]
    infer_instance
  have hqf : φ.hom.QuasiFinite := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite), hφ]
    infer_instance
  algebraize [φ.hom]
  have hy : Spec.map φ y = closedPoint A := by
    rw [hφ]
    exact hx
  have : y.asIdeal.LiesOver (maximalIdeal A) := ⟨(congrArg PrimeSpectrum.asIdeal hy).symm⟩
  have : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨e, -, hey, hfin⟩ :=
    HenselianLocalRing.exists_isIdempotentElem_notMem_finite_away (A := A) y.asIdeal
  refine ⟨.of (Localization.Away e),
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away e))) ≫ j, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr hfin
  · obtain ⟨z, hz⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away e))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away e) e]
      exact hey
    exact ⟨z, (Scheme.Hom.comp_apply _ _ _).trans (congrArg j hz)⟩

/-- **The finite part over a Henselian local base.** Let `A` be a Henselian local ring and
`f : X ⟶ Spec A` separated, locally of finite type and locally quasi-finite, with finite closed
fibre. Then there is an open and closed subscheme of `X` which is finite over `A` and contains the
closed fibre. -/
theorem exists_isClopen_isFinite_of_henselianLocalRing (hf : (f ⁻¹' {closedPoint A}).Finite) :
    ∃ U : X.Opens, IsClopen (U : Set X) ∧ IsFinite (U.ι ≫ f) ∧ f ⁻¹' {closedPoint A} ⊆ U := by
  have := hf.to_subtype
  choose C g hg hfin hmem using fun x : f ⁻¹' {closedPoint A} ↦
    exists_isOpenImmersion_isFinite f x.property
  let U : X.Opens := ⨆ x, (g x).opensRange
  have hclosed : IsClosed (U : Set X) := by
    rw [TopologicalSpace.Opens.coe_iSup]
    refine isClosed_iUnion_of_finite fun x ↦ ?_
    have : IsProper (g x) := .of_comp (g x) f
    exact (g x).isClosedMap.isClosed_range
  have hle (x : f ⁻¹' {closedPoint A}) : Set.range (g x) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun x ↦ (g x).opensRange) x
  refine ⟨U, ⟨hclosed, U.isOpen⟩, ?_,
    fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hmem _⟩⟩
  let h : (∐ fun x ↦ Spec (C x)) ⟶ U :=
    Sigma.desc fun x ↦ IsOpenImmersion.lift U.ι (g x) (hle x)
  have hh : h ≫ U.ι ≫ f = Sigma.desc fun x ↦ g x ≫ f :=
    Sigma.hom_ext _ _ fun x ↦ by simp [h]
  have : Surjective h := ⟨fun u ↦ by
    obtain ⟨x, z, hz⟩ := TopologicalSpace.Opens.mem_iSup.mp u.property
    refine ⟨Sigma.ι (fun x ↦ Spec (C x)) x z, U.ι.isOpenEmbedding.injective ?_⟩
    simp only [h, ← Scheme.Hom.comp_apply, Category.assoc, Sigma.ι_comp_desc_assoc,
      IsOpenImmersion.lift_fac, hz]
    rfl⟩
  have : IsFinite (Sigma.desc fun x ↦ g x ≫ f) := IsFinite.sigmaDesc hfin
  have : UniversallyClosed (h ≫ U.ι ≫ f) := hh ▸ inferInstance
  have : UniversallyClosed (U.ι ≫ f) := .of_comp_surjective h _
  have : IsProper (U.ι ≫ f) := { }
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end TauCeti.AlgebraicGeometry
