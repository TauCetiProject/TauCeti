/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Henselian
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.RingTheory.Henselian.QuasiFinite

/-!
# The finite part over a Henselian local base

Let `A` be a Henselian local ring and `f : X ⟶ Spec A` locally of finite type. A point of the
closed fibre at which `f` is quasi-finite has an affine open neighbourhood which is finite over `A`.
If `f` is also separated and its closed fibre is finite, then `X` has an open and closed subscheme
which is finite over `A` and contains the closed fibre. Its complement therefore has empty closed
fibre. Away from the closed fibre, `f` need not be quasi-finite.

## Main results

* `AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt.exists_isOpenImmersion_isFinite_of_henselianLocalRing`
  is the finite affine open neighbourhood of a point of the closed fibre at which `f` is
  quasi-finite.
* `AlgebraicGeometry.Scheme.Hom.exists_isClopen_isFinite_of_henselianLocalRing`: the open and closed
  subscheme, for `f` separated and locally of finite type with finite closed fibre.

## References

* A. Grothendieck, *EGA IV₄*, Théorème 18.5.11.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A : CommRingCat.{u}} [HenselianLocalRing A] {X : Scheme.{u}}

/-- Let `A` be a Henselian local ring and `f : X ⟶ Spec A` locally of finite type. A point of the
closed fibre at which `f` is quasi-finite has an affine open neighbourhood which is finite
over `A`. -/
theorem QuasiFiniteAt.exists_isOpenImmersion_isFinite_of_henselianLocalRing {f : X ⟶ Spec A}
    [LocallyOfFiniteType f] {x : X} (hqf : f.QuasiFiniteAt x) (hx : f x = closedPoint A) :
    ∃ (C : CommRingCat.{u}) (g : Spec C ⟶ X), IsOpenImmersion g ∧ IsFinite (g ≫ f) ∧
      x ∈ Set.range g := by
  obtain ⟨B, j, _, y, φ, hφ, rfl, hft⟩ := f.exists_isOpenImmersion_finiteType x
  rw [← quasiFiniteAt_comp_iff_of_isOpenImmersion, ← hφ] at hqf
  rw [← Scheme.Hom.comp_apply, ← hφ, Spec.map_apply] at hx
  algebraize [φ.hom]
  have : y.asIdeal.IsPrime := y.isPrime
  have : Algebra.QuasiFiniteAt A y.asIdeal := (quasiFiniteAt_spec_iff y).mp hqf
  have hy : y.asIdeal.comap φ.hom = maximalIdeal A := by
    refine (PrimeSpectrum.comap_asIdeal φ.hom y).symm.trans ?_
    rw [hx, closedPoint]
  have : y.asIdeal.LiesOver (maximalIdeal A) := ⟨hy.symm⟩
  obtain ⟨e, -, hey, hfin⟩ :=
    y.asIdeal.exists_isIdempotentElem_notMem_finite_away (A := A)
  refine ⟨.of (Localization.Away e),
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away e))) ≫ j, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr hfin
  · obtain ⟨z, hz⟩ :
        ∃ z, Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away e))) z = y := by
      simp only [Spec.map_apply, CommRingCat.hom_ofHom]
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away e) e).ge
        ((PrimeSpectrum.mem_basicOpen e y).mpr hey)
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩

/-- **The finite part over a Henselian local base.** Let `A` be a Henselian local ring and
`f : X ⟶ Spec A` separated and locally of finite type, with finite closed fibre. Then there is an
open and closed subscheme of `X` which is finite over `A` and contains the closed fibre. -/
theorem exists_isClopen_isFinite_of_henselianLocalRing (f : X ⟶ Spec A) [IsSeparated f]
    [LocallyOfFiniteType f] (hf : (f ⁻¹' {closedPoint A}).Finite) :
    ∃ U : X.Opens, IsClopen (U : Set X) ∧ IsFinite (U.ι ≫ f) ∧ f ⁻¹' {closedPoint A} ⊆ U := by
  have hqf {x : X} (hx : f x = closedPoint A) : f.QuasiFiniteAt x := by
    have := (f.isFinite_fiberToSpecResidueField_iff_finite_preimage_singleton (f x)).mpr (hx ▸ hf)
    exact quasiFiniteAt_of_isFinite_fiberToSpecResidueField
  have := hf.to_subtype
  choose C g hg hfin hmem using fun x : f ⁻¹' {closedPoint A} ↦
    (hqf x.property).exists_isOpenImmersion_isFinite_of_henselianLocalRing x.property
  let U : X.Opens := ⨆ x, (g x).opensRange
  have hclosed : IsClosed (U : Set X) := by
    rw [TopologicalSpace.Opens.coe_iSup]
    refine isClosed_iUnion_of_finite fun x ↦ ?_
    have : IsProper (g x) := .of_comp (g x) f
    exact (g x).isClosedMap.isClosed_range
  refine ⟨U, ⟨hclosed, U.isOpen⟩, ?_,
    fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hmem _⟩⟩
  -- `U` is covered by the finitely many `(g x).opensRange`, each of them finite over `A`.
  let 𝒰 := Scheme.Opens.iSupOpenCover fun x ↦ (g x).opensRange
  have h𝒰 (x : f ⁻¹' {closedPoint A}) : IsFinite (𝒰.f x ≫ U.ι ≫ f) := by
    have := hfin x
    have : IsFinite ((g x).isoOpensRange.inv ≫ g x ≫ f) := inferInstance
    have h : 𝒰.f x ≫ U.ι ≫ f = (g x).isoOpensRange.inv ≫ g x ≫ f := by
      simp [𝒰, U, Scheme.Opens.iSupOpenCover]
    rw [h]
    exact this
  have : IsFinite (Sigma.desc 𝒰.f ≫ U.ι ≫ f) := by
    have h : Sigma.desc 𝒰.f ≫ U.ι ≫ f = Sigma.desc fun x ↦ 𝒰.f x ≫ U.ι ≫ f :=
      Sigma.hom_ext _ _ fun x ↦ by simp
    have : Finite 𝒰.I₀ := inferInstanceAs (Finite (f ⁻¹' {closedPoint A}))
    rw [h]
    exact TauCeti.IsFinite.sigmaDesc h𝒰
  exact .of_surjective_of_isIntegralHom_comp (Sigma.desc 𝒰.f) (U.ι ≫ f)

end AlgebraicGeometry.Scheme.Hom
