/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Neron.MappingProperty
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Localization.DimensionOne
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Descent.Extension
import TauCeti.AlgebraicGeometry.Descent.Morphism

/-!
# Descent of the Néron mapping property

For a separated target the Néron mapping property descends along a faithfully flat
quasi-compact base change. The generic inclusion need only be quasi-compact and
schematically dominant. Flatness of each test scheme preserves schematic density,
so the local extension descends by `Scheme.Hom.existsUnique_extension_of_flat_surjective`.

In particular one can check the mapping property of the smooth locus of a curve model
after passing to the completion of a discrete valuation ring. The smooth locus is taken
*after* base change in the hypothesis, as required to work with the completed model.
For the maximal-ideal completion, import `TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing`
and `TauCeti.RingTheory.AdicCompletion.Flat.Basic` for the DVR and faithful flatness instances.

## References

* Q. Liu and J. Tong, *Néron models of algebraic curves*, Proposition 2.4(1)
  and Remark 4.5.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Neron

universe u

variable {η S η' S' : Scheme.{u}} {j : η ⟶ S} {g : S' ⟶ S} {j' : η' ⟶ S'} {g' : η' ⟶ η}
  [QuasiCompact j] [IsSchemeTheoreticallyDominant j] [Flat g] [Surjective g] [QuasiCompact g]

/-- Descent for any base-change stable class of flat tests, including étale tests.
No smoothness of the cover or of the separated target is required. -/
theorem MappingProperty.of_fpqc {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hP : P ≤ @Flat) (sq : IsPullback j' g' g j) {X : Over S} [IsSeparated X.hom]
    (h : MappingProperty P j' ((Over.pullback g).obj X)) : MappingProperty P j X := by
  refine mappingProperty_iff_existsUnique_hom.mpr ?_
  intro Y f hf v hv
  have : Flat f := hP _ hf
  let p := pullback.fst f g
  have : EffectiveEpi p :=
    Scheme.effectiveEpi_of_isPullback_of_flat (IsPullback.of_hasPullback f g)
  let Z := Over.mk (pullback.snd f g)
  have bij := (sq.bijective_over_pullback_map_iff X Z).mp (h.bijective Z (P.pullback_snd f g hf))
  -- Rewrite the covered test object before forming its generic fibre.
  have bij' : Function.Bijective ((Over.pullback j).map : (Over.mk (p ≫ f) ⟶ X) → _) := by
    rw [pullback.condition]
    exact bij
  have ext := (Over.bijective_pullback_map_iff_existsUnique_hom j (Over.mk (p ≫ f)) X).mp bij'
  obtain ⟨q, cover⟩ : ∃ q, IsPullback (pullback.fst (p ≫ f) j) q p (pullback.fst f j) :=
    ⟨_, (IsPullback.of_hasPullback (p ≫ f) j).of_bot' (IsPullback.of_hasPullback f j)⟩
  have over : (q ≫ v) ≫ X.hom = pullback.fst (p ≫ f) j ≫ p ≫ f := by
    rw [Category.assoc, hv, ← Category.assoc, ← cover.w, Category.assoc]
  obtain ⟨w, ⟨hw, he⟩, -⟩ := ext (q ≫ v) over
  exact Scheme.Hom.existsUnique_extension_of_flat_surjective _ cover w hw he

/-- The Néron mapping property of a separated scheme descends along an fpqc cover
of the base, with the generic scheme changed by the same cartesian square. -/
theorem NeronMappingProperty.of_fpqc (sq : IsPullback j' g' g j) {X : Over S}
    [IsSeparated X.hom] (h : NeronMappingProperty j' ((Over.pullback g).obj X)) :
    NeronMappingProperty j X :=
  MappingProperty.of_fpqc (P := @Smooth) (fun _ _ _ _ ↦ inferInstance) sq h

variable {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]

/-- For any base-change stable class of flat tests, the mapping property of the smooth
locus descends along an fpqc cover. Only the smooth locus needs to be separated. -/
theorem MappingProperty.smoothLocus_of_fpqc (hP : P ≤ @Flat) (sq : IsPullback j' g' g j)
    {Y Y' : Scheme.{u}} {f : Y ⟶ S} {f' : Y' ⟶ S'} {p : Y' ⟶ Y} (model : IsPullback p f' f g)
    [LocallyOfFinitePresentation f] [IsSeparated (f.smoothLocus.ι ≫ f)]
    [LocallyOfFinitePresentation f']
    (h : MappingProperty P j' (Over.mk (f'.smoothLocus.ι ≫ f'))) :
    MappingProperty P j (Over.mk (f.smoothLocus.ι ≫ f)) := by
  rw [← Scheme.Hom.preimage_smoothLocus_eq_of_isPullback_of_flat model] at h
  have cart := (isPullback_morphismRestrict p f.smoothLocus).paste_vert model
  have : IsSeparated (Over.mk (f.smoothLocus.ι ≫ f)).hom := by dsimp; infer_instance
  exact MappingProperty.of_fpqc hP sq (h.of_iso (Over.isoMk cart.isoPullback
    cart.isoPullback_hom_snd))

open scoped nonZeroDivisors

/-- Descent from a faithfully flat local domain of dimension at most one, for example the completion
of a discrete valuation ring. The mapping property upstairs is tested over the actual
fraction field of the new base. No choice of a map between fraction fields is required. -/
theorem MappingProperty.smoothLocus_of_faithfullyFlat (hP : P ≤ @Flat)
    {R B : Type u} [CommRing R] [CommRing B] [IsDomain B] [IsLocalRing B]
    [Algebra R B] [Module.FaithfullyFlat R B] (hdim : ringKrullDim B ≤ 1)
    (K L : Type u) [CommRing K] [CommRing L] [Algebra R K] [Algebra B L]
    [IsFractionRing R K] [IsFractionRing B L]
    {Y Y' : Scheme.{u}} {f : Y ⟶ Spec (.of R)} {f' : Y' ⟶ Spec (.of B)} {p : Y' ⟶ Y}
    (model : IsPullback p f' f (Spec.algebraMap R B))
    [LocallyOfFinitePresentation f] [IsSeparated (f.smoothLocus.ι ≫ f)]
    [LocallyOfFinitePresentation f']
    (h : MappingProperty P (Spec.algebraMap B L) (Over.mk (f'.smoothLocus.ι ≫ f'))) :
    MappingProperty P (Spec.algebraMap R K) (Over.mk (f.smoothLocus.ι ≫ f)) := by
  have inj := FaithfulSMul.algebraMap_injective R B
  have : IsDomain R := Function.Injective.isDomain (algebraMap R B) inj
  by_cases hR : IsField R
  · have : IsIso (Spec.algebraMap R K) := isIso_SpecMap_iff.mpr
      ⟨IsFractionRing.injective R K, IsFractionRing.surjective_iff_isField.mpr hR⟩
    exact MappingProperty.of_isIso _
  have : IsSchemeTheoreticallyDominant (Spec.algebraMap R K) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (IsFractionRing.injective R K)
  obtain ⟨r, hr, hu⟩ := Ring.exists_not_isUnit_of_not_isField hR
  have loc : IsLocalization (R⁰.map (algebraMap R B)) L := by
    refine (Submonoid.isLocalization_iff_isFractionRing_of_ringKrullDim_le_one _ hdim
      (map_le_nonZeroDivisors_of_injective _ inj le_rfl) ?_ L).mpr inferInstance
    exact ⟨_, ⟨r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩,
      fun hunit ↦ hu ((isUnit_map_iff (algebraMap R B) r).mp hunit)⟩
  have push := CommRingCat.isPushout_of_isLocalization (algebraMap R B)
    (IsFractionRing.map inj : K →+* L) (IsLocalization.map_comp ..) R⁰
  exact MappingProperty.smoothLocus_of_fpqc hP
    (isPullback_SpecMap_of_isPushout _ _ _ _ push) model h

end TauCeti.AlgebraicGeometry.Neron
