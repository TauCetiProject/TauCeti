/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Chart
public import TauCeti.AlgebraicGeometry.Gluing.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Gluing.Pushout

/-!
# Gluing the two hyperelliptic charts

We glue the spectra of the two quadratic algebras along the principal opens
identified by `Model.chartOverlapEquiv`. The resulting `Model.gluedScheme` is flat,
separated and of finite type over the coefficient ring. This describes the gluing
independently of a comparison with weighted Proj.

The construction follows `TauCeti.AlgebraicGeometry.projectiveLineNormalization`
and its separatedness argument. Here the affine rings come directly from the
equation, so the gluing also applies to singular models and arbitrary base rings.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace TauCeti.HyperellipticCurve.Model

universe u

variable {R : Type u} [CommRing R] {g : ℕ} (W : Model R g)

/-- Restriction from the chart at infinity, expressed in the first chart's coordinates. -/
def infinityRestriction : W.infinityChart.ChartRing →ₐ[R] W.ChartOverlap :=
  W.chartOverlapEquiv.toAlgHom.comp
    (Algebra.algHom R W.infinityChart.ChartRing W.infinityChart.ChartOverlap)

theorem infinityRestriction_apply (a : W.infinityChart.ChartRing) :
    W.infinityRestriction a = W.chartOverlapEquiv
      (algebraMap W.infinityChart.ChartRing W.infinityChart.ChartOverlap a) := (rfl)

@[simp]
theorem infinityRestriction_chartX :
    W.infinityRestriction W.infinityChart.chartX = W.overlapInvX := by
  rw [infinityRestriction_apply]
  exact W.chartOverlapEquiv_overlapX

@[simp]
theorem infinityRestriction_chartY :
    W.infinityRestriction W.infinityChart.chartY = W.overlapInvX ^ (g + 1) * W.overlapY := by
  rw [infinityRestriction_apply]
  exact W.chartOverlapEquiv_overlapY

/-- Both charts see the overlap as the complement of the zero fibre. -/
theorem isLocalization_away_infinityRestriction :
    letI := W.infinityRestriction.toRingHom.toAlgebra
    IsLocalization.Away W.infinityChart.chartX W.ChartOverlap :=
  (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers W.infinityChart.chartX)
    W.chartOverlapEquiv.toRingEquiv).mp inferInstance

instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom W.infinityRestriction.toRingHom)) := by
  let := W.infinityRestriction.toRingHom.toAlgebra
  have := W.isLocalization_away_infinityRestriction
  exact IsOpenImmersion.of_isLocalization (S := W.ChartOverlap) W.infinityChart.chartX

/-- The scheme obtained by gluing the affine chart and the chart at infinity
along the weighted change of coordinates. -/
def gluedScheme : Scheme.{u} :=
  pushout (Spec.map (CommRingCat.ofHom (algebraMap W.ChartRing W.ChartOverlap)))
    (Spec.map (CommRingCat.ofHom W.infinityRestriction.toRingHom))

/-- Inclusion of the affine chart `z = 1`. -/
def ιAffine : Spec (.of W.ChartRing) ⟶ W.gluedScheme :=
  pushout.inl _ _

/-- Inclusion of the chart `x = 1` containing the fibre at infinity. -/
def ιInfinity : Spec (.of W.infinityChart.ChartRing) ⟶ W.gluedScheme :=
  pushout.inr _ _

instance : IsOpenImmersion W.ιAffine := by
  exact inferInstanceAs (IsOpenImmersion (pushout.inl _ _))

instance : IsOpenImmersion W.ιInfinity := by
  exact inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

/-- Maps out of the glued scheme amount to maps on the two charts agreeing on the overlap. -/
theorem isPushout_gluedScheme :
    IsPushout (Spec.map (CommRingCat.ofHom (algebraMap W.ChartRing W.ChartOverlap)))
      (Spec.map (CommRingCat.ofHom W.infinityRestriction.toRingHom)) W.ιAffine W.ιInfinity :=
  IsPushout.of_hasPushout _ _

/-- The intersection of the two chart opens is the prescribed principal open. -/
theorem isPullback_gluedScheme :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap W.ChartRing W.ChartOverlap)))
      (Spec.map (CommRingCat.ofHom W.infinityRestriction.toRingHom)) W.ιAffine W.ιInfinity :=
  Scheme.isPullback_pushout_of_isOpenImmersion _ _

/-- The two charts cover the glued scheme. -/
theorem range_ιAffine_union_range_ιInfinity :
    Set.range W.ιAffine ∪ Set.range W.ιInfinity = Set.univ :=
  Scheme.range_pushout_inl_union_range_pushout_inr _ _

instance : CompactSpace W.gluedScheme := by
  unfold gluedScheme
  infer_instance

private theorem chart_condition :
    Spec.map (CommRingCat.ofHom (algebraMap W.ChartRing W.ChartOverlap)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R W.ChartRing)) =
      Spec.map (CommRingCat.ofHom W.infinityRestriction.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R W.infinityChart.ChartRing)) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap, ← IsScalarTower.algebraMap_eq R W.ChartRing W.ChartOverlap]

/-- The structure morphism obtained by gluing the two affine structure maps. -/
@[no_expose]
instance : W.gluedScheme.Over (Spec (.of R)) where
  hom := pushout.desc _ _ W.chart_condition

@[reassoc (attr := simp)]
theorem ιAffine_over :
    W.ιAffine ≫ (W.gluedScheme ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R W.ChartRing)) :=
  pushout.inl_desc _ _ W.chart_condition

@[reassoc (attr := simp)]
theorem ιInfinity_over :
    W.ιInfinity ≫ (W.gluedScheme ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R W.infinityChart.ChartRing)) :=
  pushout.inr_desc _ _ W.chart_condition

private theorem flat_chart :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap R W.ChartRing))) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans R R[X] W.ChartRing))

/-- The family is flat over its base, including at singular fibres. -/
instance : Flat (W.gluedScheme ↘ Spec (.of R)) := by
  let : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  exact IsZariskiLocalAtSource.pushout_desc _ _ _ _ W.chart_condition
    W.flat_chart W.infinityChart.flat_chart

private theorem locallyOfFiniteType_chart :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R W.ChartRing))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr
    (Algebra.FiniteType.trans (S := R[X]) inferInstance inferInstance))

instance : LocallyOfFiniteType (W.gluedScheme ↘ Spec (.of R)) := by
  have := W.locallyOfFiniteType_chart
  have := W.infinityChart.locallyOfFiniteType_chart
  exact LocallyOfFiniteType.pushout_desc _ _ _ _ W.chart_condition

instance : QuasiCompact (W.gluedScheme ↘ Spec (.of R)) :=
  QuasiCompact.pushout_desc _ _ _ _ W.chart_condition

/-- Every function on the overlap is a product of a function on the affine chart
and a power of the base coordinate on the chart at infinity. -/
private theorem lift_surjective :
    Function.Surjective (Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom R W.ChartRing W.ChartOverlap) W.infinityRestriction
      fun _ _ ↦ .all _ _) := by
  intro z
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj W.chartX z
  refine ⟨.tmul R a (W.infinityChart.chartX ^ n), ?_⟩
  rw [Algebra.TensorProduct.lift_tmul, map_pow, infinityRestriction_chartX,
    Algebra.algHom_apply, ← ha, mul_assoc, ← mul_pow, ← overlapX,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- The glued scheme is separated over the base, hence also absolutely separated. -/
instance : W.gluedScheme.IsSeparated := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (IsScalarTower.toAlgHom R W.ChartRing W.ChartOverlap).toRingHom)) :=
    IsOpenImmersion.of_isLocalization W.chartX
  have : IsSeparated (W.gluedScheme ↘ Spec (.of R)) :=
    IsSeparated.pushout_desc_specMap _ _ W.lift_surjective W.chart_condition
  exact ⟨terminal.comp_from (W.gluedScheme ↘ Spec (.of R)) ▸ inferInstance⟩

end TauCeti.HyperellipticCurve.Model
