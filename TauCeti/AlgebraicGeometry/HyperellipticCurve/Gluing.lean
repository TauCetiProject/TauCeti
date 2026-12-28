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
import TauCeti.RingTheory.Localization.TensorProduct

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
def infinityChartRestriction : W.infinityChart.ChartRing →ₐ[R] W.ChartOverlap :=
  W.chartOverlapEquiv.toAlgHom.comp
    (Algebra.algHom R W.infinityChart.ChartRing W.infinityChart.ChartOverlap)

theorem infinityChartRestriction_apply (a : W.infinityChart.ChartRing) :
    W.infinityChartRestriction a = W.chartOverlapEquiv
      (algebraMap W.infinityChart.ChartRing W.infinityChart.ChartOverlap a) := (rfl)

@[simp]
theorem infinityChartRestriction_chartX :
    W.infinityChartRestriction W.infinityChart.chartX = W.overlapInvX := by
  rw [infinityChartRestriction_apply]
  exact W.chartOverlapEquiv_overlapX

@[simp]
theorem infinityChartRestriction_chartY :
    W.infinityChartRestriction W.infinityChart.chartY = W.overlapInvX ^ (g + 1) * W.overlapY := by
  rw [infinityChartRestriction_apply]
  exact W.chartOverlapEquiv_overlapY

/-- Via `infinityChartRestriction`, the overlap ring is the localization of the
infinity chart ring away from its first coordinate `x' = 1/x`. -/
theorem isLocalization_away_infinityChartRestriction :
    letI := W.infinityChartRestriction.toRingHom.toAlgebra
    IsLocalization.Away W.infinityChart.chartX W.ChartOverlap := by
  let := W.infinityChartRestriction.toRingHom.toAlgebra
  have h (a : W.infinityChart.ChartRing) :
      W.chartOverlapEquiv (algebraMap _ W.infinityChart.ChartOverlap a) =
        algebraMap _ W.ChartOverlap a := by
    rw [RingHom.algebraMap_toAlgebra W.infinityChartRestriction.toRingHom,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, infinityChartRestriction_apply]
  exact (IsLocalization.isLocalization_iff_of_algEquiv
    (Submonoid.powers W.infinityChart.chartX)
    (AlgEquiv.ofCommutes W.chartOverlapEquiv.toRingEquiv h)).mp inferInstance

/-- The overlap includes into the infinity chart as the principal open `D(x')`. -/
instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom W.infinityChartRestriction.toRingHom)) := by
  let := W.infinityChartRestriction.toRingHom.toAlgebra
  have := W.isLocalization_away_infinityChartRestriction
  rw [← RingHom.algebraMap_toAlgebra W.infinityChartRestriction.toRingHom]
  exact IsOpenImmersion.of_isLocalization (S := W.ChartOverlap) W.infinityChart.chartX

/-- The scheme obtained by gluing the affine chart and the chart at infinity
along the weighted change of coordinates. -/
def gluedScheme : Scheme.{u} :=
  pushout (Spec.map (CommRingCat.ofHom (algebraMap W.ChartRing W.ChartOverlap)))
    (Spec.map (CommRingCat.ofHom W.infinityChartRestriction.toRingHom))

/-- Inclusion of the affine chart `z = 1`. -/
def ιFinite : Spec (.of W.ChartRing) ⟶ W.gluedScheme :=
  pushout.inl _ _

/-- Inclusion of the chart `x = 1` containing the fibre at infinity. -/
def ιInfinity : Spec (.of W.infinityChart.ChartRing) ⟶ W.gluedScheme :=
  pushout.inr _ _

instance : IsOpenImmersion W.ιFinite := by
  exact inferInstanceAs (IsOpenImmersion (pushout.inl _ _))

instance : IsOpenImmersion W.ιInfinity := by
  exact inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

/-- Maps out of the glued scheme amount to maps on the two charts agreeing on the overlap. -/
theorem isPushout_gluedScheme :
    IsPushout (Spec.map (CommRingCat.ofHom (algebraMap W.ChartRing W.ChartOverlap)))
      (Spec.map (CommRingCat.ofHom W.infinityChartRestriction.toRingHom)) W.ιFinite W.ιInfinity :=
  IsPushout.of_hasPushout _ _

/-- The intersection of the two chart opens is the prescribed principal open. -/
theorem isPullback_gluedScheme :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap W.ChartRing W.ChartOverlap)))
      (Spec.map (CommRingCat.ofHom W.infinityChartRestriction.toRingHom)) W.ιFinite W.ιInfinity :=
  Scheme.isPullback_pushout_of_isOpenImmersion _ _

/-- The two charts cover the glued scheme. -/
theorem range_ιFinite_union_range_ιInfinity :
    Set.range W.ιFinite ∪ Set.range W.ιInfinity = Set.univ :=
  Scheme.range_pushout_inl_union_range_pushout_inr _ _

instance : CompactSpace W.gluedScheme := by
  unfold gluedScheme
  infer_instance

private theorem chart_condition :
    Spec.map (CommRingCat.ofHom (algebraMap W.ChartRing W.ChartOverlap)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R W.ChartRing)) =
      Spec.map (CommRingCat.ofHom W.infinityChartRestriction.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R W.infinityChart.ChartRing)) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap, ← IsScalarTower.algebraMap_eq R W.ChartRing W.ChartOverlap]

/-- The structure morphism obtained by gluing the two affine structure maps. -/
@[no_expose]
instance : W.gluedScheme.Over (Spec (.of R)) where
  hom := pushout.desc _ _ W.chart_condition

private theorem over_eq :
    (W.gluedScheme ↘ Spec (.of R)) = pushout.desc _ _ W.chart_condition := rfl

@[reassoc (attr := simp)]
theorem ιFinite_over :
    W.ιFinite ≫ (W.gluedScheme ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R W.ChartRing)) := by
  rw [over_eq, ιFinite]
  exact pushout.inl_desc _ _ W.chart_condition

@[reassoc (attr := simp)]
theorem ιInfinity_over :
    W.ιInfinity ≫ (W.gluedScheme ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R W.infinityChart.ChartRing)) := by
  rw [over_eq, ιInfinity]
  exact pushout.inr_desc _ _ W.chart_condition

private theorem flat_chart :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap R W.ChartRing))) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans R R[X] W.ChartRing))

/-- The family is flat over its base, including at singular fibres. -/
instance : Flat (W.gluedScheme ↘ Spec (.of R)) := by
  rw [over_eq]
  let : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  exact IsZariskiLocalAtSource.pushout_desc _ _ _ _ W.chart_condition
    W.flat_chart W.infinityChart.flat_chart

private theorem locallyOfFiniteType_chart :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R W.ChartRing))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr
    (Algebra.FiniteType.trans (S := R[X]) inferInstance inferInstance))

instance : LocallyOfFiniteType (W.gluedScheme ↘ Spec (.of R)) := by
  rw [over_eq]
  have := W.locallyOfFiniteType_chart
  have := W.infinityChart.locallyOfFiniteType_chart
  exact LocallyOfFiniteType.pushout_desc _ _ _ _ W.chart_condition

instance : QuasiCompact (W.gluedScheme ↘ Spec (.of R)) := by
  rw [over_eq]
  exact QuasiCompact.pushout_desc _ _ _ _ W.chart_condition

/-- The glued scheme is separated over the base, hence also absolutely separated. -/
instance : W.gluedScheme.IsSeparated := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (IsScalarTower.toAlgHom R W.ChartRing W.ChartOverlap).toRingHom)) :=
    IsOpenImmersion.of_isLocalization W.chartX
  have : IsSeparated (W.gluedScheme ↘ Spec (.of R)) := by
    rw [over_eq]
    refine IsSeparated.pushout_desc_specMap (IsScalarTower.toAlgHom R W.ChartRing W.ChartOverlap)
      W.infinityChartRestriction ?_ W.chart_condition
    exact IsLocalization.Away.surjective_tensorProduct_lift W.chartX W.infinityChartRestriction
      (b := W.infinityChart.chartX) (by
        rw [infinityChartRestriction_chartX, IsLocalization.Away.mul_invSelf])
  exact Scheme.IsSeparated.of_isSeparated (W.gluedScheme ↘ Spec (.of R))

end TauCeti.HyperellipticCurve.Model
