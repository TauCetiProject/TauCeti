/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
public import TauCeti.MeasureTheory.GroupExtension.FactorSet
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Symplectic invariance of Heisenberg Haar measure

`LinearMap.BilinForm.IsometryEquiv.measurePreserving_extensionCongr` transports Heisenberg
product measures along a measure-preserving isometry with measurable inverse. It uses
`MeasureTheory.MeasurePreserving.prodMap_of_sfinite_imp` and
`TauCeti.FactorSet.measurePreserving_prodMeasure`.

`LinearMap.BilinForm.measurePreserving_isometryGroupToMulAut` applies this to the isometry
action of a left-separating bilinear form on a finite-dimensional vector space over a locally
compact second countable field, with the module topology and its Borel measurable structure.
The action fixes the central coordinate and preserves additive Haar measure on the vector
factor by `LinearMap.BilinForm.measurePreserving_isometryGroup`. This includes the symplectic
action for a nondegenerate alternating form.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I, §§2–4.
-/

public section

open MeasureTheory Multiplicative TauCeti
open LinearMap (BilinForm)

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap.BilinForm

namespace IsometryEquiv

variable {R V V' : Type*} [CommRing R] [MeasurableSpace R]
  [AddCommGroup V] [Module R V] [MeasurableSpace V]
  [AddCommGroup V'] [Module R V'] [MeasurableSpace V']
  {B : BilinForm R V} {D : BilinForm R V'} {ν : Measure V} {ν' : Measure V'}

/-- A measure-preserving isometry with measurable inverse transports the product measures of
the corresponding Heisenberg extensions, fixing the central measure. -/
theorem measurePreserving_extensionCongr (e : B.IsometryEquiv D) (he : MeasurePreserving e ν ν')
    (hinv : Measurable e.symm) (μ : Measure (Multiplicative R)) :
    MeasurePreserving e.extensionCongr
      (B.bilinearFactorSet.prodMeasure μ (ν.map ofAdd))
      (D.bilinearFactorSet.prodMeasure μ (ν'.map ofAdd)) := by
  have huntag : MeasurePreserving toAdd (ν.map ofAdd) ν := by
    refine ⟨measurable_toAdd, ?_⟩
    rw [Measure.map_map measurable_toAdd measurable_ofAdd]
    simp only [Function.comp_def, toAdd_ofAdd, Measure.map_id']
  have htag : MeasurePreserving ofAdd ν' (ν'.map ofAdd) :=
    measurable_ofAdd.measurePreserving ν'
  have hg := htag.comp (he.comp huntag)
  have hback : (ν'.map ofAdd).map (ofAdd ∘ (e.symm : V' → V) ∘ toAdd) = ν.map ofAdd := by
    rw [← hg.map_eq, Measure.map_map (measurable_ofAdd.comp (hinv.comp measurable_toAdd))
      hg.measurable]
    simp only [Function.comp_def, toAdd_ofAdd, symm_apply_apply, ofAdd_toAdd, Measure.map_id']
  have hs : SFinite (ν'.map ofAdd) → SFinite (ν.map ofAdd) := by
    intro h
    rw [← hback]
    infer_instance
  apply B.bilinearFactorSet.measurePreserving_prodMeasure
    ((MeasurePreserving.id μ).prodMap_of_sfinite_imp hg hs)
  intro p
  simp only [FactorSet.Extension.measurableEquivProd_apply, Prod.map_apply, id_eq,
    Function.comp_apply, extensionCongr_apply]

end IsometryEquiv

variable {K W : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [TopologicalSpace W]
  [IsModuleTopology K W] [MeasurableSpace W] [BorelSpace W]

/-- For a left-separating bilinear form on a finite-dimensional vector space over a locally
compact second countable field, with the module topology and its Borel measurable structure,
the isometry action preserves the product of any central measure and an additive Haar measure.
In particular this holds for symplectic automorphisms and self-dual Haar measures.
See Weil, *Sur certains groupes d'opérateurs unitaires*, I, §§2–4. -/
theorem measurePreserving_isometryGroupToMulAut (B : BilinForm K W)
    (g : LinearMap.isometryGroup B) (hB : B.SeparatingLeft)
    (μ : Measure (Multiplicative K)) (ν : Measure W) [ν.IsAddHaarMeasure] :
    MeasurePreserving (B.isometryGroupToMulAut g)
      (B.bilinearFactorSet.prodMeasure μ (ν.map ofAdd))
      (B.bilinearFactorSet.prodMeasure μ (ν.map ofAdd)) := by
  let e := B.isometryGroupEquivIsometryEquiv g
  have he : MeasurePreserving e ν ν := by
    simpa only [e, coe_isometryGroupEquivIsometryEquiv] using
      B.measurePreserving_isometryGroup g hB ν
  have := IsModuleTopology.isTopologicalAddGroup K W
  have hinv : Measurable e.symm :=
    (IsModuleTopology.continuous_of_linearMap e.symm.toLinearEquiv.toLinearMap).measurable
  have haction : ⇑(B.isometryGroupToMulAut g) = ⇑e.extensionCongr := by
    funext p
    simp only [isometryGroupToMulAut_apply, IsometryEquiv.extensionCongr_apply, e,
      coe_isometryGroupEquivIsometryEquiv]
  rw [haction]
  exact e.measurePreserving_extensionCongr he hinv μ

end LinearMap.BilinForm
