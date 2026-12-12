/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
public import TauCeti.MeasureTheory.GroupExtension.FactorSet
public import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Product Haar measure and symplectic invariance for Heisenberg groups

`LinearMap.BilinMap.measurable_bilinearFactorSet` transports joint measurability to the
multiplicative type tags. With the trivial coefficient action, the factor-set results
`TauCeti.FactorSet.isHaarMeasure_prodMeasure` and
`TauCeti.FactorSet.isMulRightInvariant_prodMeasure` give Haar measure and right invariance for
bilinear Heisenberg extensions, in
`LinearMap.BilinMap.isHaarMeasure_bilinearFactorSet_prodMeasure` and
`LinearMap.BilinMap.isMulRightInvariant_bilinearFactorSet_prodMeasure`.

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

namespace LinearMap.BilinMap

variable {R C W : Type*} [CommSemiring R]
  [AddCommGroup C] [Module R C] [MeasurableSpace C]
  [AddCommGroup W] [Module R W] [MeasurableSpace W]
  (B : LinearMap.BilinMap R W C)

/-- A jointly measurable bilinear map `B` defines a measurable cocycle on the multiplicative
type tags. -/
theorem measurable_bilinearFactorSet (hB : Measurable fun p : W × W ↦ B p.1 p.2) :
    Measurable ⇑B.bilinearFactorSet := by
  have hcoe : ⇑B.bilinearFactorSet = fun p ↦ ofAdd (B p.1.toAdd p.2.toAdd) :=
    funext fun p ↦ B.bilinearFactorSet_apply p.1 p.2
  rw [hcoe]
  exact measurable_ofAdd.comp (hB.comp
    ((measurable_toAdd.comp measurable_fst).prodMk (measurable_toAdd.comp measurable_snd)))

/-- For jointly measurable `B`, the product of s-finite additive Haar measures is Haar after
transport to the Heisenberg extension, provided the coordinate product has its Borel
measurable structure. -/
theorem isHaarMeasure_bilinearFactorSet_prodMeasure [TopologicalSpace C] [TopologicalSpace W]
    [MeasurableAdd₂ C] [MeasurableAdd W] [BorelSpace (C × W)]
    (hB : Measurable fun p : W × W ↦ B p.1 p.2)
    (μ : Measure C) (ν : Measure W) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SFinite μ] [SFinite ν] :
    (B.bilinearFactorSet.prodMeasure μ ν).IsHaarMeasure := by
  -- The type tags inherit the coordinate topologies and, by
  -- `TauCeti.instMeasurableSpaceMultiplicative`, also the coordinate σ-algebras.
  have : BorelSpace (Multiplicative C × Multiplicative W) := ‹BorelSpace (C × W)›
  refine B.bilinearFactorSet.isHaarMeasure_prodMeasure μ ν (B.measurable_bilinearFactorSet hB) ?_
  intro w
  simp only [trivialMulDistribMulAction_smul]
  exact MeasurePreserving.id (α := Multiplicative C) μ

/-- For jointly measurable `B`, the transported product of additive left-invariant measures is
right invariant on the Heisenberg extension if the central measure is s-finite. -/
theorem isMulRightInvariant_bilinearFactorSet_prodMeasure [MeasurableAdd₂ C] [MeasurableAdd W]
    (hB : Measurable fun p : W × W ↦ B p.1 p.2)
    (μ : Measure C) (ν : Measure W) [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] [SFinite μ] :
    (B.bilinearFactorSet.prodMeasure μ ν).IsMulRightInvariant := by
  have : Measure.IsMulRightInvariant (G := Multiplicative C) μ :=
    IsMulLeftInvariant.isMulRightInvariant (G := Multiplicative C) (μ := μ)
  have : Measure.IsMulRightInvariant (G := Multiplicative W) ν :=
    IsMulLeftInvariant.isMulRightInvariant (G := Multiplicative W) (μ := ν)
  refine B.bilinearFactorSet.isMulRightInvariant_prodMeasure μ ν
    (B.measurable_bilinearFactorSet hB) ?_
  intro c
  simp only [trivialMulDistribMulAction_smul]
  exact measurable_const

end LinearMap.BilinMap

namespace LinearMap.BilinForm

-- Keep the symplectic transport on Mathlib’s type-tag measurable space, as used by
-- `measurable_ofAdd` and `measurable_toAdd`.
attribute [-instance] TauCeti.instMeasurableSpaceMultiplicative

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
