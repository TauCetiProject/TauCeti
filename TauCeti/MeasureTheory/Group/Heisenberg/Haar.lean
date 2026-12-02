/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.GroupExtension.FactorSet

/-!
# Product Haar measure on bilinear Heisenberg extensions

 `LinearMap.BilinMap.isHaarMeasure_prodMeasure` and
 `LinearMap.BilinMap.isMulRightInvariant_prodMeasure` specialize
 `TauCeti.FactorSet.isHaarMeasure_prodMeasure` and
 `TauCeti.FactorSet.isMulRightInvariant_prodMeasure` to jointly measurable bilinear cocycles
 and the trivial coefficient action. The Haar theorem covers continuous bilinear forms on
 finite-dimensional spaces over nondiscrete local fields with their Borel measurable structures.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I, §§2–4.
-/

public section

open MeasureTheory Multiplicative TauCeti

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
theorem isHaarMeasure_prodMeasure [TopologicalSpace C] [TopologicalSpace W]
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
theorem isMulRightInvariant_prodMeasure [MeasurableAdd₂ C] [MeasurableAdd W]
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
