/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.MeasureTheory.Constructions.Baire.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Pulling back Borel sets and strong measurability into pseudometrizable spaces

On a pseudometrizable space `Y`, every closed set is the zero set of a continuous real-valued
function (`PerfectlyNormalSpace`), so the Baire σ-algebra `TauCeti.baire Y` coincides with the
Borel σ-algebra `borel Y` (`TauCeti.baire_eq_borel`). Pulling back along any continuous map
`q : X → Y` from an arbitrary topological space `X` into `Y` therefore maps every Borel set of `Y`
into `TauCeti.baire X`. Combined with Baire product measurability from
`TauCeti.MeasureTheory.Constructions.Baire.Basic` and σ-compactness of the domain product (which
gives separable range), whenever both factor σ-algebras contain the open sets
(`OpensMeasurableSpace`), any continuous map into a pseudometrizable space from `X × Y` is
strongly measurable for the product σ-algebra either when `X` is σ-compact and `Y` is compact, or
when both `X` and `Y` are σ-compact and `Y` is Hausdorff.

## Main results

* `Continuous.comap_borel_le_baire`: for a continuous map `q : X → Y` into a pseudometrizable
  space `Y`, `MeasurableSpace.comap q (borel Y) ≤ TauCeti.baire X`.
* `Continuous.stronglyMeasurable_prod_of_sigmaCompact_of_compact`: when both factor σ-algebras
  contain the open sets (`OpensMeasurableSpace`), a continuous map from `X × Y` with `X` σ-compact
  and `Y` compact into a pseudometrizable space is strongly measurable for the product σ-algebra.
* `Continuous.stronglyMeasurable_prod_of_sigmaCompact`: when both factor σ-algebras contain the
  open sets (`OpensMeasurableSpace`), a continuous map from `X × Y` with `X` and `Y` σ-compact
  and `Y` Hausdorff into a pseudometrizable space is strongly measurable for the product
  σ-algebra.

## References

* D. H. Fremlin, *Measure Theory*, Vol. 4, Torres Fremlin (2003), §4A3K.
-/

public section

open MeasureTheory TopologicalSpace

/-- Pulling back the Borel σ-algebra along a continuous map into a pseudometrizable space lands in
the Baire σ-algebra of the domain. -/
theorem Continuous.comap_borel_le_baire {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] {q : X → Y} (hq : Continuous q) :
    MeasurableSpace.comap q (borel Y) ≤ TauCeti.baire X := by
  rw [← TauCeti.baire_eq_borel (X := Y)]
  exact measurable_iff_comap_le.mp hq.measurable_baire

/-- When both factor σ-algebras contain the open sets (`OpensMeasurableSpace`), a continuous map
from a product `X × Y` with `X` σ-compact and `Y` compact into a pseudometrizable space is
strongly measurable with respect to the product σ-algebra. -/
theorem Continuous.stronglyMeasurable_prod_of_sigmaCompact_of_compact
    {X Y E : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace E] [PseudoMetrizableSpace E]
    {f : X × Y → E} (hf : Continuous f) : StronglyMeasurable f := by
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨?_, ?_⟩
  · have hm : @Measurable (X × Y) E Prod.instMeasurableSpace (borel E) f := by
      rw [← TauCeti.baire_eq_borel (X := E)]
      exact hf.measurable_baire_prod_of_sigmaCompact_of_compact
    exact hm
  · obtain ⟨K, hK, hcover⟩ := isSigmaCompact_univ (X := X × Y)
    have hrange : Set.range f = ⋃ n, f '' K n := by
      rw [← Set.image_univ, ← hcover, Set.image_iUnion]
    rw [hrange]
    exact .iUnion fun n => ((hK n).image hf).isSeparable

/-- When both factor σ-algebras contain the open sets (`OpensMeasurableSpace`), a continuous map
from a product `X × Y` of σ-compact spaces, with `Y` Hausdorff, into a pseudometrizable space is
strongly measurable with respect to the product σ-algebra. -/
theorem Continuous.stronglyMeasurable_prod_of_sigmaCompact
    {X Y E : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] [T2Space Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace E] [PseudoMetrizableSpace E]
    {f : X × Y → E} (hf : Continuous f) : StronglyMeasurable f := by
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨?_, ?_⟩
  · have hm : @Measurable (X × Y) E Prod.instMeasurableSpace (borel E) f := by
      rw [← TauCeti.baire_eq_borel (X := E)]
      exact hf.measurable_baire_prod_of_sigmaCompact
    exact hm
  · obtain ⟨K, hK, hcover⟩ := isSigmaCompact_univ (X := X × Y)
    have hrange : Set.range f = ⋃ n, f '' K n := by
      rw [← Set.image_univ, ← hcover, Set.image_iUnion]
    rw [hrange]
    exact .iUnion fun n => ((hK n).image hf).isSeparable

end
