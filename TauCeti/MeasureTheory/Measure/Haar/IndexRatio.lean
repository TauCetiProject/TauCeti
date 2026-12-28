/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The Haar scaling factor of an automorphism as an index ratio

For a continuous automorphism `φ` of a locally compact group with a compact open subgroup `U`, the
factor `MeasureTheory.mulEquivHaarChar φ` by which `φ` scales regular Haar measures is the index
ratio `[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]`.

## Main results

* `MeasureTheory.mulEquivHaarChar_eq_indexRatio`, `MeasureTheory.addEquivAddHaarChar_eq_indexRatio`:
  the index formula for the Haar scaling factor.
* `MeasureTheory.mulEquivHaarChar_eq_modulus`: for a locally profinite group the Haar scaling
  factor is therefore the modulus `TauCeti.ContinuousAut.modulus`, which is defined without
  measures.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open MeasureTheory MeasureTheory.Measure
open TauCeti
open scoped ENNReal NNReal

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V]

namespace MeasureTheory

/-- **Index formula for the Haar scaling factor.** If `U` is a compact open subgroup, then `φ`
scales regular Haar measures by the ratio `[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]`. -/
@[to_additive /-- **Index formula for the additive Haar scaling factor.** If `U` is a compact open
additive subgroup, then `φ` scales regular additive Haar measures by the ratio
`[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]`. -/]
theorem mulEquivHaarChar_eq_indexRatio (φ : V ≃ₜ* V) {U : Subgroup V} (ho : IsOpen (U : Set V))
    (hc : IsCompact (U : Set V)) :
    mulEquivHaarChar φ = ((U.map φ.toMulEquiv.toMonoidHom).indexRatio U : ℝ≥0) := by
  let μ : Measure V := haar
  let W := U.map φ.toMulEquiv.toMonoidHom
  have hWU : (W : Set V) = φ '' U := Subgroup.coe_map _ _
  have hWo : IsOpen (W : Set V) := hWU ▸ φ.toHomeomorph.isOpenMap _ ho
  have hWc : IsCompact (W : Set V) := hWU ▸ hc.image φ.continuous
  refine Subgroup.eq_indexRatio_of_measure_eq (.of_isCompact_of_isOpen hWc hWo hc ho)
    ho.measurableSet hWo.measurableSet μ (ho.measure_pos μ ⟨1, U.one_mem⟩).ne' hc.measure_ne_top ?_
  rw [hWU, μ.measure_image_eq_mulEquivHaarChar_mul]

/-- **The Haar scaling factor of an automorphism of a locally profinite group is its modulus.** -/
theorem mulEquivHaarChar_eq_modulus {N : Type*} [Group N] [TopologicalSpace N]
    [NonarchimedeanGroup N] [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
    (φ : N ≃ₜ* N) : mulEquivHaarChar φ = (ContinuousAut.modulus N φ : ℝ≥0) := by
  obtain ⟨U⟩ : Nonempty (CompactOpenSubgroup N) := inferInstance
  rw [mulEquivHaarChar_eq_indexRatio φ U.isOpen U.isCompact,
    ContinuousAut.modulus_apply_eq_indexRatio φ U.isOpen U.isCompact]

end MeasureTheory
