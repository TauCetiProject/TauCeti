/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus
import TauCeti.Algebra.Group.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The Haar scaling factor of an automorphism

For a continuous automorphism `φ` of a locally compact group, `MeasureTheory.mulEquivHaarChar φ` is
the factor by which `φ` scales regular Haar measures. This file computes it in two situations.

* For a regular Haar measure, preimages of any set under the `n`th inverse iterate of `D` scale its
  measure by `(mulEquivHaarChar D)^n` (`MeasureTheory.Measure.measure_preimage_iterate_symm`).
* For a regular Haar measure, the image of any set under `φ` has measure `mulEquivHaarChar φ` times
  its measure (`MeasureTheory.Measure.measure_image_eq_mulEquivHaarChar_mul`).
* If the group has a compact open subgroup `U`, the factor of `φ` is the index ratio
  `[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]` (`MeasureTheory.mulEquivHaarChar_eq_indexRatio`, with the
  additive version `MeasureTheory.addEquivAddHaarChar_eq_indexRatio`). For a
  locally profinite group it is therefore the modulus `TauCeti.ContinuousAut.modulus`, which is
  defined without measures (`MeasureTheory.mulEquivHaarChar_eq_modulus`).

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open TauCeti
open scoped ENNReal NNReal

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (m : Measure V) [m.IsHaarMeasure] [m.Regular]

/-- The inverse iterate scales preimage measures by a power of the Haar factor. -/
theorem MeasureTheory.Measure.measure_preimage_iterate_symm (D : V ≃ₜ* V) (A : Set V) (n : ℕ) :
    m (D.symm^[n] ⁻¹' A) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m A := by
  rw [Set.preimage_iterate_eq]
  refine TauCeti.apply_iterate_eq_pow_mul (h := fun s ↦ m s) ?_ n A
  intro s
  have h := mulEquivHaarChar_smul_preimage m (X := D.symm ⁻¹' s) D
  rw [← preimage_comp, D.symm_comp_self, preimage_id, ENNReal.smul_def, smul_eq_mul] at h
  exact h.symm

/-- **A continuous automorphism scales measures of images by its Haar factor**:
`m (φ '' X) = mulEquivHaarChar φ * m X` for a regular Haar measure `m`. This is the case `n = 1` of
`MeasureTheory.measure_image_iterate_mulEquiv`, stated without iterates and with an additive
version. -/
@[to_additive measure_image_eq_addEquivAddHaarChar_mul
/-- **A continuous additive automorphism scales measures of images by its Haar factor**:
`m (φ '' X) = addEquivAddHaarChar φ * m X` for a regular additive Haar measure `m`. -/]
theorem MeasureTheory.Measure.measure_image_eq_mulEquivHaarChar_mul (φ : V ≃ₜ* V) (X : Set V) :
    m (φ '' X) = mulEquivHaarChar φ * m X := by
  rw [← mulEquivHaarChar_smul_preimage m (X := φ '' X) φ, preimage_image_eq _ φ.injective,
    ENNReal.smul_def, smul_eq_mul]

namespace MeasureTheory

omit m [m.IsHaarMeasure] [m.Regular]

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
  refine Subgroup.indexRatio_eq_of_measure_eq (.of_isCompact_of_isOpen hWc hWo hc ho)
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
