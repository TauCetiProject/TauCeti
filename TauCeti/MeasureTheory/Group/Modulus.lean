/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Topology.Algebra.Group.Modulus
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup

/-!
# The modulus of an automorphism is its Haar scaling factor

For a continuous automorphism `φ` of a locally profinite group `N`, the modulus
`TauCeti.ContinuousAut.modulus`, defined by index ratios of compact open subgroups, is the factor
`MeasureTheory.mulEquivHaarChar` by which `φ` scales Haar measures: `μ (φ(X)) = mod(φ) μ(X)`.

## Main results

* `MeasureTheory.mulEquivHaarChar_eq_modulus`: `mulEquivHaarChar φ = mod(φ)`.
* `Subgroup.mulEquivHaarChar_normalizerConj`: conjugation by `m` scales the Haar measures of a
  subgroup `N` by `mod_N(m)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory

variable {N : Type*} [Group N] [TopologicalSpace N] [NonarchimedeanGroup N] [LocallyCompactSpace N]
  [MeasurableSpace N] [BorelSpace N]

/-- **The Haar scaling factor of an automorphism is its modulus**, the ratio
`[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]` for any compact open subgroup `U`. -/
theorem mulEquivHaarChar_eq_modulus (φ : N ≃ₜ* N) :
    mulEquivHaarChar φ = (ContinuousAut.modulus N φ : ℝ≥0) := by
  let μ : Measure N := Measure.haar
  let U₀ : CompactOpenSubgroup N := Classical.arbitrary _
  let U : OpenSubgroup N := U₀.toOpenSubgroup
  have hUc : IsCompact (U : Set N) := U₀.isCompact
  let V : Subgroup N := (U : Subgroup N).map φ.toMulEquiv.toMonoidHom
  have hVo : IsOpen (V : Set N) := φ.toHomeomorph.isOpenMap _ U.isOpen
  have hVc : IsCompact (V : Set N) := hUc.image φ.continuous
  have hIo : IsOpen ((V ⊓ U : Subgroup N) : Set N) := hVo.inter U.isOpen
  have : (V ⊓ U).IsFiniteRelIndex U := ⟨Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hIo hUc⟩
  have : (V ⊓ U).IsFiniteRelIndex V := ⟨Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hIo hVc⟩
  -- Compare the volumes of `U` and `φ(U)` with that of their intersection.
  have hU := Subgroup.relIndex_mul_measure_of_le (inf_le_right : V ⊓ U ≤ U) U.isOpen.measurableSet
    hIo.measurableSet μ
  have hV := Subgroup.relIndex_mul_measure_of_le (inf_le_left : V ⊓ U ≤ V) hVo.measurableSet
    hIo.measurableSet μ
  rw [Subgroup.inf_relIndex_right] at hU
  rw [Subgroup.inf_relIndex_left] at hV
  have hI0 : μ (V ⊓ U : Subgroup N) ≠ 0 := (hIo.measure_pos μ ⟨1, (V ⊓ U).one_mem⟩).ne'
  have hIt : μ (V ⊓ U : Subgroup N) ≠ ∞ :=
    ne_top_of_le_ne_top hUc.measure_ne_top (measure_mono inf_le_right)
  have hscale : (mulEquivHaarChar φ : ℝ≥0∞) * μ (U : Subgroup N) = μ V := by
    have h := mulEquivHaarChar_smul_preimage μ (X := (V : Set N)) φ
    have hpre : φ ⁻¹' (V : Set N) = (U : Subgroup N) := Set.preimage_image_eq _ φ.injective
    rwa [hpre] at h
  have key : mulEquivHaarChar φ * (V.relIndex U : ℝ≥0) = ((U : Subgroup N).relIndex V : ℝ≥0) := by
    rw [← hU, ← hV, ← mul_assoc, ENNReal.mul_left_inj hI0 hIt] at hscale
    exact_mod_cast hscale
  have hne : (V.relIndex U : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.2 (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hVo hUc)
  rw [ContinuousAut.modulus_apply_eq_indexRatio φ U.isOpen hUc, Subgroup.indexRatio_def,
    NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, eq_div_iff hne, key]

end MeasureTheory

namespace Subgroup

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [NonarchimedeanGroup N] [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **Conjugation by `m` scales the Haar measures of `N` by the conjugation modulus** `mod_N(m)`. -/
theorem mulEquivHaarChar_normalizerConj (m : normalizer (N : Set G)) :
    mulEquivHaarChar (N.normalizerConj m) = (N.conjModulus m : ℝ≥0) := by
  rw [mulEquivHaarChar_eq_modulus, conjModulus_apply]

/-- The volume of `m X m⁻¹` for a Haar measure of `N` is `mod_N(m)` times the volume of `X`. -/
theorem measure_image_normalizerConj (μ : Measure N) [μ.IsHaarMeasure] [μ.Regular]
    (m : normalizer (N : Set G)) (X : Set N) :
    μ (N.normalizerConj m '' X) = ((N.conjModulus m : ℝ≥0) : ℝ≥0∞) * μ X := by
  have h := mulEquivHaarChar_smul_preimage μ (X := N.normalizerConj m '' X) (N.normalizerConj m)
  rw [Set.preimage_image_eq _ (N.normalizerConj m).injective,
    mulEquivHaarChar_normalizerConj] at h
  exact h.symm

end Subgroup
