/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus
import TauCeti.MeasureTheory.Group.Measure

/-!
# The modulus of an automorphism scales Haar measure

For commensurable measurable subgroups `U` and `V` of a group with a left invariant measure `μ`,
the index ratio `[U : U ∩ V] / [V : U ∩ V]` compares the measures: `μ(U)` is this ratio times
`μ(V)`. Hence, for a locally compact group with a compact open subgroup, the factor
`MeasureTheory.mulEquivHaarChar φ` by which a continuous automorphism `φ` scales a Haar measure is
the modulus `TauCeti.ContinuousAut.modulus φ`, which is defined by indices of compact open
subgroups. In particular this factor is rational.

## Main results

* `Subgroup.Commensurable.measure_eq_indexRatio_mul`: the index ratio compares the measures of
  commensurable subgroups.
* `TauCeti.ContinuousAut.mulEquivHaarChar_eq_modulus`: the Haar scaling factor is the modulus.
* `Subgroup.mulEquivHaarChar_normalizerConj_eq_conjModulus`: conjugation by an element of the
  normalizer of `N` scales a Haar measure of `N` by the conjugation modulus.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, draft of 1995, §1.5 and Lemma 1.5.1, p. 16.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal NNRat

/-- For commensurable measurable subgroups `U` and `V`, a left invariant measure of `U` is the
index ratio `[U : U ∩ V] / [V : U ∩ V]` times the measure of `V`. -/
theorem Subgroup.Commensurable.measure_eq_indexRatio_mul {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {U V : Subgroup G} (h : U.Commensurable V) (hU : MeasurableSet (U : Set G))
    (hV : MeasurableSet (V : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] :
    μ U = ((U.indexRatio V : ℝ≥0) : ℝ≥0∞) * μ V := by
  have hUV := h.1
  have hVU := h.2
  have hI : MeasurableSet ((U ⊓ V : Subgroup G) : Set G) := hU.inter hV
  have : (U ⊓ V).IsFiniteRelIndex U := ⟨by rw [inf_relIndex_left]; exact relIndex_ne_zero⟩
  have : (U ⊓ V).IsFiniteRelIndex V := ⟨by rw [inf_relIndex_right]; exact relIndex_ne_zero⟩
  rw [← relIndex_mul_measure_of_le (inf_le_left : U ⊓ V ≤ U) hU hI μ,
    ← relIndex_mul_measure_of_le (inf_le_right : U ⊓ V ≤ V) hV hI μ, ← mul_assoc,
    inf_relIndex_left, inf_relIndex_right]
  congr 1
  have hq : U.indexRatio V * U.relIndex V = V.relIndex U := by
    rw [indexRatio_eq_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 relIndex_ne_zero)]
  have hr : (U.indexRatio V : ℝ≥0) * U.relIndex V = V.relIndex U := by exact_mod_cast hq
  exact_mod_cast hr.symm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The factor by which a continuous automorphism scales Haar measures is its modulus, the index
ratio of `φ(U)` and `U` for a compact open subgroup `U`. -/
theorem TauCeti.ContinuousAut.mulEquivHaarChar_eq_modulus [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [Nonempty (CompactOpenSubgroup G)] (φ : ContinuousAut G) :
    mulEquivHaarChar φ = ((modulus φ : ℚ≥0) : ℝ≥0) := by
  obtain ⟨U⟩ := ‹Nonempty (CompactOpenSubgroup G)›
  have hscale : (mulEquivHaarChar φ : ℝ≥0∞) * haar (U : Set G) =
      haar ((φ • U : CompactOpenSubgroup G) : Set G) := by
    have h := mulEquivHaarChar_smul_preimage haar (X := φ '' (U : Set G)) φ
    rwa [Set.preimage_image_eq _ φ.injective, ENNReal.smul_def, smul_eq_mul,
      ← coe_smul_compactOpenSubgroup] at h
  have hratio := ((φ • U).commensurable U).measure_eq_indexRatio_mul (φ • U).isOpen.measurableSet
    U.isOpen.measurableSet haar
  rw [← coe_modulus φ U] at hratio
  exact_mod_cast (ENNReal.mul_left_inj (U.isOpen.measure_pos haar ⟨1, one_mem U⟩).ne'
    U.isCompact.measure_ne_top).1 (hscale.trans hratio)

/-- Conjugation by an element `g` of the normalizer of `N` scales Haar measures of `N` by the
conjugation modulus of `N` at `g`. -/
theorem Subgroup.mulEquivHaarChar_normalizerConj_eq_conjModulus (N : Subgroup G)
    [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty (TauCeti.CompactOpenSubgroup N)] (g : normalizer (N : Set G)) :
    mulEquivHaarChar (N.normalizerConj g) = ((N.conjModulus g : ℚ≥0) : ℝ≥0) := by
  rw [conjModulus_apply, TauCeti.ContinuousAut.mulEquivHaarChar_eq_modulus]
