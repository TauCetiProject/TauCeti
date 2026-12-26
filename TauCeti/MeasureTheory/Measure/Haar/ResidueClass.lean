/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.RingTheory.Subring.ResidueClass
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.RingTheory.Subring.Basic

/-!
# Haar volume of residue classes over a subring

For a subring `R` of a locally compact ring `A` and a unit `g`, the product Haar measure
of the class `R.residueClass g x₀ = x₀ + g R^ι` is `Δ(g)^|ι| μ(R)^|ι|`, where `Δ` is
Mathlib's distributive Haar character. In particular, when `μ(R) = 1`, its volume is
`Δ(g)^|ι|`.

For a compact open subring `R` of a locally compact commutative ring and a unit `w` of the ring
lying in `R`, the same scaling counts cosets: the ideal `w R` of `R` has index `Δ(w)⁻¹`
(`Subring.cardQuot_span_singleton_eq_inv_distribHaarChar`), since its cosets in `R` all have the
measure `Δ(w) μ(R)` of `w R` and partition `R` (`Subring.cardQuot_mul_measure_image_ideal`).
This is how an index of an ideal enters bounds by ideal zeta sums. In particular a unit of `R` has
Haar character one (`MeasureTheory.distribHaarChar_unitsMap_subtype`).

## References

The normalized finite-place volume formula is
`New.Floors.IntegralPlace.volume_residueClass` in
`grh/src/Lib/SiegelWeil/OneVector/ResidueClasses.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC). The index
of the ideal `w R` is `New.Floors.IntegralPlace.exists_ideal_cardQuot_eq` in
`grh/src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` of the same commit; here it is proved
from the coset decomposition of `R` under a Haar measure.
-/

public section

open MeasureTheory
open scoped Pointwise ENNReal

namespace Subring

variable {A ι : Type*} [Ring A] (R : Subring A)

section Measure

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [MeasurableSpace A] [BorelSpace A] [Fintype ι]
  (μ : Measure A) [SigmaFinite μ] [μ.IsAddHaarMeasure] [μ.Regular]

/-- The volume of a class for the product Haar measure, without normalizing `μ R`. -/
theorem measure_residueClass (g : Aˣ) (x₀ : ι → A) :
    Measure.pi (fun _ : ι ↦ μ) (R.residueClass g x₀) =
      (distribHaarChar A g : ℝ≥0∞) ^ Fintype.card ι * μ R ^ Fintype.card ι := by
  rw [R.residueClass_eq_pi, Measure.pi_pi]
  have hcoord (i : ι) : μ ((fun y : A ↦ x₀ i + g * y) '' (R : Set A)) =
      (distribHaarChar A g : ℝ≥0∞) * μ R := by
    have himage : (fun y : A ↦ x₀ i + g * y) '' (R : Set A) =
        (x₀ i + ·) '' (g • (R : Set A)) := by
      rw [← Set.image_smul, Set.image_image]
      simp [Units.smul_def]
    rw [himage, Set.image_add_left, measure_preimage_add, distribHaarChar_mul]
  simp_rw [hcoord]
  simp [mul_pow]

/-- For a Haar measure giving the subring volume one, a class has volume `Δ(g)^|ι|`. -/
theorem measure_residueClass_of_measure_eq_one (hμ : μ R = 1) (g : Aˣ) (x₀ : ι → A) :
    Measure.pi (fun _ : ι ↦ μ) (R.residueClass g x₀) =
      (distribHaarChar A g : ℝ≥0∞) ^ Fintype.card ι := by
  simp [R.measure_residueClass μ, hμ]

end Measure

end Subring

namespace Subring

section Index

variable {A : Type*} [CommRing A] (R : Subring A)

/-- **The measure of a finite-index ideal of a subring.** Let `R` be a measurable subring of a
commutative ring `A`. Any measurable ideal `I` of `R` with finite index (`I.cardQuot ≠ 0`)
satisfies `I.cardQuot * μ (↑ '' I) = μ R` for every additively left-invariant measure `μ` on `A`:
the cosets of `I` in `R` all have the measure of `I` and partition `R`. -/
theorem cardQuot_mul_measure_image_ideal [MeasurableSpace A] [MeasurableAdd A]
    (hR : MeasurableSet (R : Set A)) (μ : Measure A) [μ.IsAddLeftInvariant] {I : Ideal R}
    (hI_meas : MeasurableSet (I : Set R)) (hI : I.cardQuot ≠ 0) :
    (I.cardQuot : ℝ≥0∞) * μ (Subtype.val '' (I : Set R)) = μ R := by
  let O : AddSubgroup A := R.toAddSubgroup
  let H : AddSubgroup A := I.toAddSubgroup.map O.subtype
  have hHO : H ≤ O := (AddSubgroup.map_le_range _ _).trans_eq O.range_subtype
  have hsub : H.addSubgroupOf O = I.toAddSubgroup :=
    AddSubgroup.comap_map_eq_self_of_injective O.subtype_injective I.toAddSubgroup
  have hrel : H.relIndex O = I.cardQuot := by
    rw [AddSubgroup.relIndex, hsub, ← I.cardQuot_eq_index]
  have : H.IsFiniteRelIndex O := ⟨hrel.symm ▸ hI⟩
  have hH_meas : MeasurableSet (H : Set A) :=
    (MeasurableEmbedding.subtypeVal hR).measurableSet_image.mpr hI_meas
  have h := AddSubgroup.relIndex_mul_measure_of_le hHO hR hH_meas μ
  rwa [hrel] at h

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]

/-- **The index of a principal ideal is the inverse modulus of its generator.** Let `R` be a
compact open subring of a locally compact commutative ring `A`, and let `w` be a unit of `A` lying
in `R`. The ideal of `R` generated by `w` has index `Δ(w)⁻¹`, where `Δ = distribHaarChar A` is the
factor by which `w` scales additive Haar measure. -/
theorem cardQuot_span_singleton_eq_inv_distribHaarChar (hR : IsCompact (R : Set A))
    (hRo : IsOpen (R : Set A)) {w : Aˣ} (hw : (w : A) ∈ R) :
    ((Ideal.span {⟨w, hw⟩} : Ideal R).cardQuot : ℝ≥0∞) = (distribHaarChar A w : ℝ≥0∞)⁻¹ := by
  -- The image `w R` of the ideal is open in the compact group `R`, so it has finite index, and
  -- its cosets in `R` have the measure `Δ(w) μ(R)` of `w R`.
  borelize A
  let μ : Measure A := Measure.addHaar
  set I : Ideal R := Ideal.span {⟨w, hw⟩}
  have hI_eq : Subtype.val '' (I : Set R) = w • (R : Set A) :=
    R.image_span_singleton_eq_smul ⟨w, hw⟩
  have hI_open : IsOpen (I : Set R) := by
    rw [← Set.preimage_image_eq (I : Set R) Subtype.val_injective, hI_eq]
    exact (hRo.smul w).preimage continuous_subtypeVal
  have : CompactSpace R := isCompact_iff_compactSpace.mp hR
  have hI : I.cardQuot ≠ 0 := by
    have := AddSubgroup.quotient_finite_of_isOpen I.toAddSubgroup hI_open
    rw [I.cardQuot_eq_index]
    exact AddSubgroup.index_ne_zero_of_finite
  have h := R.cardQuot_mul_measure_image_ideal hRo.measurableSet μ hI_open.measurableSet hI
  have hμ0 : μ R ≠ 0 := hRo.measure_ne_zero μ ⟨0, R.zero_mem⟩
  rw [hI_eq, ← distribHaarChar_mul, ← mul_assoc] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left
    ((ENNReal.mul_eq_right hμ0 hR.measure_lt_top.ne).1 h)

variable {R} in
/-- **Units of a compact open subring have Haar character one.** If `R` is a compact open subring
of `A`, multiplication by a unit of `R` preserves additive Haar measure on `A`. -/
@[simp]
theorem _root_.MeasureTheory.distribHaarChar_unitsMap_subtype (hR : IsCompact (R : Set A))
    (hRo : IsOpen (R : Set A)) (u : Rˣ) :
    distribHaarChar A (Units.map (R.subtype : R →* A) u) = 1 := by
  set w : Aˣ := Units.map (R.subtype : R →* A) u
  have hw : (w : A) ∈ R := by simp [w]
  -- The ideal of `R` generated by `u` is the unit ideal, of index one.
  have htop : (Ideal.span {(⟨w, hw⟩ : R)} : Ideal R) = ⊤ :=
    Ideal.span_singleton_eq_top.2 ((Subtype.ext (by simp [w]) : (⟨w, hw⟩ : R) = u) ▸ u.isUnit)
  have h := R.cardQuot_span_singleton_eq_inv_distribHaarChar hR hRo hw
  rw [htop, Submodule.cardQuot_top, Nat.cast_one] at h
  exact_mod_cast ENNReal.inv_eq_one.1 h.symm

end Index

end Subring
