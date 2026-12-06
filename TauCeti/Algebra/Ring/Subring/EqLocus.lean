/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Endomorphism-fixed subrings under a range-factoring endomorphism

Let `ι : R →+* S` be an injective ring homomorphism intertwined with ring endomorphisms
`φR : R →+* R` and `φS : S →+* S` (`φS.comp ι = ι.comp φR`) such that `Set.range φS ⊆ Set.range ι`
(for example, the inclusion `ι : B_cris →+* B_max` of Fontaine's and Colmez's `p`-adic period rings
intertwined with Frobenius, where `φ(B_max) ⊆ ι(B_cris)`).

We show that the `φS`-fixed subring `RingHom.eqLocus φS (.id S)` equals the image of
`RingHom.eqLocus φR (.id R)` under `ι` (`RingHom.map_eqLocus_id_eq_of_range_subset`), yielding the
canonical ring isomorphism
`RingHom.eqLocusIdEquivOfRangeSubset : RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)`.

## Main definitions

* `RingHom.eqLocusIdEquivOfRangeSubset`: the canonical ring isomorphism
  `RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)`.

## Main results

* `RingHom.map_eqLocus_id_eq_of_range_subset`:
  `(RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S)`.

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994).
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

namespace RingHom

variable {R S : Type*} [Ring R] [Ring S]

/-- If `ι : R →+* S` is injective, intertwines `φR : R →+* R` with `φS : S →+* S`, and satisfies
`Set.range φS ⊆ Set.range ι`, then the `φS`-fixed subring of `S` equals the image under `ι` of the
`φR`-fixed subring of `R`. -/
theorem map_eqLocus_id_eq_of_range_subset (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    (RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S) := by
  ext s
  simp only [Subring.mem_map, RingHom.mem_eqLocus, RingHom.id_apply]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa [hr] using RingHom.congr_fun hcomm r
  · intro hs
    obtain ⟨r, hr⟩ := hrange ⟨s, hs⟩
    refine ⟨r, hι ?_, hr⟩
    simpa [hr, hs] using (RingHom.congr_fun hcomm r).symm

/-- The canonical ring isomorphism `RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)`
induced by an injective `ι : R →+* S` intertwining `φR` and `φS` with
`Set.range φS ⊆ Set.range ι`. -/
noncomputable def eqLocusIdEquivOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S) :=
  (Subring.equivMapOfInjective (RingHom.eqLocus φR (.id R)) ι hι).trans
    (RingEquiv.subringCongr (ι.map_eqLocus_id_eq_of_range_subset hι hcomm hrange))

/-- Coercing `ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange x` to `S` gives `ι x`. -/
@[simp]
theorem coe_eqLocusIdEquivOfRangeSubset_apply (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (x : RingHom.eqLocus φR (.id R)) :
    (ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange x : S) = ι x := by
  rfl

/-- Applying `ι` to the inverse of `ι.eqLocusIdEquivOfRangeSubset` recovers the element of `S`. -/
@[simp]
theorem map_eqLocusIdEquivOfRangeSubset_symm_apply (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (y : RingHom.eqLocus φS (.id S)) :
    ι ((ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange).symm y) = y := by
  rw [← ι.coe_eqLocusIdEquivOfRangeSubset_apply hι hcomm hrange, RingEquiv.apply_symm_apply]

end RingHom
