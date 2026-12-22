/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Subobjects
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.Algebra.Ring.Action.Invariant

/-!
# Group-invariant subrings under a range-factoring endomorphism

Let `ι : R →+* S` be an injective `G`-equivariant ring homomorphism intertwined with ring
endomorphisms `φR : R →+* R` and `φS : S →+* S` (`φS.comp ι = ι.comp φR`) such that `φS` is
injective, `G`-equivariant, and satisfies `Set.range φS ⊆ Set.range ι` (for example, the inclusion
`ι : B_cris →+* B_max` of Fontaine's and Colmez's `p`-adic period rings intertwined with Frobenius,
where `φ(B_max) ⊆ ι(B_cris)`).

Whenever `φR` maps `FixedPoints.subring R G` surjectively onto itself (for instance, the
Witt-vector Frobenius automorphism on `K_0 = B_cris^{G_K}`),
`RingHom.map_fixedPoints_subring_eq_of_range_subset` identifies `FixedPoints.subring S G` with
`(FixedPoints.subring R G).map ι`, yielding the canonical ring isomorphism
`RingHom.fixedPointsSubringEquivOfRangeSubset` from `FixedPoints.subring R G` to
`FixedPoints.subring S G`.

## Main definitions

* `RingHom.fixedPointsSubringEquivOfRangeSubset`: the canonical ring isomorphism
  `FixedPoints.subring R G ≃+* FixedPoints.subring S G`.

## Main results

* `RingHom.map_fixedPoints_subring_eq_of_range_subset`:
  `(FixedPoints.subring R G).map ι = FixedPoints.subring S G`.

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994).
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

namespace RingHom

variable {G R S : Type*} [Monoid G] [Ring R] [Ring S] [MulSemiringAction G R]
  [MulSemiringAction G S]

/-- If `ι : R →+* S` is injective and `G`-equivariant, `φS : S →+* S` is injective, `G`-equivariant,
intertwines `φR` via `φS.comp ι = ι.comp φR` with `Set.range φS ⊆ Set.range ι`, and `φR` maps
`FixedPoints.subring R G` surjectively onto itself, then `FixedPoints.subring S G` equals the image
of `FixedPoints.subring R G` under `ι`. -/
theorem map_fixedPoints_subring_eq_of_range_subset (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G)) :
    (FixedPoints.subring R G).map ι = FixedPoints.subring S G := by
  ext s
  simp only [Subring.mem_map, FixedPoints.mem_subring]
  constructor
  · rintro ⟨r, hr, rfl⟩ g
    rw [← hι_smul, hr g]
  · intro hs
    obtain ⟨r, hr⟩ := hrange ⟨s, rfl⟩
    have hrG : r ∈ FixedPoints.subring R G := fun g ↦
      hι (by rw [hι_smul, hr, ← hφS_smul, hs g])
    obtain ⟨y, hyG, hy⟩ := hsurj hrG
    refine ⟨y, hyG, hφS_inj ?_⟩
    simpa [hy, hr] using RingHom.congr_fun hcomm y

/-- The canonical ring isomorphism `FixedPoints.subring R G ≃+* FixedPoints.subring S G` induced by
`ι` when a `G`-equivariant injective endomorphism `φS` factors through `ι` and `φR` is surjective
on `FixedPoints.subring R G`. -/
noncomputable def fixedPointsSubringEquivOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G)) :
    FixedPoints.subring R G ≃+* FixedPoints.subring S G :=
  (Subring.equivMapOfInjective (FixedPoints.subring R G) ι hι).trans
    (RingEquiv.subringCongr
      (ι.map_fixedPoints_subring_eq_of_range_subset hι hι_smul hcomm hφS_inj hφS_smul hrange hsurj))

/-- Coercing `ι.fixedPointsSubringEquivOfRangeSubset ... x` to `S` gives `ι x`. -/
@[simp]
theorem coe_fixedPointsSubringEquivOfRangeSubset_apply (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G))
    (x : FixedPoints.subring R G) :
    (ι.fixedPointsSubringEquivOfRangeSubset hι hι_smul hcomm hφS_inj hφS_smul hrange hsurj x :
      S) = ι x := by
  rfl

/-- Applying `ι` to the inverse of `ι.fixedPointsSubringEquivOfRangeSubset` recovers the element of
`S`. -/
@[simp]
theorem map_fixedPointsSubringEquivOfRangeSubset_symm_apply (ι : R →+* S)
    (hι : Function.Injective ι) (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G))
    (y : FixedPoints.subring S G) :
    ι ((ι.fixedPointsSubringEquivOfRangeSubset hι hι_smul hcomm hφS_inj hφS_smul hrange
      hsurj).symm y) = y := by
  rw [← ι.coe_fixedPointsSubringEquivOfRangeSubset_apply hι hι_smul hcomm hφS_inj hφS_smul
      hrange hsurj, RingEquiv.apply_symm_apply]

end RingHom
