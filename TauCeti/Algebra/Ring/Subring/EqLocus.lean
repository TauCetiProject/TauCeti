/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Maps between fixed subrings of ring endomorphisms

A ring homomorphism intertwining two ring endomorphisms restricts to their fixed subrings.

Let `ι : R →+* S` and `ψ : S →+* R` be ring homomorphisms factoring two ring endomorphisms as
`φS = ι.comp ψ` and `φR = ψ.comp ι` (for example, the comparison map `ι : B_cris →+* B_max`
and Frobenius factorization `ψ : B_max →+* B_cris` of Fontaine's and Colmez's `p`-adic period
rings). Then `ι` and `ψ` restrict to inverse ring isomorphisms
`RingHom.eqLocusIdEquivOfFactor : RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)` and
identify `(RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S)`
(`RingHom.map_eqLocus_id_eq_of_factor`), with no injectivity hypothesis on `ι`.

As a consequence, when `ι : R →+* S` is injective, intertwines `φR` and `φS`
(`φS.comp ι = ι.comp φR`), and satisfies `Set.range φS ⊆ Set.range ι`, lifting `φS` through `ι`
produces such a factorization `ψ`, yielding `RingHom.map_eqLocus_id_eq_of_range_subset` and
`RingHom.eqLocusIdEquivOfRangeSubset`.

## Main definitions

* `RingHom.restrictEqLocusOfComm`: the restriction of an intertwining homomorphism to fixed
  subrings.
* `RingHom.eqLocusIdEquivOfFactor`: the canonical ring isomorphism
  `RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)` from `ι.comp ψ = φS` and
  `ψ.comp ι = φR`.
* `RingHom.eqLocusIdEquivOfRangeSubset`: the canonical ring isomorphism
  `RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)` from an injective `ι` with
  `Set.range φS ⊆ Set.range ι`.

## Main results

* `RingHom.coe_restrictEqLocusOfComm`: coercion of a restricted homomorphism's value to `S`
  recovers the original homomorphism's value.
* `RingHom.coe_eqLocusIdEquivOfFactor_apply`, `RingHom.coe_eqLocusIdEquivOfFactor_symm_apply`:
  coercion of `eqLocusIdEquivOfFactor` and its inverse to `S` and `R`.
* `RingHom.map_eqLocus_id_eq_of_factor`:
  `(RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S)` from `ι.comp ψ = φS` and
  `ψ.comp ι = φR`.
* `RingHom.map_eqLocus_id_eq_of_range_subset`,
  `RingHom.coe_eqLocusIdEquivOfRangeSubset_apply`,
  `RingHom.map_eqLocusIdEquivOfRangeSubset_symm_apply`:
  the range-inclusion specialization derived from `eqLocusIdEquivOfFactor`.

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994).
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

namespace RingHom

variable {R S : Type*} [Ring R] [Ring S]

variable {σ : R →+* R} {τ : S →+* S} in
/-- Restrict an intertwining homomorphism to the fixed subrings. -/
-- Keep restriction reducible for the scalar actions on kernels and quotients.
@[expose]
def restrictEqLocusOfComm (f : R →+* S) (h : f.comp σ = τ.comp f) :
    σ.eqLocus (RingHom.id R) →+* τ.eqLocus (RingHom.id S) :=
  f.restrict (σ.eqLocus (RingHom.id R)) (τ.eqLocus (RingHom.id S)) fun x (hx : σ x = x) ↦
    (RingHom.congr_fun h x).symm.trans (congrArg f hx)

variable {σ : R →+* R} {τ : S →+* S} in
/-- Restriction to fixed subrings acts by the original homomorphism. -/
@[simp] theorem coe_restrictEqLocusOfComm (f : R →+* S) (h : f.comp σ = τ.comp f)
    (a : σ.eqLocus (RingHom.id R)) : (restrictEqLocusOfComm f h a : S) = f a.val := (rfl)

/-- If `ι : R →+* S` and `ψ : S →+* R` factor two ring endomorphisms as `φS = ι.comp ψ` and
`φR = ψ.comp ι`, then `ι` and `ψ` restrict to inverse ring isomorphisms between the fixed subrings
`φR.eqLocus (RingHom.id R)` and `φS.eqLocus (RingHom.id S)`. No injectivity hypothesis is needed. -/
def eqLocusIdEquivOfFactor (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR) :
    RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S) where
  toFun y := ⟨ι y, by
    have hy : ψ (ι y) = y := by simpa [← hψι] using y.property
    simpa [← hιψ] using congrArg ι hy⟩
  invFun x := ⟨ψ x, by
    have hx : ι (ψ x) = x := by simpa [← hιψ] using x.property
    simpa [← hψι] using congrArg ψ hx⟩
  left_inv y := Subtype.ext (by simpa [← hψι] using y.property)
  right_inv x := Subtype.ext (by simpa [← hιψ] using x.property)
  map_mul' _ _ := Subtype.ext (map_mul ι _ _)
  map_add' _ _ := Subtype.ext (map_add ι _ _)

/-- Coercion of `ι.eqLocusIdEquivOfFactor ψ hιψ hψι y` to `S` is `ι y`. -/
@[simp]
theorem coe_eqLocusIdEquivOfFactor_apply (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR)
    (y : RingHom.eqLocus φR (.id R)) :
    (ι.eqLocusIdEquivOfFactor ψ hιψ hψι y : S) = ι y := by
  simp [eqLocusIdEquivOfFactor]

/-- Coercion of `(ι.eqLocusIdEquivOfFactor ψ hιψ hψι).symm x` to `R` is `ψ x`. -/
@[simp]
theorem coe_eqLocusIdEquivOfFactor_symm_apply (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR)
    (x : RingHom.eqLocus φS (.id S)) :
    ((ι.eqLocusIdEquivOfFactor ψ hιψ hψι).symm x : R) = ψ x := by
  simp [eqLocusIdEquivOfFactor]

/-- Under `ι.comp ψ = φS` and `ψ.comp ι = φR`, the image of `φR.eqLocus (RingHom.id R)` under `ι`
equals `φS.eqLocus (RingHom.id S)`. -/
theorem map_eqLocus_id_eq_of_factor (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR) :
    (RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S) := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact (ι.eqLocusIdEquivOfFactor ψ hιψ hψι ⟨y, hy⟩).property
  · exact ⟨_, ((ι.eqLocusIdEquivOfFactor ψ hιψ hψι).symm ⟨x, hx⟩).property,
      congrArg Subtype.val ((ι.eqLocusIdEquivOfFactor ψ hιψ hψι).apply_symm_apply ⟨x, hx⟩)⟩

private noncomputable def factorOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    {φS : S →+* S} (hrange : Set.range φS ⊆ Set.range ι) : S →+* R :=
  (RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩).symm.toRingHom.comp
    (φS.codRestrict ι.range fun s ↦ hrange ⟨s, rfl⟩)

private theorem comp_factorOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    {φS : S →+* S} (hrange : Set.range φS ⊆ Set.range ι) :
    ι.comp (ι.factorOfRangeSubset hι hrange) = φS :=
  RingHom.ext fun s ↦ congrArg Subtype.val <|
    (RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩).apply_symm_apply
      (φS.codRestrict ι.range (fun s ↦ hrange ⟨s, rfl⟩) s)

private theorem factorOfRangeSubset_comp (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    (ι.factorOfRangeSubset hι hrange).comp ι = φR :=
  RingHom.ext fun r ↦ hι <|
    (RingHom.congr_fun (ι.comp_factorOfRangeSubset hι hrange) (ι r)).trans
      (RingHom.congr_fun hcomm r)

/-- If `ι : R →+* S` is injective, intertwines `φR : R →+* R` with `φS : S →+* S`, and satisfies
`Set.range φS ⊆ Set.range ι`, then the `φS`-fixed subring of `S` equals the image under `ι` of the
`φR`-fixed subring of `R`. -/
theorem map_eqLocus_id_eq_of_range_subset (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    (RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S) :=
  ι.map_eqLocus_id_eq_of_factor (ι.factorOfRangeSubset hι hrange)
    (ι.comp_factorOfRangeSubset hι hrange) (ι.factorOfRangeSubset_comp hι hcomm hrange)

/-- The canonical ring isomorphism `RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)`
induced by an injective `ι : R →+* S` intertwining `φR` and `φS` with
`Set.range φS ⊆ Set.range ι`. -/
noncomputable def eqLocusIdEquivOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S) :=
  ι.eqLocusIdEquivOfFactor (ι.factorOfRangeSubset hι hrange)
    (ι.comp_factorOfRangeSubset hι hrange) (ι.factorOfRangeSubset_comp hι hcomm hrange)

/-- Coercing `ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange x` to `S` gives `ι x`. -/
@[simp]
theorem coe_eqLocusIdEquivOfRangeSubset_apply (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (x : RingHom.eqLocus φR (.id R)) :
    (ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange x : S) = ι x :=
  ι.coe_eqLocusIdEquivOfFactor_apply _ _ _ x

/-- Applying `ι` to the inverse of `ι.eqLocusIdEquivOfRangeSubset` recovers the element of `S`. -/
@[simp]
theorem map_eqLocusIdEquivOfRangeSubset_symm_apply (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (y : RingHom.eqLocus φS (.id S)) :
    ι ((ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange).symm y) = y := by
  rw [← ι.coe_eqLocusIdEquivOfRangeSubset_apply hι hcomm hrange, RingEquiv.apply_symm_apply]

end RingHom
