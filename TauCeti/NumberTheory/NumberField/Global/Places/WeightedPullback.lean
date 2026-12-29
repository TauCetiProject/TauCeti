/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import TauCeti.LinearAlgebra.Finsupp.WeightedPullback
public import TauCeti.NumberTheory.NumberField.Global.Places.LocalDegree
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Weighted pullback of integral families on global places

For a number field extension, the sum of the local degrees above each finite or infinite
place is the extension degree (`mapDomain_localDegree`). Thus weighted pullback multiplies
total degree by the extension degree and restricts to the injective map
`degreeZeroPullback` on integral families of degree zero.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §8.3, p. 37 and §10.3, p. 47.
* The domain of `TauCeti.GlobalNumberFields.integralWeight` gives the integral lattice.
-/

public section

open NumberField IsDedekindDomain Filter Filter.TendstoCofinite

namespace TauCeti.GlobalNumberFields.Place

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable (L) in
/-- The fibre over an infinite place consists of the infinite places lying over it. -/
theorem preimage_under_inr (v : InfinitePlace K) :
    (under K : Place L → Place K) ⁻¹' {Sum.inr v} = Sum.inr '' v.placesOver L := by
  ext w
  cases w <;> simp [InfinitePlace.liesOver_iff_comap_eq]

variable [NumberField L]

variable (L) in
/-- The fibre over a finite place consists of the primes of the finite places over it. -/
theorem preimage_under_inl [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    (under K : Place L → Place K) ⁻¹' {Sum.inl p} =
      (fun w : FinitePlace L ↦ Sum.inl w.maximalIdeal) '' (FinitePlace.mk p).placesOver L := by
  ext w
  cases w with
  | inr w => simp
  | inl q =>
    rw [Set.mem_preimage, Set.mem_singleton_iff, under_inl, Sum.inl.injEq,
      HeightOneSpectrum.under_eq_iff_liesOver]
    simp only [Set.mem_image, FinitePlace.mem_placesOver, Sum.inl.injEq]
    constructor
    · exact fun h ↦ ⟨FinitePlace.mk q, (FinitePlace.mk_liesOver_mk_iff q p).mpr h,
        FinitePlace.maximalIdeal_mk q⟩
    · rintro ⟨v, hv, rfl⟩
      rwa [FinitePlace.LiesOver, FinitePlace.maximalIdeal_mk] at hv

/-- Only finitely many places of a number field lie over any place of a subfield. -/
instance : TendstoCofinite (under K : Place L → Place K) := by
  apply (tendstoCofinite_iff_finite_preimage_singleton _).mpr
  rintro (p | v)
  · have : CharZero K := (algebraMap K L).charZero
    have : NumberField K := NumberField.of_tower ℚ L K
    rw [preimage_under_inl]
    exact (FinitePlace.finite_placesOver (F := L) _).image _
  · rw [preimage_under_inr]
    exact (Set.toFinite _).image _

variable (K L)

open scoped Classical in
attribute [local instance] Fintype.ofFinite in
/-- At each place of the subfield, the sum of local degrees equals the global degree. -/
theorem mapDomain_localDegree (v : Place K) :
    mapDomain (under K : Place L → Place K) (localDegree K) v = Module.finrank K L := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  rw [mapDomain_apply]
  cases v with
  | inl p =>
    have h : (finite_preimage_singleton (under K : Place L → Place K) (.inl p)).toFinset =
        ((FinitePlace.mk p).placesOver L).toFinset.image (fun w ↦ Sum.inl w.maximalIdeal) := by
      apply Finset.coe_injective
      rw [Set.Finite.coe_toFinset, Finset.coe_image, Set.coe_toFinset, preimage_under_inl]
    have hinj : Function.Injective (fun w : FinitePlace L ↦ (Sum.inl w.maximalIdeal : Place L)) :=
      Sum.inl_injective.comp FinitePlace.maximalIdeal_injective
    rw [h, Finset.sum_image hinj.injOn]
    simpa only [localDegree_inl, FinitePlace.mk_maximalIdeal] using
      FinitePlace.sum_localDegree (F := L) (FinitePlace.mk p)
  | inr v =>
    have h : (finite_preimage_singleton (under K : Place L → Place K) (.inr v)).toFinset =
        (v.placesOver L).toFinset.image Sum.inr := by
      apply Finset.coe_injective
      rw [Set.Finite.coe_toFinset, Finset.coe_image, Set.coe_toFinset, preimage_under_inr]
    rw [h, Finset.sum_image Sum.inr_injective.injOn,
      ← InfinitePlace.sum_inertiaDeg_eq_finrank K L v]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := InfinitePlace.mem_placesOver.mp (Set.mem_toFinset.mp hw)
    rw [localDegree_inr, InfinitePlace.liesOver_iff_comap_eq.mp hw']

/-- Pullback with local degrees multiplies total degree by the extension degree. -/
theorem degree_weightedPullback {R : Type*} [Semiring R] (x : Place K →₀ R) :
    Finsupp.degree (weightedPullback R (under K : Place L → Place K) (localDegree K) x) =
      (Module.finrank K L : R) * Finsupp.degree x := by
  simpa only [Finsupp.degree_apply, Finsupp.sum] using
    sum_weightedPullback R _ _ (mapDomain_localDegree K L) x

/-- Kottwitz's map on integral families of places of degree zero. -/
noncomputable def degreeZeroPullback :
    (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker →+
      (Finsupp.degree : (Place L →₀ ℤ) →+ ℤ).ker :=
  ((weightedPullback ℤ (under K : Place L → Place K) (localDegree K)).toAddMonoidHom.comp
    (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker.subtype).codRestrict _ fun x ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
        LinearMap.toAddMonoidHom_coe]
      rw [degree_weightedPullback, AddMonoidHom.mem_ker.mp x.property, mul_zero]

/-- At a place upstairs, multiply the coefficient below by the local degree. -/
@[simp] theorem degreeZeroPullback_apply
    (x : (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker) (w : Place L) :
    (degreeZeroPullback K L x).val w = (localDegree K w : ℤ) * x.val (under K w) := by
  simp [degreeZeroPullback, AddMonoidHom.codRestrict_apply]

/-- Pullback on the degree-zero integral families is injective. -/
theorem degreeZeroPullback_injective : Function.Injective (degreeZeroPullback K L) := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  have h := weightedPullback_injective ℤ (under K : Place L → Place K) (localDegree K)
    (fun v ↦ by rw [mapDomain_localDegree]; exact Module.finrank_pos)
  rw [degreeZeroPullback, AddMonoidHom.injective_codRestrict]
  exact h.comp Subtype.val_injective

end TauCeti.GlobalNumberFields.Place
