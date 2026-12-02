/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OpenSubgroup.Quotient
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.GroupTheory.Coset.Basic

/-!
# Orbital integrals on open-subgroup quotients as Kloosterman-type sums

Let `G` be a separable group with separately continuous multiplication, an open subgroup
`K : Subgroup G`, a subgroup `U : Subgroup G`, and a left-invariant measure `μ`. For right-`K`-
invariant functions `χ₁, χ₂ : G → A` supported in `(U : Set G) * K` (with values in a
finite-dimensional real non-unital normed ring `A`) and `s ∈ Subgroup.normalizer (K : Set G)`:

* `MeasureTheory.integral_mul_inv_eq_measureReal_smul_tsum_quotientGroup_prod_of_isOpen`: the
  orbital integral `∫ y, χ₁ (y * s⁻¹) * χ₂ (x⁻¹ * y) ∂μ` equals `μ.real K` times the
  Kloosterman-type sum over `(w, w') ∈ (U ⧸ (K ∩ U)) × (U ⧸ (K ∩ U))` satisfying
  `s⁻¹ * (w⁻¹ * x * w') ∈ K` of `χ₁ w * χ₂ w'`.
* `MeasureTheory.integral_mul_inv_mul_inv_eq_measureReal_smul_tsum_quotientGroup_prod_of_isOpen`:
  when `μ` is also right-invariant and `s⁻¹ * a * b⁻¹ ∈ K`, the right-translated orbital integral
  `∫ y, χ₁ (y * a⁻¹) * χ₂ (x⁻¹ * y * b⁻¹) ∂μ` equals the same Kloosterman-type sum at `s`.

## Provenance

Adapted from `New.Floors.PlaceData.tsum_extendedBesselChar_mul_star_extendedBesselChar` and
`New.Floors.IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply` in
`src/New/Spanning/MainTerm/KloostermanSum.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
from `ℂ`, second-countable Borel groups, and finite Bessel functions to arbitrary finite-dimensional
real non-unital normed rings, separable `OpensMeasurableSpace` groups with separately continuous
multiplication, and arbitrary right-`K`-invariant functions supported in `(U : Set G) * K`.
-/

public section

open MeasureTheory Measure Set TopologicalSpace
open scoped Pointwise

namespace MeasureTheory

section OrbitalKloosterman

/-- Two cosets in `U ⧸ (K ∩ U)` whose chosen representatives lie in the same left coset of `K`
in `G` are equal. -/
private theorem eq_of_out_inv_mul_out_mem {G : Type*} [Group G] {K U : Subgroup G}
    {w₁ w₂ : U ⧸ K.subgroupOf U} (h : (w₁.out : G)⁻¹ * (w₂.out : G) ∈ K) : w₁ = w₂ := by
  rwa [← w₁.out_eq', ← w₂.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]

/-- If `y ∈ U * K`, then `y` lies in `w.out * K` for some coset `w : U ⧸ (K ∩ U)`. -/
private theorem exists_out_inv_mul_mem {G : Type*} [Group G] {K U : Subgroup G} {y : G}
    (hy : y ∈ (U : Set G) * K) : ∃ w : U ⧸ K.subgroupOf U, (w.out : G)⁻¹ * y ∈ K := by
  obtain ⟨u, hu, k, hk, rfl⟩ := Set.mem_mul.mp hy
  obtain ⟨⟨c, hc⟩, hout⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf U) ⟨u, hu⟩
  refine ⟨(⟨u, hu⟩ : U), ?_⟩
  have hval : (((⟨u, hu⟩ : U) : U ⧸ K.subgroupOf U).out : G) = u * c :=
    congrArg Subtype.val hout
  rw [hval, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact K.mul_mem (K.inv_mem hc) hk

/-- A right-`K`-invariant function takes equal values at elements in the same left coset of `K`. -/
private theorem eq_of_inv_mul_mem {G α : Type*} [Group G] {K : Subgroup G} {χ : G → α}
    (hχ : ∀ y : G, ∀ k ∈ K, χ (y * k) = χ y) {y z : G} (hyz : y⁻¹ * z ∈ K) : χ z = χ y := by
  simpa [mul_inv_cancel_left] using hχ y _ hyz

/-- For `s` normalizing `K`, `s⁻¹ * z ∈ K ↔ z * s⁻¹ ∈ K`. -/
private theorem inv_mul_mem_iff_mul_inv_mem {G : Type*} [Group G] {K : Subgroup G} {s : G}
    (hs : s ∈ Subgroup.normalizer (K : Set G)) (z : G) : s⁻¹ * z ∈ K ↔ z * s⁻¹ ∈ K := by
  simpa [← mul_assoc] using Subgroup.mem_normalizer_iff.mp hs (s⁻¹ * z)

/-- Reindexing of a coset sum `∑' q : G ⧸ K, χ₁ (q.out * s⁻¹) * χ₂ (x⁻¹ * q.out)` as a
Kloosterman-type sum over `(U ⧸ (K ∩ U)) × (U ⧸ (K ∩ U))` when `χ₁, χ₂` are right-`K`-invariant
and supported in `(U : Set G) * K`, and `s ∈ Subgroup.normalizer (K : Set G)`. -/
private theorem tsum_quotient_mul_inv_eq_tsum_prod {G A : Type*} [Group G]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] {K U : Subgroup G} {χ₁ χ₂ : G → A}
    (hχ₁ : ∀ y : G, ∀ k ∈ K, χ₁ (y * k) = χ₁ y) (hχ₂ : ∀ y : G, ∀ k ∈ K, χ₂ (y * k) = χ₂ y)
    (hsupp₁ : Function.support χ₁ ⊆ (U : Set G) * K)
    (hsupp₂ : Function.support χ₂ ⊆ (U : Set G) * K)
    (x : G) {s : G} (hs : s ∈ Subgroup.normalizer (K : Set G)) :
    ∑' q : G ⧸ K, χ₁ (q.out * s⁻¹) * χ₂ (x⁻¹ * q.out) =
      ∑' w : (U ⧸ K.subgroupOf U) × (U ⧸ K.subgroupOf U), (open scoped Classical in
        if s⁻¹ * ((w.1.out : G)⁻¹ * x * (w.2.out : G)) ∈ K then
          χ₁ (w.1.out : G) * χ₂ (w.2.out : G) else 0) := by
  classical
  refine tsum_eq_tsum_of_ne_zero_bij (fun w ↦ (x * (w.val.2.out : G) : G ⧸ K)) ?_ ?_ ?_
  · rintro ⟨⟨w₁, w₁'⟩, hw₁⟩ ⟨⟨w₂, w₂'⟩, hw₂⟩ heq
    have hw' : w₁' = w₂' :=
      eq_of_out_inv_mul_out_mem (by simpa [mul_assoc] using QuotientGroup.eq.1 heq)
    subst hw'
    simp only [Function.mem_support, ite_ne_right_iff, inv_mul_mem_iff_mul_inv_mem hs] at hw₁ hw₂
    exact Subtype.ext (Prod.ext (eq_of_out_inv_mul_out_mem (by
      simpa [mul_assoc] using K.mul_mem hw₁.1 (K.inv_mem hw₂.1))) (Eq.refl _))
  · intro q hq
    obtain ⟨w, hleft⟩ := exists_out_inv_mul_mem (hsupp₁ (left_ne_zero_of_mul (by exact hq)))
    obtain ⟨w', hright⟩ := exists_out_inv_mul_mem (hsupp₂ (right_ne_zero_of_mul (by exact hq)))
    have hcond : s⁻¹ * ((w.out : G)⁻¹ * x * (w'.out : G)) ∈ K := by
      rw [← mul_assoc, ← inv_mul_mem_iff_mul_inv_mem hs] at hleft
      simpa [mul_assoc] using K.mul_mem hleft (K.inv_mem hright)
    refine ⟨⟨(w, w'), ?_⟩,
      (QuotientGroup.eq.2 (by simpa [mul_assoc] using hright)).trans q.out_eq'⟩
    rwa [Function.mem_support, ite_eq_left hcond, ← eq_of_inv_mul_mem hχ₁ hleft,
      ← eq_of_inv_mul_mem hχ₂ hright]
  · rintro ⟨⟨w, w'⟩, hw⟩
    have hcond : s⁻¹ * ((w.out : G)⁻¹ * x * (w'.out : G)) ∈ K := (ite_ne_right_iff.1 hw).1
    have hright : (w'.out : G)⁻¹ * (x⁻¹ * ((x * (w'.out : G) : G) : G ⧸ K).out) ∈ K := by
      simpa [mul_assoc] using QuotientGroup.eq.1 ((x * (w'.out : G) : G) : G ⧸ K).out_eq'.symm
    have hleft : (w.out : G)⁻¹ * (((x * (w'.out : G) : G) : G ⧸ K).out * s⁻¹) ∈ K := by
      rw [← mul_assoc, ← inv_mul_mem_iff_mul_inv_mem hs]
      simpa [mul_assoc] using K.mul_mem hcond hright
    rw [ite_eq_left hcond, eq_of_inv_mul_mem hχ₁ hleft, eq_of_inv_mul_mem hχ₂ hright]

variable {G A : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [SeparableSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant] [NonUnitalNormedRing A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A]

/-- **Orbital integral as a Kloosterman-type sum.** Let `μ` be a left-invariant measure on a
separable group `G` with separately continuous multiplication, `K ≤ G` an open subgroup, `U ≤ G`
a subgroup, and `s ∈ Subgroup.normalizer (K : Set G)`. For right-`K`-invariant functions
`χ₁, χ₂ : G → A` supported in `(U : Set G) * K`, the orbital integral
`∫ y, χ₁ (y * s⁻¹) * χ₂ (x⁻¹ * y) ∂μ` equals `μ.real K` times the sum over
`(w, w') ∈ (U ⧸ (K ∩ U)) × (U ⧸ (K ∩ U))` with `s⁻¹ * (w⁻¹ * x * w') ∈ K` of `χ₁ w * χ₂ w'`. -/
theorem integral_mul_inv_eq_measureReal_smul_tsum_quotientGroup_prod_of_isOpen {K U : Subgroup G}
    (hK : IsOpen (K : Set G)) {χ₁ χ₂ : G → A}
    (hχ₁ : ∀ y : G, ∀ k ∈ K, χ₁ (y * k) = χ₁ y)
    (hχ₂ : ∀ y : G, ∀ k ∈ K, χ₂ (y * k) = χ₂ y)
    (hsupp₁ : Function.support χ₁ ⊆ (U : Set G) * K)
    (hsupp₂ : Function.support χ₂ ⊆ (U : Set G) * K)
    (x : G) {s : G} (hs : s ∈ Subgroup.normalizer (K : Set G)) :
    ∫ y : G, χ₁ (y * s⁻¹) * χ₂ (x⁻¹ * y) ∂μ =
      μ.real K • ∑' w : (U ⧸ K.subgroupOf U) × (U ⧸ K.subgroupOf U),
        (open scoped Classical in
          if s⁻¹ * ((w.1.out : G)⁻¹ * x * (w.2.out : G)) ∈ K then
            χ₁ (w.1.out : G) * χ₂ (w.2.out : G)
          else 0) := by
  have hinv : ∀ y : G, ∀ k ∈ K,
      χ₁ (y * k * s⁻¹) * χ₂ (x⁻¹ * (y * k)) = χ₁ (y * s⁻¹) * χ₂ (x⁻¹ * y) := by
    intro y k hk
    have hk' : s * k * s⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp hs k).1 hk
    have h1 : χ₁ (y * k * s⁻¹) = χ₁ (y * s⁻¹) := by
      simpa [mul_assoc] using hχ₁ (y * s⁻¹) (s * k * s⁻¹) hk'
    have h2 : χ₂ (x⁻¹ * (y * k)) = χ₂ (x⁻¹ * y) := by
      simpa [mul_assoc] using hχ₂ (x⁻¹ * y) k hk
    rw [h1, h2]
  rw [integral_eq_measureReal_smul_tsum_quotientGroup_of_isOpen hK hinv,
    tsum_quotient_mul_inv_eq_tsum_prod hχ₁ hχ₂ hsupp₁ hsupp₂ x hs]

/-- **Right-translated orbital integral as a Kloosterman-type sum.** When `μ` is also
right-invariant and `s⁻¹ * a * b⁻¹ ∈ K` with `s ∈ Subgroup.normalizer (K : Set G)`, the translated
orbital integral `∫ y, χ₁ (y * a⁻¹) * χ₂ (x⁻¹ * y * b⁻¹) ∂μ` equals the same Kloosterman-type sum
at `s`. -/
theorem integral_mul_inv_mul_inv_eq_measureReal_smul_tsum_quotientGroup_prod_of_isOpen
    [μ.IsMulRightInvariant] {K U : Subgroup G} (hK : IsOpen (K : Set G)) {χ₁ χ₂ : G → A}
    (hχ₁ : ∀ y : G, ∀ k ∈ K, χ₁ (y * k) = χ₁ y)
    (hχ₂ : ∀ y : G, ∀ k ∈ K, χ₂ (y * k) = χ₂ y)
    (hsupp₁ : Function.support χ₁ ⊆ (U : Set G) * K)
    (hsupp₂ : Function.support χ₂ ⊆ (U : Set G) * K)
    (x : G) {s a b : G} (hs : s ∈ Subgroup.normalizer (K : Set G)) (hab : s⁻¹ * a * b⁻¹ ∈ K) :
    ∫ y : G, χ₁ (y * a⁻¹) * χ₂ (x⁻¹ * y * b⁻¹) ∂μ =
      μ.real K • ∑' w : (U ⧸ K.subgroupOf U) × (U ⧸ K.subgroupOf U),
        (open scoped Classical in
          if s⁻¹ * ((w.1.out : G)⁻¹ * x * (w.2.out : G)) ∈ K then
            χ₁ (w.1.out : G) * χ₂ (w.2.out : G)
          else 0) := by
  have hshift : ∫ y : G, χ₁ (y * a⁻¹) * χ₂ (x⁻¹ * y * b⁻¹) ∂μ =
      ∫ y : G, χ₁ (y * b * a⁻¹) * χ₂ (x⁻¹ * y) ∂μ := by
    rw [← integral_mul_right_eq_self _ b]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hcongr : ∀ y : G, χ₁ (y * b * a⁻¹) = χ₁ (y * s⁻¹) := fun y ↦ by
    have hk : s * (s⁻¹ * a * b⁻¹)⁻¹ * s⁻¹ ∈ K :=
      (Subgroup.mem_normalizer_iff.mp hs _).1 (K.inv_mem hab)
    simpa [mul_assoc] using hχ₁ (y * s⁻¹) _ hk
  rw [hshift]
  simp_rw [hcongr]
  exact integral_mul_inv_eq_measureReal_smul_tsum_quotientGroup_prod_of_isOpen hK hχ₁ hχ₂ hsupp₁
    hsupp₂ x hs

end OrbitalKloosterman

end MeasureTheory
