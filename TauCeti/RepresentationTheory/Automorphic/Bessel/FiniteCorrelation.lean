/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Coset.Basic
public import TauCeti.Algebra.Group.Subgroup.ExtendByZero
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Correlation of the finite Bessel vector

For a unitary character of a subgroup `H`, extend it by zero to the ambient group. Let `N`
be a common subgroup of `H` and `Z` on which the character is trivial. The finite Bessel
vector at `y` records this extension at `y * a`, with one coordinate for each coset `aN`
in `Z`. Its correlation at `y` and `y * x` unfolds into a conjugacy sum indexed by the
cosets in `H`. The ambient points `y` and `x` need not belong to either subgroup.

The coset calculation is the one behind `unipotentMass_mul_inner_besselVector` in
`New/Spanning/Frames/BesselVector.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/BesselVector.lean
-/

public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Finset

namespace MonoidHom

open Subgroup

variable {G : Type*} [Group G] {H N Z : Subgroup G}

/-- The finite Bessel vector of a zero-extended character trivial on `N`, with one coordinate
for each left coset of `N ⊓ Z` in `Z`. Inverting the representative identifies these with the
right cosets indexing the right translates of the character. -/
def finiteBesselVector (χ : H →* Circle) (hN : N ≤ H) (hχ : N.subgroupOf H ≤ χ.ker)
    (Z : Subgroup G) (y : G) : EuclideanSpace ℂ (Z ⧸ N.subgroupOf Z) :=
  WithLp.toLp 2 <| Quotient.lift (fun a : Z ↦ (Circle.coeHom.comp χ).extendByZero (y * (a : G)))
    fun a b hab ↦ by
      have hm : (a : G)⁻¹ * b ∈ N := by
        simpa only [QuotientGroup.leftRel_apply, mem_subgroupOf, Subgroup.coe_mul,
          Subgroup.coe_inv] using hab
      let k : H := ⟨(a : G)⁻¹ * b, hN hm⟩
      have hk : χ k = 1 := hχ hm
      have he : y * (b : G) = y * (a : G) * (k : G) := by simp [k, mul_assoc]
      rw [he, extendByZero_mul_coe, comp_apply, hk, map_one, mul_one]

/-- Evaluate a Bessel coordinate using any representative of its coset. -/
@[simp] theorem finiteBesselVector_mk (χ : H →* Circle) (hN : N ≤ H)
    (hχ : N.subgroupOf H ≤ χ.ker) (y : G) (a : Z) :
    χ.finiteBesselVector hN hχ Z y (QuotientGroup.mk a) =
      (Circle.coeHom.comp χ).extendByZero (y * (a : G)) := (rfl)

/-- The conjugacy summand used to unfold a Bessel correlation is constant on the left cosets
in the character subgroup. -/
private theorem besselSummand_inv_mul (χ : H →* Circle) (x z : G) (k : H) (hk : (k : G) ∈ Z) :
    (Z : Set G).indicator (fun g ↦ (Circle.coeHom.comp χ).extendByZero (g * x * g⁻¹))
        ((k : G)⁻¹ * z) =
      (Z : Set G).indicator (fun g ↦ (Circle.coeHom.comp χ).extendByZero (g * x * g⁻¹)) z := by
  have hm := Z.mul_mem_cancel_left (Z.inv_mem hk) (y := z)
  by_cases hz : z ∈ Z
  · rw [Set.indicator_of_mem (hm.mpr hz), Set.indicator_of_mem hz]
    simpa only [Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc] using
      (Circle.coeHom.comp χ).extendByZero_conj k⁻¹ (z * x * z⁻¹)
  · rw [Set.indicator_of_notMem (mt hm.mp hz), Set.indicator_of_notMem hz]

/-- The conjugacy summand on the character subgroup's quotient. For the coset represented by
`b`, retain the translated point `b⁻¹ * y` only when it belongs to `Z`, and evaluate the
zero-extended character on `x` conjugated by that point. -/
def besselConjugacyTerm (χ : H →* Circle) (hNZ : N ⊓ H ≤ Z) (y x : G) :
    H ⧸ N.subgroupOf H → ℂ :=
  Quotient.lift (fun b : H ↦
    (Z : Set G).indicator (fun z ↦ (Circle.coeHom.comp χ).extendByZero (z * x * z⁻¹))
      ((b : G)⁻¹ * y)) fun a b hab ↦ by
    let k := a⁻¹ * b
    have hn : k ∈ N.subgroupOf H := QuotientGroup.leftRel_apply.mp hab
    have hk : (k : G) ∈ Z := hNZ ⟨hn, k.property⟩
    have he : (b : G)⁻¹ * y = (k : G)⁻¹ * ((a : G)⁻¹ * y) := by simp [k, mul_assoc]
    rw [he, besselSummand_inv_mul χ x _ k hk]

/-- Evaluate the conjugacy summand using any representative of its coset. -/
@[simp] theorem besselConjugacyTerm_mk (χ : H →* Circle) (hNZ : N ⊓ H ≤ Z)
    (y x : G) (b : H) :
    χ.besselConjugacyTerm hNZ y x (QuotientGroup.mk b) =
      (Z : Set G).indicator (fun z ↦ (Circle.coeHom.comp χ).extendByZero (z * x * z⁻¹))
        ((b : G)⁻¹ * y) := (rfl)

/-- Unfold the pointwise Bessel correlation as a sum over the congruence cosets of the
character subgroup. Only the cosets whose inverse sends `y` into `Z` contribute. -/
theorem inner_finiteBesselVector (χ : H →* Circle) (hNH : N ≤ H) (hNZ : N ≤ Z)
    (hχ : N.subgroupOf H ≤ χ.ker) [Fintype (H ⧸ N.subgroupOf H)] [Fintype (Z ⧸ N.subgroupOf Z)]
    (y x : G) :
    ⟪χ.finiteBesselVector hNH hχ Z y, χ.finiteBesselVector hNH hχ Z (y * x)⟫_ℂ =
      ∑ b : H ⧸ N.subgroupOf H, χ.besselConjugacyTerm (inf_le_left.trans hNZ) y x b := by
  classical
  have hcoord (z : G) (a : Z ⧸ N.subgroupOf Z) :=
    QuotientGroup.out_eq' a ▸ finiteBesselVector_mk χ hNH hχ z a.out
  have hterm (b : H ⧸ N.subgroupOf H) :=
    QuotientGroup.out_eq' b ▸ besselConjugacyTerm_mk χ (inf_le_left.trans hNZ) y x b.out
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, hcoord, hterm]
  rw [← sum_filter_of_ne (s := univ) (p := fun a : Z ⧸ N.subgroupOf Z ↦ y * (a.out : G) ∈ H),
      ← sum_filter_of_ne (s := univ) (p := fun b : H ⧸ N.subgroupOf H ↦ (b.out : G)⁻¹ * y ∈ Z)]
  · -- Left multiplication by `y` bijects the contributing cosets on the two sides.
    refine sum_bij (fun a ha ↦ QuotientGroup.mk ⟨y * (a.out : G), (mem_filter.mp ha).2⟩)
      ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H)
        (⟨y * (a.out : G), (mem_filter.mp ha).2⟩ : H)
      rw [mem_filter, hk]
      simpa [mul_assoc] using Z.mul_mem (Z.inv_mem (hNZ k.property)) (Z.inv_mem a.out.property)
    · intro a ha a' ha' he
      have hm := QuotientGroup.eq.mp he
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' a', QuotientGroup.eq]
      simpa [mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using hm
    · intro b hb
      let v : Z := ⟨((b.out : G)⁻¹ * y)⁻¹, Z.inv_mem (mem_filter.mp hb).2⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf Z) v
      have hv : y * ((v : G) * (k : Z)) = (b.out : G) * (k : Z) := by simp [v, mul_assoc]
      have ha : QuotientGroup.mk v ∈ univ.filter fun a : Z ⧸ N.subgroupOf Z ↦
          y * (a.out : G) ∈ H := by
        rw [mem_filter, hk, Subgroup.coe_mul, hv]
        exact ⟨mem_univ _, H.mul_mem b.out.property (hNH k.property)⟩
      refine ⟨QuotientGroup.mk v, ha, ?_⟩
      rw [← QuotientGroup.out_eq' b, QuotientGroup.eq]
      simpa [mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, hk, hv, mul_assoc] using
        N.inv_mem k.property
    · intro a ha
      let u : H := ⟨y * (a.out : G), (mem_filter.mp ha).2⟩
      have hz : (u : G)⁻¹ * y = (a.out : G)⁻¹ := by simp [u, mul_assoc]
      have heq : y * x * (a.out : G) = (u : G) * ((a.out : G)⁻¹ * x * (a.out : G)) := by
        simp [u, mul_assoc]
      rw [← hterm (QuotientGroup.mk u), besselConjugacyTerm_mk, hz,
        Set.indicator_of_mem (Z.inv_mem a.out.property)]
      have hu : (Circle.coeHom.comp χ).extendByZero (y * (a.out : G)) = (χ u : ℂ) :=
        (Circle.coeHom.comp χ).extendByZero_coe u
      have hunit : Circle.coeHom (χ u) * conj (χ u : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj]
        exact (Circle.coeHom.map_mul (χ u) (χ u)⁻¹).symm.trans (by simp)
      rw [hu, heq, extendByZero_coe_mul, comp_apply, inv_inv, mul_right_comm, hunit, one_mul]
  · intro b _ hb
    by_contra hn
    exact hb (Set.indicator_of_notMem hn _)
  · intro a _ ha
    by_contra hn
    exact ha (by simp [hn])

end MonoidHom
