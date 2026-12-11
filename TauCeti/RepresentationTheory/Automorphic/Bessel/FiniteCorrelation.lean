/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Coset.Basic
public import TauCeti.Algebra.Group.Subgroup.Inflate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.GroupTheory.Coset.Basic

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
  WithLp.toLp 2 <| Quotient.lift (fun a : Z ↦ H.inflateSubgroup χ Circle.coeHom (y * (a : G)))
    fun a b hab ↦ by
      have hm : (a : G)⁻¹ * b ∈ N := by
        simpa only [QuotientGroup.leftRel_apply, mem_subgroupOf, Subgroup.coe_mul,
          Subgroup.coe_inv] using hab
      let k : H := ⟨(a : G)⁻¹ * b, hN hm⟩
      have hk : k ∈ χ.ker := hχ hm
      have he : y * (b : G) = y * (a : G) * (k : G) := by simp [k, mul_assoc]
      rw [he, inflateSubgroup_mul_right_of_mem_ker hk]

/-- Evaluate a Bessel coordinate using any representative of its coset. -/
@[simp] theorem finiteBesselVector_mk (χ : H →* Circle) (hN : N ≤ H)
    (hχ : N.subgroupOf H ≤ χ.ker) (y : G) (a : Z) :
    χ.finiteBesselVector hN hχ Z y (QuotientGroup.mk a) =
      H.inflateSubgroup χ Circle.coeHom (y * (a : G)) := (rfl)

/-- Evaluate a Bessel coordinate at an arbitrary coset using its chosen representative. -/
theorem finiteBesselVector_apply (χ : H →* Circle) (hN : N ≤ H)
    (hχ : N.subgroupOf H ≤ χ.ker) (y : G) (a : Z ⧸ N.subgroupOf Z) :
    χ.finiteBesselVector hN hχ Z y a = H.inflateSubgroup χ Circle.coeHom (y * (a.out : G)) := by
  rw [← finiteBesselVector_mk χ hN hχ y a.out, QuotientGroup.out_eq']

/-- The conjugacy summand used to unfold a Bessel correlation is constant on the left cosets
in the character subgroup. -/
private theorem besselSummand_inv_mul (χ : H →* Circle) (x z : G) (k : H) (hk : (k : G) ∈ Z) :
    (Z : Set G).indicator (fun g ↦ H.inflateSubgroup χ Circle.coeHom (g * x * g⁻¹))
        ((k : G)⁻¹ * z) =
      (Z : Set G).indicator (fun g ↦ H.inflateSubgroup χ Circle.coeHom (g * x * g⁻¹)) z := by
  have hm := Z.mul_mem_cancel_left (Z.inv_mem hk) (y := z)
  by_cases hz : z ∈ Z
  · rw [Set.indicator_of_mem (hm.mpr hz), Set.indicator_of_mem hz]
    simpa only [Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc] using
      H.inflateSubgroup_conj Circle.coeHom k⁻¹ (z * x * z⁻¹)
  · rw [Set.indicator_of_notMem (mt hm.mp hz), Set.indicator_of_notMem hz]

/-- The conjugacy summand on the character subgroup's quotient. For the coset represented by
`b`, retain the translated point `b⁻¹ * y` only when it belongs to `Z`, and evaluate the
zero-extended character on `x` conjugated by that point. -/
def besselConjugacyTerm (χ : H →* Circle) (hNZ : N ⊓ H ≤ Z) (y x : G) :
    H ⧸ N.subgroupOf H → ℂ :=
  Quotient.lift (fun b : H ↦
    (Z : Set G).indicator (fun z ↦ H.inflateSubgroup χ Circle.coeHom (z * x * z⁻¹))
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
      (Z : Set G).indicator (fun z ↦ H.inflateSubgroup χ Circle.coeHom (z * x * z⁻¹))
        ((b : G)⁻¹ * y) := (rfl)

/-- Evaluate the conjugacy summand at an arbitrary coset using its chosen representative. -/
theorem besselConjugacyTerm_apply (χ : H →* Circle) (hNZ : N ⊓ H ≤ Z)
    (y x : G) (b : H ⧸ N.subgroupOf H) :
    χ.besselConjugacyTerm hNZ y x b =
      (Z : Set G).indicator (fun z ↦ H.inflateSubgroup χ Circle.coeHom (z * x * z⁻¹))
        ((b.out : G)⁻¹ * y) := by
  rw [← besselConjugacyTerm_mk χ hNZ y x b.out, QuotientGroup.out_eq']

-- Replacing a representative by `out` only multiplies it on the right by a level element.
private theorem besselCoord_out_mem_iff (hNH : N ⊓ Z ≤ H) (y : G) (a : Z) :
    y * ((QuotientGroup.mk a : Z ⧸ N.subgroupOf Z).out : G) ∈ H ↔ y * (a : G) ∈ H := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf Z) a
  have hkH : ((k : Z) : G) ∈ H := hNH ⟨k.property, k.val.property⟩
  rw [hk]
  simp only [Subgroup.coe_mul, ← mul_assoc, H.mul_mem_cancel_right hkH]

private theorem besselTerm_out_mem_iff (hNZ : N ⊓ H ≤ Z) (y : G) (b : H) :
    ((QuotientGroup.mk b : H ⧸ N.subgroupOf H).out : G)⁻¹ * y ∈ Z ↔ (b : G)⁻¹ * y ∈ Z := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) b
  have hkZ : ((k : H) : G) ∈ Z := hNZ ⟨k.property, k.val.property⟩
  rw [hk]
  simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc, Z.mul_mem_cancel_left (Z.inv_mem hkZ)]

private theorem besselForward_mem (hNZ : N ⊓ H ≤ Z) (y : G) (a : Z) (u : H)
    (hu : (u : G) = y * (a : G)) :
    ((QuotientGroup.mk u : H ⧸ N.subgroupOf H).out : G)⁻¹ * y ∈ Z := by
  rw [besselTerm_out_mem_iff hNZ, hu]
  simp [mul_assoc]

-- The two coordinates have the same unit phase, so only the conjugacy term remains.
private theorem besselCorrelation_term (χ : H →* Circle) (hNZ : N ⊓ H ≤ Z) (y x : G)
    (a : Z) (u : H) (hu : (u : G) = y * (a : G)) :
    H.inflateSubgroup χ Circle.coeHom (y * x * (a : G)) *
      conj (H.inflateSubgroup χ Circle.coeHom (y * (a : G))) =
        χ.besselConjugacyTerm hNZ y x (QuotientGroup.mk u) := by
  have hz : (u : G)⁻¹ * y = (a : G)⁻¹ := by simp [hu, mul_assoc]
  have he : y * x * (a : G) = (u : G) * ((a : G)⁻¹ * x * (a : G)) := by
    simp [hu, mul_assoc]
  have hbase : H.inflateSubgroup χ Circle.coeHom (y * (a : G)) = Circle.coeHom (χ u) := by
    rw [← hu, inflateSubgroup_of_mem u.property]
  have hunit : Circle.coeHom (χ u) * conj (Circle.coeHom (χ u)) = 1 := by
    rw [Circle.coeHom_apply (χ u), Circle.coe_mul_conj]
  rw [besselConjugacyTerm_mk, hz, Set.indicator_of_mem (Z.inv_mem a.property)]
  rw [hbase, he, H.inflateSubgroup_coe_mul Circle.coeHom]
  rw [mul_right_comm (Circle.coeHom (χ u))]
  simp only [hunit, one_mul, inv_inv]

/-- Unfold the pointwise Bessel correlation as a sum over the congruence cosets of the
character subgroup. Only the cosets whose inverse sends `y` into `Z` contribute. -/
theorem inner_finiteBesselVector (χ : H →* Circle) (hNH : N ≤ H) (hNZ : N ≤ Z)
    (hχ : N.subgroupOf H ≤ χ.ker) [Fintype (H ⧸ N.subgroupOf H)] [Fintype (Z ⧸ N.subgroupOf Z)]
    (y x : G) :
    ⟪χ.finiteBesselVector hNH hχ Z y, χ.finiteBesselVector hNH hχ Z (y * x)⟫_ℂ =
      ∑ b : H ⧸ N.subgroupOf H, χ.besselConjugacyTerm (inf_le_left.trans hNZ) y x b := by
  classical
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, finiteBesselVector_apply]
  rw [← sum_filter_of_ne (s := univ) (p := fun a : Z ⧸ N.subgroupOf Z ↦ y * (a.out : G) ∈ H),
      ← sum_filter_of_ne (s := univ) (p := fun b : H ⧸ N.subgroupOf H ↦ (b.out : G)⁻¹ * y ∈ Z)]
  · -- Left multiplication by `y` bijects the contributing cosets on the two sides.
    refine sum_bij (fun a ha ↦ QuotientGroup.mk ⟨y * (a.out : G), (mem_filter.mp ha).2⟩)
      ?_ ?_ ?_ ?_
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _, besselForward_mem (inf_le_left.trans hNZ) y a.out _ rfl⟩
    · intro a ha a' ha' he
      have hm := QuotientGroup.eq.mp he
      simp only [mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left] at hm
      exact QuotientGroup.eq_of_out_inv_mul_out_mem hm
    · intro b hb
      let v : Z := ⟨((b.out : G)⁻¹ * y)⁻¹, Z.inv_mem (mem_filter.mp hb).2⟩
      have hv : y * (v : G) = (b.out : G) := by simp [v, mul_inv_rev, inv_inv]
      have ha : QuotientGroup.mk v ∈ univ.filter fun a : Z ⧸ N.subgroupOf Z ↦
          y * (a.out : G) ∈ H := by
        rw [mem_filter, besselCoord_out_mem_iff (inf_le_left.trans hNH), hv]
        exact ⟨mem_univ _, b.out.property⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf Z) v
      let kH : N.subgroupOf H := ⟨⟨k, hNH k.property⟩, k.property⟩
      refine ⟨QuotientGroup.mk v, ha, ?_⟩
      have he : (⟨y * ((QuotientGroup.mk v : Z ⧸ N.subgroupOf Z).out : G),
          (mem_filter.mp ha).2⟩ : H) = b.out * (kH : H) := by
        apply Subtype.ext
        rw [Subtype.coe_mk, hk]
        simp only [Subgroup.coe_mul, ← mul_assoc, hv, kH]
      rw [he, QuotientGroup.mk_mul_of_mem _ kH.property, QuotientGroup.out_eq']
    · intro a ha
      exact besselCorrelation_term χ (inf_le_left.trans hNZ) y x a.out _ rfl
  · intro b _ hb
    by_contra hn
    exact hb ((besselConjugacyTerm_apply χ (inf_le_left.trans hNZ) y x b).trans
      (Set.indicator_of_notMem hn _))
  · intro a _ ha
    by_contra hn
    exact ha (by simp [hn])

end MonoidHom
