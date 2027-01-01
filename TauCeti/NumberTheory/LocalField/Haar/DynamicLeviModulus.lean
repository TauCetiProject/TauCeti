/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.DynamicParabolicModulus
public import TauCeti.Topology.Algebra.PointTopology.Dynamic.Nested
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Extension

/-!
# The modulus of parabolic subgroups of a dynamic Levi subgroup

Let `G` be an affine group over a nonarchimedean local field `K` with residue field of order `q`,
and let `λ` and `μ` be cocharacters of `G` with `P(μ)(K) ≤ P(λ)(K)` and `U(λ)(K) ≤ U(μ)(K)`. For a
reductive group `G` this is the case of two nested parabolic subgroups and their unipotent radicals.
Then `P(μ) ∩ Z(λ)` is a parabolic subgroup of the Levi subgroup `Z(λ)` of `P(λ)`, with unipotent
radical `U(μ) ∩ Z(λ)`. This file shows that conjugation by a rational point of `P(μ) ∩ Z(λ)` scales
the Haar measures of `(U(μ) ∩ Z(λ))(K)` by a power of `q`. So the square root of the modulus
character of `P(μ) ∩ Z(λ)` is defined over every ring with a chosen square root of `q`, as for
`P(λ)` and `P(μ)`.

The cocharacter `μ` is not assumed to factor through `Z(λ)`, so the result is not an instance of the
one for dynamic parabolic subgroups of the group `Z(λ)`.

## Main results

* `TauCeti.Cocharacter.exists_conjModulus_unipotent_subgroupOf_levi_eq_zpow`: the modulus of
  conjugation on `(U(μ) ∩ Z(λ))(K)` takes values in the powers of `q`.
-/

public section

open ValuativeRel TauCeti.PointTopology

namespace TauCeti.Cocharacter

universe u

variable {K H : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H] {l m : H →ₐc[K] LaurentPolynomial K}
  [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
  [Algebra.Smooth K (H ⧸ m.unipotentDefiningHopfIdeal.toIdeal)]

/-- **The modulus of the parabolic subgroup `P(μ) ∩ Z(λ)` of the Levi subgroup `Z(λ)`** takes values
in the powers of the order `q` of the residue field of `K`, for nested parabolic subgroups
`P(μ) ≤ P(λ)` with `U(λ) ≤ U(μ)`. -/
theorem exists_conjModulus_unipotent_subgroupOf_levi_eq_zpow (hP : parabolic K m ≤ parabolic K l)
    (hU : unipotent K l ≤ unipotent K m) (p : (parabolic K m).subgroupOf (levi K l)) :
    ∃ k : ℤ, ((unipotent K m).subgroupOf (levi K l)).conjModulus
      (Subgroup.inclusion (parabolic_subgroupOf_levi_le_normalizer l m) p) =
        (Nat.card 𝓀[K] : ℚ≥0) ^ k := by
  let x : parabolic K l := leviToParabolic K l p
  have hx : limitToLevi K l x = p := limitToLevi_leviToParabolic K l p.val
  have hx' : (x : WithConv (H →ₐ[K] K)) = p := coe_leviToParabolic_apply K l p.val
  have hO : IsOpenQuotientMap (limitToLevi K l) :=
    coe_continuousLimitToLevi (A := K) l ▸ isOpenQuotientMap_continuousLimitToLevi l
  -- The modulus of `P(μ)` is the product of the moduli of `P(λ)` and of `P(μ) ∩ Z(λ)`.
  have h := Subgroup.conjModulus_eq_mul (φ := limitToLevi K l) hO.continuous hO.isOpenMap
    unipotent_le_parabolic (unipotent_le_parabolic.trans hP)
    (S := (unipotent K m).subgroupOf (levi K l))
    (fun _ ↦ by rw [← continuousLimitToLevi_eq_one_iff, coe_continuousLimitToLevi])
    (fun g ↦ by rw [Subgroup.mem_subgroupOf, coe_limitToLevi_apply,
      limit_mem_iff_of_unipotent_le hU])
    (p := x) (parabolic_le_normalizer_unipotent x.property)
    (parabolic_le_normalizer_unipotent (hx' ▸ p.property))
    (hx ▸ parabolic_subgroupOf_levi_le_normalizer l m p.property)
  have hp : (⟨limitToLevi K l x, hx ▸ parabolic_subgroupOf_levi_le_normalizer l m p.property⟩ :
      Subgroup.normalizer ((unipotent K m).subgroupOf (levi K l) : Set (levi K l))) =
        Subgroup.inclusion (parabolic_subgroupOf_levi_le_normalizer l m) p := Subtype.ext hx
  have h₁ := l.conjModulus_unipotent_eq_zpow x
  have h₂ := m.conjModulus_unipotent_eq_zpow ⟨x, hx' ▸ p.property⟩
  have hq : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 :=
    (zero_lt_one.trans (one_lt_natCard_residueField (K := K) (R := ℚ≥0))).ne'
  rw [hp] at h
  exact ⟨_, (eq_div_of_mul_eq (h₁ ▸ zpow_ne_zero _ hq) ((mul_comm _ _).trans h.symm)).trans
    ((congrArg₂ (· / ·) h₂ h₁).trans (zpow_sub₀ hq _ _).symm)⟩

end TauCeti.Cocharacter
