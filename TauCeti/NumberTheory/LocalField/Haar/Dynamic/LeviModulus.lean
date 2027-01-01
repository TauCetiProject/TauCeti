/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Dynamic.ParabolicModulus
public import TauCeti.Topology.Algebra.PointTopology.Dynamic.Nested
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Extension

/-!
# The modulus of parabolic subgroups of a dynamic Levi subgroup

Let `G` be an affine group over a nonarchimedean local field `K` with residue field of order `q`,
and let `λ` and `μ` be cocharacters of `G` with `P(μ)(K) ≤ P(λ)(K)` and `U(λ)(K) ≤ U(μ)(K)`.
Suppose that `U(λ)` and `U(μ)` are smooth, which holds if `G` is smooth. For a reductive group `G`
this is the case of two nested parabolic subgroups and their unipotent radicals, and then
`P(μ) ∩ Z(λ)` is a parabolic subgroup of the Levi subgroup `Z(λ)` of `P(λ)`, with unipotent radical
`U(μ) ∩ Z(λ)`. In general `P(μ) ∩ Z(λ)` normalizes `U(μ) ∩ Z(λ)`. This file shows that conjugation
by a rational point of `P(μ) ∩ Z(λ)` scales the Haar measures of `(U(μ) ∩ Z(λ))(K)` by a power of
`q`. So the square root of the modulus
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

/-- **The modulus of conjugation by `P(μ) ∩ Z(λ)` on `U(μ) ∩ Z(λ)`** takes values in the powers of
the order `q` of the residue field of `K`, if `P(μ) ≤ P(λ)`, `U(λ) ≤ U(μ)`, and `U(λ)` and `U(μ)`
are smooth. For a reductive group this is the modulus of a parabolic subgroup of the Levi subgroup
`Z(λ)`. -/
theorem exists_conjModulus_unipotent_subgroupOf_levi_eq_zpow (hP : parabolic K m ≤ parabolic K l)
    (hU : unipotent K l ≤ unipotent K m) (p : (parabolic K m).subgroupOf (levi K l)) :
    ∃ k : ℤ, ((unipotent K m).subgroupOf (levi K l)).conjModulus
      (Subgroup.inclusion (parabolic_subgroupOf_levi_le_normalizer l m) p) =
        (Nat.card 𝓀[K] : ℚ≥0) ^ k := by
  let x : parabolic K l := leviToParabolic K l p
  have hx : (x : WithConv (H →ₐ[K] K)) = p := coe_leviToParabolic_apply K l p
  let y : parabolic K m := ⟨p, p.property⟩
  have hO : IsOpenQuotientMap (limitToLevi K l) :=
    coe_continuousLimitToLevi (A := K) l ▸ isOpenQuotientMap_continuousLimitToLevi l
  -- The modulus of `P(μ)` is the product of the moduli of `P(λ)` and of `P(μ) ∩ Z(λ)`.
  exact Subgroup.exists_conjModulus_eq_zpow hO.continuous hO.isOpenMap
    unipotent_le_parabolic (unipotent_le_parabolic.trans hP)
    (fun _ ↦ limitToLevi_eq_one_iff.symm)
    (fun _ ↦ by rw [Subgroup.mem_subgroupOf, coe_limitToLevi_apply,
      limit_mem_iff_of_unipotent_le hU])
    (Subgroup.coe_inclusion _ x) ((Subgroup.coe_inclusion _ y).trans hx.symm)
    ((Subgroup.coe_inclusion _ p).trans (limitToLevi_leviToParabolic K l p).symm)
    ⟨_, l.conjModulus_unipotent_eq_zpow x⟩ ⟨_, m.conjModulus_unipotent_eq_zpow y⟩

end TauCeti.Cocharacter
