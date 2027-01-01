/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.DoubleCoset.RelPosition
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The index of a double coset of a subgroup

Let `K` be a subgroup of a group `G`. The number of left cosets of `K` in the double coset `K g K`
is the index `[K : K ∩ g K g⁻¹]`, in Lean `(ConjAct.toConjAct g • K).relIndex K`, which is `0` if
there are infinitely many. This file describes this index for a product `g h`. If it is finite for
`g` and for `h`, it is finite for `g h`. If the product of the double cosets `K g K` and `K h K` is
exact (`DoubleCoset.IsExactMul K g h`), then the indices multiply, and no finiteness is assumed.
This applies to elements normalizing `K`, to contracting elements
(`DoubleCoset.IsExactMul.of_mem_contractingSubmonoid`), and to elements of a group with a Tits
system whose lengths add (`TauCeti.TitsSystem.isExactMul_of_wordLength_mul`).

## Main results

* `QuotientGroup.eq_conjAct_smul_subgroupOf`: equality of left cosets of `K ∩ g H g⁻¹` in `K`.
* `Subgroup.isFiniteRelIndex_toConjAct_one_smul`, `Subgroup.isFiniteRelIndex_toConjAct_mul_smul`:
  the index is finite for `1`, and for `g h` if it is finite for `g` and for `h`.
* `DoubleCoset.IsExactMul.relIndex_toConjAct_mul_smul`: the index is multiplicative on exact
  products.
-/

public section

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Two elements of a subgroup `K` lie in the same left coset of `K ∩ g H g⁻¹` if and only if
conjugation by `g⁻¹` sends their quotient into `H`. -/
theorem QuotientGroup.eq_conjAct_smul_subgroupOf {H K : Subgroup G} {c : ConjAct G} {x y : K} :
    (QuotientGroup.mk x : K ⧸ (c • H).subgroupOf K) = QuotientGroup.mk y ↔
      c⁻¹ • ((x : G)⁻¹ * y) ∈ H := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    Subgroup.coe_mul, Subgroup.coe_inv]

namespace Subgroup

/-- The double coset `K · 1 · K = K` satisfies the finiteness condition for every subgroup `K`. -/
instance isFiniteRelIndex_toConjAct_one_smul (K : Subgroup G) :
    (ConjAct.toConjAct (1 : G) • K).IsFiniteRelIndex K := by
  rw [map_one, one_smul]
  infer_instance

/-- If `K ∩ g K g⁻¹` and `K ∩ h K h⁻¹` have finite index in `K`, then so does
`K ∩ (g h) K (g h)⁻¹`. -/
instance isFiniteRelIndex_toConjAct_mul_smul (K : Subgroup G) (g h : G)
    [hg : (ConjAct.toConjAct g • K).IsFiniteRelIndex K]
    [hh : (ConjAct.toConjAct h • K).IsFiniteRelIndex K] :
    (ConjAct.toConjAct (g * h) • K).IsFiniteRelIndex K := by
  rw [map_mul, mul_smul]
  refine .trans (K := ConjAct.toConjAct g • K) ⟨?_⟩ hg
  rw [relIndex_pointwise_smul]
  exact hh.relIndex_ne_zero

end Subgroup

namespace DoubleCoset.IsExactMul

open Subgroup

variable {K : Subgroup G} {g h : G}

/-- **The index is multiplicative on exact products.** If the product of the double cosets `K g K`
and `K h K` is exact, then the number of left cosets of `K` in `K g h K` is the product of the
numbers for `K g K` and `K h K`. An infinite number is counted as `0`. -/
theorem relIndex_toConjAct_mul_smul (hgh : IsExactMul K g h) :
    (ConjAct.toConjAct (g * h) • K).relIndex K =
      (ConjAct.toConjAct g • K).relIndex K * (ConjAct.toConjAct h • K).relIndex K := by
  let P := ConjAct.toConjAct g • K
  let Q := ConjAct.toConjAct (g * h) • K
  -- `K ∩ Q ⊆ P`, by the uniqueness of factorizations.
  have hle : Q ⊓ K ≤ P := fun x hx ↦ by
    have hxQ := mem_conjAct_smul_iff.1 hx.1
    refine mem_conjAct_smul_iff.2 (hgh.conj_mem x hx.2 ?_)
    exact mem_doubleCoset.2 ⟨1, one_mem K, _, hxQ, by group⟩
  -- `P ⊆ (P ∩ K) Q`, since `K g K h K` is the single double coset `K g h K`.
  have hsub : (P : Set G) ⊆ (P ⊓ K : Subgroup G) * (Q : Set G) := fun x hx ↦ by
    have hx' := mem_conjAct_smul_iff.1 hx
    obtain ⟨a, ha, b, hb, hab⟩ := mem_doubleCoset.1 (hgh.mul_subset (Set.mul_mem_mul
      (mul_mem_doubleCoset_of_mem_right (mem_doubleCoset_self K K g) hx')
      (mem_doubleCoset_self K K h)))
    have haP : a ∈ P := mem_conjAct_smul_iff.2 <| hgh.conj_mem a ha <|
      mem_doubleCoset.2 ⟨_, hx', b⁻¹, inv_mem hb, by
        rw [eq_mul_inv_iff_mul_eq, ← mul_right_inj g]
        simpa [mul_assoc] using hab.symm⟩
    refine ⟨a, ⟨haP, ha⟩, a⁻¹ * x, mem_conjAct_smul_iff.2 ?_, mul_inv_cancel_left a x⟩
    have hxb : (g * h)⁻¹ * (a⁻¹ * x) * (g * h) = b := by
      rw [← mul_right_inj (a * (g * h)), ← hab]
      group
    exact hxb ▸ hb
  have hQP : Q.relIndex P = (ConjAct.toConjAct h • K).relIndex K := by
    simp only [Q, P, map_mul, mul_smul, relIndex_pointwise_smul]
  calc Q.relIndex K = (Q ⊓ P).relIndex K := by
        rw [← inf_relIndex_right, ← inf_relIndex_right (Q ⊓ P), inf_right_comm, inf_eq_left.2 hle]
    _ = Q.relIndex (P ⊓ K) * P.relIndex K := (relIndex_inf_mul_relIndex Q P K).symm
    _ = _ := by rw [← relIndex_eq_relIndex_of_subset_mul inf_le_left hsub, hQP, mul_comm]

end DoubleCoset.IsExactMul
