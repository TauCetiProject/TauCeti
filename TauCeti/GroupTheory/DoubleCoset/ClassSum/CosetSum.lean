/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Finite

/-!
# Class sums of sums over cosets of the level

Let `Γ`, `K` and `J ≤ K` be subgroups of a group `G`, with `J` of finite index in `K` and
`Γ \ G / K` finite. A function `f` on `G` that is left invariant under `Γ` and right invariant
under `J` has the right `K`-invariant sum `F g = ∑ f (g * k)`, over representatives `k` of
`K ⧸ J`. This file proves that the class sum of `F` at level `K` is the class sum of `f` at level
`J`. It is the unfolding `∫_{Γ \ G / K} ∑_{k ∈ K / J} f (g k) = ∫_{Γ \ G / J} f` for the
weighted counting measures.

## Main results

* `TauCeti.doubleCosetClassSum_sum_mul_out`: the class sum at level `K` of the sum over `K ⧸ J`.

## References

The statement is that of `New.Rows.stdClassSum_tower`, used in the proof of
`New.Rows.stdClassSum_rowStabilizer_eq` in `src/New/OneLift/ComparisonOperator/OneExchange.lean` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), for arbitrary subgroups of
a group.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℚ W] {Γ J K : Subgroup G} {f : G → W}

/-- **Unfolding a class sum over the cosets of a smaller level.** Let `J ≤ K` have finite index,
let `Γ \ G / K` be finite, and let `f` be left invariant under `Γ` and right invariant under `J`.
Then the class sum at level `K` of `g ↦ ∑ q : K ⧸ J, f (g * q.out)` is the class sum of `f` at
level `J`. -/
theorem doubleCosetClassSum_sum_mul_out [Fintype (K ⧸ J.subgroupOf K)]
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)] (hJK : J ≤ K)
    (hl : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (hr : ∀ j ∈ J, ∀ g, f (g * j) = f g) :
    doubleCosetClassSum Γ K (fun g ↦ ∑ q : K ⧸ J.subgroupOf K, f (g * (q.out : K))) =
      doubleCosetClassSum Γ J f := by
  have : (J.subgroupOf K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  -- Compare both sides at the level `N`, the largest subgroup of `J` normalised by `K`.
  let N : Subgroup G := (J.subgroupOf K).normalCore.map K.subtype
  have hNJ : N ≤ J := by
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_subgroupOf.1 (Subgroup.normalCore_le _ hx)
  have hNK : N ≤ K := hNJ.trans hJK
  have hN : N.subgroupOf K = (J.subgroupOf K).normalCore :=
    Subgroup.comap_map_eq_self_of_injective K.subtype_injective _
  have : (N.subgroupOf K).Normal := hN ▸ inferInstance
  have : N.IsFiniteRelIndex K := Subgroup.isFiniteRelIndex_iff_finiteIndex.2 (hN ▸ inferInstance)
  have : N.IsFiniteRelIndex J := Subgroup.isFiniteRelIndex_of_le_right N hJK
  have : Finite (DoubleCoset.Quotient (Γ : Set G) N) := finite_doubleCoset_of_le hNK
  have hconj (k : K) : MulAut.conj (k : G)⁻¹ • N = N := by
    simpa using Subgroup.conj_smul_eq_of_conj_smul_subgroupOf_eq hNK hNK k⁻¹
      (Subgroup.Normal.conj_smul_eq_self _ _)
  -- Each translate of `f` by an element of `K` has the class sum of `f` at level `N`.
  have hterm (k : K) : doubleCosetClassSum Γ N (fun g ↦ f (g * k)) =
      N.relIndex J • doubleCosetClassSum Γ J f := by
    have : (MulAut.conj (k : G)⁻¹ • N).IsFiniteRelIndex J := by rwa [hconj]
    have h := doubleCosetClassSum_comp_mul_right hl hr (k : G) (by rwa [hconj])
    rwa [hconj] at h
  have hsum : doubleCosetClassSum Γ N (fun g ↦ ∑ q : K ⧸ J.subgroupOf K, f (g * (q.out : K))) =
      N.relIndex K • doubleCosetClassSum Γ J f := by
    have h := doubleCosetClassSum_finsetSum (Γ := Γ) (K := N) Finset.univ
      fun (q : K ⧸ J.subgroupOf K) g ↦ f (g * (q.out : K))
    simp only [hterm, Finset.sum_const, Finset.card_univ, smul_smul] at h
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Subgroup.relIndex, mul_comm,
      Subgroup.relIndex_mul_relIndex _ _ _ hNJ hJK] at h
    rw [← h]
    congr 1
    ext g
    simp
  -- The sum is right invariant under `K`, whose left translations permute the cosets of `J`.
  have hinv (k : G) (hk : k ∈ K) (g : G) :
      ∑ q : K ⧸ J.subgroupOf K, f (g * k * (q.out : K)) =
        ∑ q : K ⧸ J.subgroupOf K, f (g * (q.out : K)) := by
    simpa [finsum_eq_sum_of_fintype, mul_assoc] using
      QuotientGroup.finsum_mulLeft_eq (K := J.subgroupOf K) ⟨k, hk⟩ (fun x : K ↦ f (g * x))
        fun x j hj ↦ by simpa [mul_assoc] using hr j (Subgroup.mem_subgroupOf.1 hj) (g * x)
  rw [doubleCosetClassSum_eq_relIndex_smul_of_le (fun γ hγ g ↦ by simp only [mul_assoc, hl γ hγ])
    hinv hNK] at hsum
  have h0 : (N.relIndex K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.relIndex_ne_zero
  simp only [← Nat.cast_smul_eq_nsmul ℚ] at hsum
  exact smul_right_injective W h0 hsum

end TauCeti
