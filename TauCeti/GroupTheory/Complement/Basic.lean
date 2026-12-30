/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
import TauCeti.Algebra.Group.Subgroup.Normalizer

/-!
# Coset evaluation and product laws for complement decompositions

Mathlib packages the unique product decomposition of a complement `Subgroup.IsComplement` as
`Subgroup.IsComplement.equiv` and relates complements to coset spaces via
`Subgroup.IsComplement.leftQuotientEquiv`, `Subgroup.IsComplement.rightQuotientEquiv` and, for
subgroup complements `Subgroup.IsComplement'`, the quotient isomorphism
`Subgroup.IsComplement'.QuotientMulEquiv`.

This file evaluates those quotient maps on explicit cosets in terms of `Subgroup.IsComplement.equiv`
and deduces the multiplicative and conjugation-twisted product laws for the two components of
`Subgroup.IsComplement.equiv` when the left factor is normal.

## Main results

* `Subgroup.IsComplement'.normal_left_of_le_normalizer`: a subgroup complemented by a subgroup
  normalizing it is normal in the ambient group.
* `Subgroup.IsComplement'.le_normalizer_of_le`: a subgroup `Q` normalized by a complement of the
  normal subgroup `N` is normalized by every subgroup containing `Q` and meeting `N` trivially.
* `Subgroup.IsComplement'.eq_of_le`: a complement of `N` contained in a subgroup disjoint from
  `N` is equal to it.
* `Subgroup.IsComplement.leftQuotientEquiv_mk`: `leftQuotientEquiv` sends the coset of `g` to the
  left component of `g` in `Subgroup.IsComplement.equiv`.
* `Subgroup.IsComplement.rightQuotientEquiv_symm_apply`: the inverse of `rightQuotientEquiv` sends
  an element of the transversal to its right coset.
* `Subgroup.IsComplement'.quotientMulEquiv_mk`,
  `Subgroup.IsComplement'.equiv_snd_eq_quotientMulEquiv`: `Subgroup.IsComplement'.QuotientMulEquiv`
  evaluates on a coset to the corresponding complement component of `Subgroup.IsComplement.equiv`.
* `Subgroup.IsComplement'.equiv_snd_mul`, `Subgroup.IsComplement'.equiv_fst_mul`: when `N` is
  normal and `N.IsComplement' K`, the `K`-component of `Subgroup.IsComplement.equiv` is
  multiplicative and the `N`-component satisfies the conjugation-twisted product law.
* `Subgroup.isComplement'_zpowers_of_index_eq_two`: an element of order two outside a subgroup
  of index two generates a complement of it.
* `Subgroup.exists_map_mul_eq_mul_and_map_one`: the right cosets of a subgroup have a normalized
  choice of representatives that is compatible with left multiplication.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] {N K H : Subgroup G}

/-- A subgroup complemented by a subgroup normalizing it is normal in the ambient group. -/
theorem IsComplement'.normal_left_of_le_normalizer (h : N.IsComplement' K)
    (hLE : K ≤ normalizer (N : Set G)) : N.Normal :=
  normal_of_le_normalizer_of_sup_eq_top hLE h.sup_eq_top

/-- If a complement `H` of the normal subgroup `N` normalizes `Q`, then every subgroup `K`
containing `Q` and meeting `N` trivially normalizes `Q`. -/
theorem IsComplement'.le_normalizer_of_le [N.Normal] {Q : Subgroup G}
    (hH : N.IsComplement' H) (hHQ : H ≤ normalizer (Q : Set G)) (hQK : Q ≤ K)
    (hNK : Disjoint N K) : K ≤ normalizer (Q : Set G) := by
  have key : ∀ k ∈ K, ∀ q ∈ Q, k * q * k⁻¹ ∈ Q := by
    intro k hk q hq
    obtain ⟨⟨n, h⟩, rfl⟩ := hH.surjective k
    -- Write `k = n h`; then `h q h⁻¹ ∈ Q`, and `k q k⁻¹` differs from it by an element of
    -- `N ⊓ K = ⊥`.
    have hq' : (h : G) * q * (h : G)⁻¹ ∈ Q := (mem_normalizer_iff.mp (hHQ h.property) q).mp hq
    have hmemN : (n : G) * h * q * (n * h : G)⁻¹ * ((h : G) * q * (h : G)⁻¹)⁻¹ ∈ N := by
      have := (inferInstance : N.Normal).conj_mem _ (N.inv_mem n.property) ((h : G) * q * h⁻¹)
      simpa [mul_assoc] using N.mul_mem n.property this
    have hmemK : (n : G) * h * q * (n * h : G)⁻¹ * ((h : G) * q * (h : G)⁻¹)⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem (K.mul_mem hk (hQK hq)) (K.inv_mem hk)) (K.inv_mem (hQK hq'))
    rw [disjoint_def.mp hNK hmemN hmemK |> mul_inv_eq_one.mp]
    exact hq'
  intro k hk
  refine mem_normalizer_iff.mpr fun q => ⟨key k hk q, fun hq => ?_⟩
  simpa [mul_assoc] using key k⁻¹ (K.inv_mem hk) _ hq

/-- A complement of `N` contained in a subgroup disjoint from `N` is equal to that subgroup. -/
theorem IsComplement'.eq_of_le (hK : N.IsComplement' K) (hH : Disjoint N H) (hKH : K ≤ H) :
    K = H := by
  refine le_antisymm hKH fun g hg => ?_
  obtain ⟨⟨n, k⟩, rfl⟩ := hK.surjective g
  have hn : (n : G) ∈ H := by
    simpa using H.mul_mem hg (H.inv_mem (hKH k.property))
  simp [show (n : G) = 1 from hH.le_bot ⟨n.property, hn⟩]

/-- Evaluating `Subgroup.IsComplement.leftQuotientEquiv` at the coset of `g` returns the left
component of `g` in the complement decomposition. -/
@[simp]
theorem IsComplement.leftQuotientEquiv_mk {S : Set G} (h : IsComplement S K) (g : G) :
    h.leftQuotientEquiv (g : G ⧸ K) = (h.equiv g).1 := by
  apply (isComplement_subgroup_right_iff_bijective.mp h).1
  rw [Set.domRestrict_apply, Set.domRestrict_apply]
  refine (h.quotientGroupMk_leftQuotientEquiv (g : G ⧸ K)).trans ?_
  rw [eq_comm, QuotientGroup.eq, ← h.equiv_snd_eq_inv_mul g]
  exact (h.equiv g).2.property

/-- The inverse of `Subgroup.IsComplement.rightQuotientEquiv` sends `s ∈ S` to its right coset. -/
@[to_additive (attr := simp) /-- The inverse of `AddSubgroup.IsComplement.rightQuotientEquiv`
sends `s ∈ S` to its right coset. -/]
theorem IsComplement.rightQuotientEquiv_symm_apply {S : Set G} (hS : IsComplement (H : Set G) S)
    (s : S) : hS.rightQuotientEquiv.symm s = Quotient.mk'' (s : G) := by
  rw [← hS.mk''_rightQuotientEquiv (hS.rightQuotientEquiv.symm s), Equiv.apply_symm_apply]

/-- For a complement `H` of a normal subgroup `K`, the isomorphism `G ⧸ K ≃* H` sends the coset
of `g` to the `H`-component of `g`. -/
theorem IsComplement'.quotientMulEquiv_mk [K.Normal] (h : H.IsComplement' K) (g : G) :
    h.QuotientMulEquiv (g : G ⧸ K) = (h.equiv g).1 := by
  apply Subtype.ext
  rw [IsComplement'.QuotientMulEquiv_apply, h.leftQuotientEquiv_mk]

/-- For a complement `D` of a normal subgroup `N`, the right component of the product decomposition
of `g` is the image of the coset of `g` under `D`'s quotient isomorphism. -/
theorem IsComplement'.equiv_snd_eq_quotientMulEquiv [N.Normal] {D : Subgroup G}
    (h : N.IsComplement' D) (g : G) :
    (h.equiv g).2 = h.symm.QuotientMulEquiv g := by
  apply h.symm.QuotientMulEquiv.symm.injective
  have hd : h.symm.QuotientMulEquiv.symm (h.equiv g).2 = (((h.equiv g).2 : G) : G ⧸ N) :=
    h.symm.QuotientMulEquiv_symm_apply _
  rw [hd, MulEquiv.symm_apply_apply]
  conv_rhs => rw [← h.equiv_fst_mul_equiv_snd g]
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (h.equiv g).1.property, one_mul]

/-- When `N` is normal and `N.IsComplement' K`, the `K`-component of `g` in the reverse
decomposition `K × N ≃ G` agrees with its `K`-component in `N × K ≃ G`. -/
theorem IsComplement'.symm_equiv_fst [N.Normal] (h : N.IsComplement' K) (g : G) :
    (h.symm.equiv g).1 = (h.equiv g).2 :=
  (h.symm.quotientMulEquiv_mk g).symm.trans (h.equiv_snd_eq_quotientMulEquiv g).symm

/-- When `N` is normal, the projection to a complementary subgroup `K` in
`Subgroup.IsComplement.equiv` is multiplicative. -/
theorem IsComplement'.equiv_snd_mul [N.Normal] (h : N.IsComplement' K) (g₁ g₂ : G) :
    (h.equiv (g₁ * g₂)).2 = (h.equiv g₁).2 * (h.equiv g₂).2 := by
  rw [h.equiv_snd_eq_quotientMulEquiv, QuotientGroup.mk_mul, map_mul,
    ← h.equiv_snd_eq_quotientMulEquiv, ← h.equiv_snd_eq_quotientMulEquiv]

/-- When `N` is normal, the `N`-component of a product in `Subgroup.IsComplement.equiv` twists
the second factor by conjugation by the `K`-component of the first. -/
theorem IsComplement'.equiv_fst_mul [N.Normal] (h : N.IsComplement' K) (g₁ g₂ : G) :
    (h.equiv (g₁ * g₂)).1 =
      (h.equiv g₁).1 * MulAut.conjNormal ((h.equiv g₁).2 : G) (h.equiv g₂).1 := by
  have hmul : h.equiv.symm ((h.equiv g₁).1 * MulAut.conjNormal ((h.equiv g₁).2 : G) (h.equiv g₂).1,
      (h.equiv g₁).2 * (h.equiv g₂).2) = g₁ * g₂ := by
    calc
      (h.equiv.symm ((h.equiv g₁).1 * MulAut.conjNormal ((h.equiv g₁).2 : G) (h.equiv g₂).1,
          (h.equiv g₁).2 * (h.equiv g₂).2) : G)
        = ((h.equiv g₁).1 : G) * (h.equiv g₁).2 * (((h.equiv g₂).1 : G) * (h.equiv g₂).2) := by
          rw [IsComplement.equiv_symm_apply]
          simp [mul_assoc]
      _ = g₁ * g₂ := by
          rw [h.equiv_fst_mul_equiv_snd, h.equiv_fst_mul_equiv_snd]
  exact (congrArg Prod.fst ((h.equiv.apply_symm_apply _).symm.trans (congrArg h.equiv hmul))).symm

/-- **An involution outside a subgroup of index two spans a complement.** If `H` has index two
and `t ∉ H` satisfies `t ^ 2 = 1`, the subgroup `{1, t}` generated by `t` is a complement of `H`:
every element is uniquely `h` or `h * t` with `h ∈ H`. So `G` is the semidirect product of `H` by
the group of order two generated by `t` (`SemidirectProduct.mulEquivSubgroup`). -/
theorem isComplement'_zpowers_of_index_eq_two (hH : H.index = 2) {t : G} (ht : t ∉ H)
    (ht2 : t ^ 2 = 1) : H.IsComplement' (zpowers t) := by
  refine isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_def]
    intro x hx hxt
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hxt
    -- `t ^ n = t ^ (n % 2)` is `1` or `t`, and `t ∉ H`.
    rw [zpow_eq_zpow_emod' n ht2, Nat.cast_ofNat] at hx ⊢
    rcases Int.emod_two_eq n with h | h
    · rw [h, zpow_zero]
    · rw [h, zpow_one] at hx
      exact absurd hx ht
  · refine Set.eq_univ_of_forall fun g ↦ ?_
    by_cases hg : g ∈ H
    · exact ⟨g, hg, 1, one_mem _, mul_one g⟩
    · refine ⟨g * t, (mul_mem_iff_of_index_two hH).2 (iff_of_false hg ht), t, mem_zpowers t, ?_⟩
      dsimp only
      rw [mul_assoc, ← sq, ht2, mul_one]

/-- There is a choice of representatives of the right cosets of a subgroup `H`, given by a map
`r : G → H` with `r (h * x) = h * r x`, that is normalized by `r 1 = 1`. -/
theorem exists_map_mul_eq_mul_and_map_one (H : Subgroup G) :
    ∃ r : G → H, (∀ (h : H) (x : G), r (h * x) = h * r x) ∧ r 1 = 1 := by
  obtain ⟨T, hT, h₁⟩ := H.exists_isComplement_right 1
  exact ⟨fun x ↦ (hT.equiv x).1, fun h x ↦ by dsimp only; rw [hT.equiv_mul_left],
    hT.equiv_fst_eq_one_of_mem_of_one_mem H.one_mem h₁⟩

end Subgroup
