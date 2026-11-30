/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Solvable
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Complement.Conjugacy
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Index.Basic

/-!
# Complements of a normal Hall subgroup inside a supplement

Let `N` be a normal subgroup of a group `G` whose order is coprime to its index. A subgroup
`M` is a *supplement* of `N` when `N ⊔ M = ⊤`, that is, `N M = G`. Then `N ⊓ M` is a normal
subgroup of `M` of the same index as `N`, so the Schur–Zassenhaus theorem applied inside `M`
produces a complement of `N` contained in `M`. If moreover `N` or `G ⧸ N` is solvable, two
complements of `N` contained in any subgroup `M` are conjugate by an element of `N ⊓ M`, by the
conjugacy of coprime complements applied inside `M`.

These are the two group-theoretic inputs of Glauberman's lemma on coprime actions, where `M` is the
stabilizer of a point.

## Main results

* `Subgroup.exists_isComplement'_le_of_sup_eq_top`: a supplement of a normal subgroup of coprime
  order and index contains a complement of it.
* `Subgroup.IsComplement'.exists_mem_inf_conj_smul_eq_of_le`: two complements of such a subgroup
  contained in a common subgroup `M` are conjugate by an element of `N ⊓ M`, if `N` or `G ⧸ N` is
  solvable.

## References

* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008, Chapter 3.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] {N M K₁ K₂ : Subgroup G}

/-- **A supplement of a normal Hall subgroup contains a complement.** If the order of the normal
subgroup `N` is coprime to its index and `N ⊔ M = ⊤`, then some complement of `N` lies in `M`. -/
theorem exists_isComplement'_le_of_sup_eq_top [N.Normal]
    (hcop : Nat.Coprime (Nat.card N) N.index) (h : N ⊔ M = ⊤) :
    ∃ K ≤ M, N.IsComplement' K := by
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime
    (coprime_card_subgroupOf_of_index_eq hcop (relIndex_eq_index_of_sup_eq_top h))
  refine ⟨K.map M.subtype, map_subtype_le K, isComplement'_of_disjoint_and_mul_eq_univ ?_
    (Set.eq_univ_of_forall fun g => ?_)⟩
  · rw [disjoint_def]
    rintro _ hkN ⟨k, hk, rfl⟩
    rw [disjoint_def.1 hK.disjoint (mem_subgroupOf.2 hkN) hk, map_one]
  -- Write `g = x t` with `x ∈ N` and `t ∈ M`, and then `t = n k` with `n ∈ N ⊓ M` and `k ∈ K`.
  obtain ⟨x, hx, t, ht, rfl⟩ :=
    (mem_sup_of_right_le_normalizer_left le_normalizer_of_normal).1 (h ▸ mem_top g)
  obtain ⟨⟨n, k⟩, hnk⟩ := hK.surjective ⟨t, ht⟩
  refine Set.mem_mul.2 ⟨x * n, N.mul_mem hx n.property, k, ⟨k, k.property, rfl⟩, ?_⟩
  simpa [mul_assoc] using congrArg (x * ·) (congrArg Subtype.val hnk)

/-- **Complements inside a common subgroup are conjugate inside it.** Let `N` be a normal subgroup
whose order is coprime to its index, with `N` or `G ⧸ N` solvable. Two complements of `N`
contained in a subgroup `M` are conjugate by an element of `N ⊓ M`. -/
theorem IsComplement'.exists_mem_inf_conj_smul_eq_of_le [N.Normal]
    (hsolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    (hcop : Nat.Coprime (Nat.card N) N.index) (hK₁ : N.IsComplement' K₁)
    (hK₂ : N.IsComplement' K₂) (h₁ : K₁ ≤ M) (h₂ : K₂ ≤ M) :
    ∃ n ∈ N ⊓ M, MulAut.conj n • K₁ = K₂ := by
  have h₁' := hK₁.subgroupOf_of_le h₁
  have h₂' := hK₂.subgroupOf_of_le h₂
  -- Inside `M`, the index of `N ⊓ M` is `|K₁| = [G : N]`, coprime to `|N ⊓ M|`.
  have hcop' := hK₁.coprime_card_subgroupOf_of_le hcop h₁
  obtain ⟨n, hn, hconj⟩ : ∃ n ∈ N.subgroupOf M,
      MulAut.conj n • K₁.subgroupOf M = K₂.subgroupOf M := by
    rcases hsolv with hN | hQ
    · -- `N ⊓ M` embeds into `N`.
      have hle : (N.subgroupOf M).map M.subtype ≤ N := by
        rw [subgroupOf_map_subtype]
        exact inf_le_left
      have : Group.IsSolvable (N.subgroupOf M) :=
        Group.isSolvable_of_isSolvable_injective (f := (inclusion hle).comp
            ((N.subgroupOf M).equivMapOfInjective M.subtype M.subtype_injective).toMonoidHom)
          ((inclusion_injective hle).comp (MulEquiv.injective _))
      exact h₁'.exists_mem_conj_smul_eq_of_isSolvable hcop' h₂'
    · -- `M ⧸ (N ⊓ M)` is isomorphic to `K₁`, hence to `G ⧸ N`.
      have : Group.IsSolvable (M ⧸ N.subgroupOf M) :=
        Group.isSolvable_of_surjective (f := (h₁'.symm.QuotientMulEquiv.trans
          ((subgroupOfEquivOfLe h₁).trans hK₁.symm.QuotientMulEquiv.symm)).symm.toMonoidHom)
          (MulEquiv.surjective _)
      exact h₁'.exists_mem_conj_smul_eq_of_isSolvable_quotient hcop' h₂'
  exact ⟨n, ⟨hn, n.property⟩, conj_smul_eq_of_conj_smul_subgroupOf_eq h₁ h₂ n hconj⟩

end Subgroup
