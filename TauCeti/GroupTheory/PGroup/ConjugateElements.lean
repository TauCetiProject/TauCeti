/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.PGroup.Coset

/-!
# Elements of prime-power order in a coset of a normal `p'`-subgroup

Let `N` be a normal subgroup of order prime to `p`. Two elements of `p`-power order lying in the
same coset of `N` are conjugate by an element of `N`
(`TauCeti.exists_mem_conj_eq_of_mul_inv_mem`). Indeed, if `t` has `p`-power order then `⟨t⟩` is a
complement of `N` in `N ⟨t⟩`, so it is a Sylow `p`-subgroup there, and every `p`-subgroup of
`N ⟨t⟩` lies in a conjugate of it.

This is the conjugacy statement behind the description of the subgroup `Z*_p(G)` through
centralizers: an element `t` of `p`-power order is central modulo the `p'`-core `N` exactly when
`G = C_G(t) N`.

## References

* R. M. Guralnick, H. P. Tong-Viet and G. Tracey, *Weakly subnormal subgroups and variations of
  the Baer–Suzuki theorem*, Theorem 5.1.
-/

public section

open Subgroup

namespace TauCeti

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {N : Subgroup G} [N.Normal]

/-- Let `N` be a normal subgroup of order prime to `p`. If `t` and `x` have `p`-power order and
lie in the same coset of `N`, then some `n ∈ N` conjugates `x` to `t`. -/
theorem exists_mem_conj_eq_of_mul_inv_mem [Finite G] (hN : ¬ p ∣ Nat.card N) {t x : G}
    (ht : IsPGroup p (zpowers t)) (hx : IsPGroup p (zpowers x)) (hxt : x * t⁻¹ ∈ N) :
    ∃ n ∈ N, n * x * n⁻¹ = t := by
  set M := N ⊔ zpowers t
  have hdisj : N ⊓ zpowers t = ⊥ := by
    obtain ⟨k, hk⟩ := ht.exists_card_eq
    refine disjoint_iff.mp (disjoint_of_coprime_natCard ?_)
    rw [hk]
    exact Nat.Coprime.pow_right k (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
      Fact.out).mpr hN))
  -- `⟨t⟩` is a complement of `N` in `M = N ⟨t⟩`, so its index there is `|N|`, prime to `p`.
  have hcompl : (N.subgroupOf M).IsComplement' ((zpowers t).subgroupOf M) :=
    (isLocalComplement_iff_isComplement'_subgroupOf le_sup_left le_sup_right).mp ⟨hdisj, rfl⟩
  have hindex : ¬ p ∣ ((zpowers t).subgroupOf M).index := by
    rwa [hcompl.index_eq_card, Nat.card_congr (subgroupOfEquivOfLe le_sup_left).toEquiv]
  have hxM : x ∈ M := by
    simpa using mul_mem (mem_sup_left hxt) (mem_sup_right (mem_zpowers t) : t ∈ M)
  -- The `p`-subgroup `⟨x⟩` of `M` lies in an `M`-conjugate of `⟨t⟩`.
  obtain ⟨m, hm⟩ := (hx.comap_subtype (K := M)).exists_le_map_conj_of_not_dvd_index _ hindex
  obtain ⟨a, ha, hax⟩ := mem_map.mp (hm (mem_subgroupOf.mpr (mem_zpowers x) :
    (⟨x, hxM⟩ : M) ∈ (zpowers x).subgroupOf M))
  rw [mem_subgroupOf] at ha
  have hxa : (m : G) * a * (m : G)⁻¹ = x := by
    simpa using congrArg Subtype.val hax
  obtain ⟨n, hn, s, hs, hns⟩ : ∃ n ∈ N, ∃ s ∈ zpowers t, n * s = (m : G) := by
    have hm' : (m : G) ∈ ((N ⊔ zpowers t : Subgroup G) : Set G) := m.property
    rwa [normal_mul, Set.mem_mul] at hm'
  -- Conjugating by `n⁻¹` instead of `m` lands on `a`, because `s` commutes with `a`.
  have hsa : Commute s a := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hs
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp ha
    rw [← hj]
    exact (Commute.refl t).zpow_zpow i j
  have hy : n⁻¹ * x * n⁻¹⁻¹ = a := by
    have hconj : n * s * a * (n * s)⁻¹ = n * a * n⁻¹ := by
      rw [mul_assoc n s, hsa.eq]
      group
    rw [inv_inv, ← hxa, ← hns, hconj]
    group
  -- Both `a` and `t` lie in `⟨t⟩` and agree modulo `N`, so they are equal.
  have haN : (a : G) * t⁻¹ ∈ N := by
    rw [← hy]
    convert mul_mem (mul_mem (inv_mem hn) hxt) (‹N.Normal›.conj_mem n hn t) using 1
    group
  have hat : (a : G) * t⁻¹ ∈ N ⊓ zpowers t :=
    mem_inf.mpr ⟨haN, mul_mem ha (inv_mem (mem_zpowers t))⟩
  rw [hdisj, mem_bot, mul_inv_eq_one] at hat
  exact ⟨n⁻¹, inv_mem hn, hy.trans hat⟩

end TauCeti
