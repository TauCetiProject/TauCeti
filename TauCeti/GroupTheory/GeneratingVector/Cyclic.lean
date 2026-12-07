/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.Data.ZMod.AddOrderOfSum

/-!
# Harvey's criterion for cyclic groups

W. J. Harvey determined the signatures `σ = (h; m₁, …, m_r)` with which a cyclic group of order
`n` acts on a compact Riemann surface. With `M = lcm (m₁, …, m_r)`, the group
`Multiplicative (ZMod n)` has a generating vector of a hyperbolic signature `σ` exactly when

1. `M ∣ n`, and `M = n` if `h = 0`;
2. the `lcm` of any `r - 1` of the periods is `M`;
3. `r ≠ 1`, and `r ≥ 3` if `h = 0`;
4. if `M` is even, the number of periods divisible by the largest power of `2` that divides `M`
   is even.

The group is abelian, so the commutators in the product relation vanish, and the relation says
that the branch entries sum to `0` in `ZMod n`. Conditions 1 (without the case `h = 0`), 2 and 4
are thus the criterion `ZMod.exists_addOrderOf_eq_and_sum_eq_zero_iff` for elements of `ZMod n`
with prescribed orders and sum `0`. For `h ≥ 1` a handle entry equal to the generator makes the
vector generate; for `h = 0` the branch entries generate exactly when `M = n`.

Without hyperbolicity, condition 3 is not necessary: `(0; n, n)` for `n ≥ 2` and `(0; ∅)` for
`n = 1` have generating vectors. Conditions 1, 2 and 4 characterize the signatures of
generating vectors for every signature (`TauCeti.GenVector.nonempty_zmod_iff`); condition 3
follows from condition 2 and hyperbolicity.

## Main statements

* `TauCeti.GenVector.nonempty_zmod_iff`: Harvey's conditions 1, 2 and 4 characterize the
  signatures of generating vectors of `Multiplicative (ZMod n)`.
* `TauCeti.GenVector.nonempty_iff_of_isCyclic`: the same for every finite cyclic group.
* `TauCeti.harvey_iff`: Harvey's criterion for a hyperbolic signature.

## References

* W. J. Harvey, *Cyclic groups of automorphisms of a compact Riemann surface*, Quart. J. Math.
  Oxford (2) 17 (1966), 86–97, Theorem 4.
-/

public section

open Finset

/-! ### Generating vectors of cyclic groups -/

namespace TauCeti

namespace GenVector

open scoped commutatorElement

variable {σ : Signature}

/-- In a commutative group, the branch entries of a generating vector have product one. -/
private theorem prod_c_eq_one {G : Type*} [CommGroup G] (v : GenVector G σ) :
    ∏ j, v.c j = 1 := by
  simpa [commutatorElement_def, List.prod_ofFn] using v.rel

/-- A subgroup of `Multiplicative (ZMod n)` that contains elements whose orders have an `lcm`
divisible by `n` is the whole group. -/
private theorem eq_top_of_dvd_lcm_orderOf {n : ℕ} [NeZero n] {ι : Type*}
    (H : Subgroup (Multiplicative (ZMod n))) {s : Finset ι} {g : ι → Multiplicative (ZMod n)}
    (hg : ∀ j ∈ s, g j ∈ H) (hn : n ∣ s.lcm fun j => orderOf (g j)) : H = ⊤ := by
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := Nat.card_zmod n
  refine H.eq_top_of_card_eq (Nat.dvd_antisymm H.card_subgroup_dvd_card ?_)
  rw [hcard]
  exact hn.trans (Finset.lcm_dvd fun j hj => H.orderOf_dvd_natCard (hg j hj))

/-- **Harvey's criterion without hyperbolicity.** The cyclic group `Multiplicative (ZMod n)`
has a generating vector of signature `σ = (h; m₁, …, m_r)` exactly when, with
`M = lcm (m₁, …, m_r)`: `M ∣ n`, and `M = n` if `h = 0`; the `lcm` of any `r - 1` of the
periods is `M`; and, if `M` is even, the number of periods divisible by the largest power of
`2` that divides `M` is even. -/
theorem nonempty_zmod_iff {n : ℕ} [NeZero n] :
    Nonempty (GenVector (Multiplicative (ZMod n)) σ) ↔
      univ.lcm σ.m ∣ n ∧ (σ.h = 0 → univ.lcm σ.m = n) ∧
        (∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) ∧
        (2 ∣ univ.lcm σ.m → Even #{j | 2 ^ (univ.lcm σ.m).factorization 2 ∣ σ.m j}) := by
  constructor
  · rintro ⟨v⟩
    obtain ⟨h1, h2, h4⟩ := (ZMod.exists_addOrderOf_eq_and_sum_eq_zero_iff (m := σ.m)).1
      ⟨fun j => (v.c j).toAdd, fun j => by
        rw [← orderOf_ofAdd_eq_addOrderOf]
        exact v.orderOf_c j, by rw [← toAdd_prod, prod_c_eq_one v, toAdd_one]⟩
    refine ⟨h1, fun hh => Nat.dvd_antisymm h1 ?_, h2, h4⟩
    have hle : Subgroup.closure (Set.range v.a ∪ Set.range v.b ∪ Set.range v.c) ≤
        (powMonoidHom (univ.lcm σ.m)).ker := by
      rw [Subgroup.closure_le]
      rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
      · exact absurd i.isLt (by omega)
      · exact absurd i.isLt (by omega)
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply,
          ← orderOf_dvd_iff_pow_eq_one, v.orderOf_c]
        exact dvd_lcm (mem_univ j)
    have h1n := hle (v.closure_eq_top ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod n)))
    rwa [MonoidHom.mem_ker, powMonoidHom_apply, ← orderOf_dvd_iff_pow_eq_one,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h1n
  · rintro ⟨h1, h0, h2, h4⟩
    obtain ⟨x, hx, hs⟩ := ZMod.exists_addOrderOf_eq_and_sum_eq_zero_iff.2 ⟨h1, h2, h4⟩
    refine ⟨{ a := fun _ => Multiplicative.ofAdd 1
              b := fun _ => 1
              c := fun j => Multiplicative.ofAdd (x j)
              rel := ?_
              orderOf_c := fun j => by rw [orderOf_ofAdd_eq_addOrderOf, hx j]
              closure_eq_top := ?_ }⟩
    · simp [commutatorElement_def, List.prod_ofFn, ← ofAdd_sum, hs]
    · rcases Nat.eq_zero_or_pos σ.h with hh | hh
      · refine eq_top_of_dvd_lcm_orderOf _ (s := univ)
          (fun j _ => Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)) ?_
        simp_rw [orderOf_ofAdd_eq_addOrderOf, hx]
        exact (h0 hh).symm.dvd
      · refine eq_top_of_dvd_lcm_orderOf _ (s := {(⟨0, hh⟩ : Fin σ.h)})
          (g := fun _ => Multiplicative.ofAdd (1 : ZMod n))
          (fun _ _ => Subgroup.subset_closure (Or.inl (Or.inl ⟨⟨0, hh⟩, rfl⟩))) ?_
        simp [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- **Harvey's criterion for finite cyclic groups**, without hyperbolicity: the conditions of
`TauCeti.GenVector.nonempty_zmod_iff` with `n` the order of the group. -/
theorem nonempty_iff_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    Nonempty (GenVector G σ) ↔
      univ.lcm σ.m ∣ Nat.card G ∧ (σ.h = 0 → univ.lcm σ.m = Nat.card G) ∧
        (∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) ∧
        (2 ∣ univ.lcm σ.m → Even #{j | 2 ^ (univ.lcm σ.m).factorization 2 ∣ σ.m j}) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [← (mapEquiv (σ := σ) (zmodCyclicMulEquiv ‹IsCyclic G›)).nonempty_congr]
  exact nonempty_zmod_iff

/-- Harvey's condition 2 rules out a single period, since every period is at least `2`. -/
private theorem r_ne_one_of_lcm_erase_eq (h2 : ∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) :
    σ.r ≠ 1 := by
  intro hr
  have j : Fin σ.r := ⟨0, by omega⟩
  have he : univ.erase j = ∅ := by
    rw [← card_eq_zero, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hr]
  have hj := dvd_lcm (f := σ.m) (mem_univ j)
  rw [← h2 j, he, lcm_empty] at hj
  have := σ.two_le j
  have := Nat.le_of_dvd one_pos hj
  omega

end GenVector

/-- **Harvey's criterion** (Harvey 1966, Theorem 4). For `n > 0` and a hyperbolic signature
`σ = (h; m₁, …, m_r)`, the cyclic group `Multiplicative (ZMod n)` has a generating vector of
signature `σ` exactly when, with `M = lcm (m₁, …, m_r)`:
1. `M ∣ n`, and `M = n` if `h = 0`;
2. the `lcm` of any `r - 1` of the periods is `M`;
3. `r ≠ 1`, and `r ≥ 3` if `h = 0`;
4. if `M` is even, the number of periods divisible by the largest power of `2` that divides `M`
   is even. -/
theorem harvey_iff (n : ℕ) (hn : 0 < n) (σ : Signature) (hσ : σ.IsHyperbolic) :
    Nonempty (GenVector (Multiplicative (ZMod n)) σ) ↔
      univ.lcm σ.m ∣ n ∧ (σ.h = 0 → univ.lcm σ.m = n) ∧
        (∀ j, (univ.erase j).lcm σ.m = univ.lcm σ.m) ∧ σ.r ≠ 1 ∧ (σ.h = 0 → 3 ≤ σ.r) ∧
        (2 ∣ univ.lcm σ.m → Even #{j | 2 ^ (univ.lcm σ.m).factorization 2 ∣ σ.m j}) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [GenVector.nonempty_zmod_iff]
  refine ⟨fun ⟨h1, h0, h2, h4⟩ =>
      ⟨h1, h0, h2, GenVector.r_ne_one_of_lcm_erase_eq h2, fun hh => ?_, h4⟩,
    fun ⟨h1, h0, h2, _, _, h4⟩ => ⟨h1, h0, h2, h4⟩⟩
  by_contra hr
  exact Signature.not_isHyperbolic_of_r_le_two hh (by omega) hσ

end TauCeti
