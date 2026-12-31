/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Data.Multiset.Replicate

/-!
# Powers of cycles and permutations

A cycle `f` of a finite type has order the number `n = f.support.card` of points it moves
(`Equiv.Perm.IsCycle.orderOf`), and every power `f ^ k` again moves either all of those points or
none of them. This file computes the cycle type of such a power: whenever `n ∤ k` (equivalently,
whenever `f ^ k ≠ 1`),

`(f ^ k).cycleType = Multiset.replicate d (n / d)` with `n = f.support.card` and `d = n.gcd k`,

so a nonidentity power `f ^ k` splits into `gcd n k` cycles of the common length `n / gcd n k`;
for `n ∣ k` the power is the identity and its cycle type is empty. Mathlib computes the
order of a power (`orderOf_pow`) and decides when a power of a cycle is again a cycle
(`Equiv.Perm.IsCycle.pow_iff`) but does not compute the cycle type of one; the extra input is that
all the cycles of `f ^ k` have the *same* length, which holds because `(f ^ m) x = x` is
equivalent to `orderOf f ∣ m` independently of the point `x` of the support.

For an arbitrary permutation `σ`, a power `σ ^ k` with `k` prime to `orderOf σ` has the same
cycle type as `σ`, since `k` is prime to the length of each cycle of `σ`; so `σ ^ k` is conjugate
to `σ`. This is the fact `Equiv.Perm.isRationalGroup` uses to show that the symmetric groups are
rational.

The torus-link grid diagrams of `TauCeti.KnotTheory.Grid.TorusLink.Basic` use this: their
component permutation is the inverse of a power of the cyclic shift `finRotate`, and its cycle
type counts the components of the represented link.

## Main results

* `Equiv.Perm.IsCycle.pow_apply_eq_self_iff`: `(f ^ n) x = x` holds for one point moved by the
  cycle exactly when it holds for all of them, namely exactly when `orderOf f ∣ n`. Unlike
  Mathlib's `Equiv.Perm.IsCycle.pow_eq_one_iff'`, this needs no finiteness of the underlying type.
* `Equiv.Perm.IsCycle.cycleType_pow_of_not_dvd`: for `n ∤ k`, the cycle type of `f ^ k` is
  `gcd n k` copies of `n / gcd n k`.
* `Equiv.Perm.cycleType_pow_of_coprime`: a power of any permutation `σ` with exponent prime to
  `orderOf σ` has the cycle type of `σ`, so it is conjugate to `σ`.

The cycle lemmas are stated in the `Equiv.Perm.IsCycle` namespace, giving dot notation from
`hf : f.IsCycle`, as upstream candidates; `Equiv.Perm.cycleType_pow_of_coprime` is stated for any
permutation, in the `Equiv.Perm` namespace.

## References

* [Mathlib PR #42723](https://github.com/leanprover-community/mathlib4/pull/42723)
  (Kim Morrison) — the draft upstream adaptation of this file; the `Equiv.Perm.IsCycle`
  namespace, the `orderOf`-based statement of the fixed-point lemma, and the dropped
  support-card wrapper all follow the form prepared for that PR.
-/

public section

namespace TauCeti

open Equiv Equiv.Perm

/-- A power of a cycle fixes a point moved by the cycle exactly when the exponent is a multiple
of the order of the cycle. Since the right-hand side does not depend on the point, a power of a
cycle either moves every point the cycle moves, or fixes all of them.

The underlying type need not be finite: a cycle of infinite order has `orderOf f = 0`, and then
only `f ^ 0` fixes a moved point. -/
@[simp]
theorem _root_.Equiv.Perm.IsCycle.pow_apply_eq_self_iff {β : Type*} {f : Perm β}
    (hf : f.IsCycle) {n : ℕ} {x : β} (hx : f x ≠ x) : (f ^ n) x = x ↔ orderOf f ∣ n := by
  rw [orderOf_dvd_iff_pow_eq_one]
  refine ⟨fun h => Perm.ext fun y => ?_, fun h => by rw [h, Perm.one_apply]⟩
  by_cases hy : f y = y
  · rw [pow_apply_eq_self_of_apply_eq_self hy, Perm.one_apply]
  · -- `y = (f ^ i) x` for some `i`, and powers of `f` commute, so `f ^ n` also fixes `y`
    obtain ⟨i, rfl⟩ := hf.exists_zpow_eq hx hy
    rw [← zpow_natCast, zpow_apply_comm, zpow_natCast, h, Perm.one_apply]

variable {α : Type*} [DecidableEq α] [Fintype α] {f : Perm α}

/-- Every cycle of a power of a cycle of length `n` has the same length, namely the order
`n / gcd n k` of that power. -/
private theorem card_support_of_mem_cycleFactorsFinset_pow (hf : f.IsCycle) {k : ℕ} {c : Perm α}
    (hc : c ∈ (f ^ k).cycleFactorsFinset) :
    c.supportFinset.card = f.supportFinset.card / f.supportFinset.card.gcd k := by
  have hcyc : c.IsCycle := (mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨x, hx, -⟩ := id hcyc
  have hxf : f x ≠ x := mem_supportFinset_iff.mp <|
    supportFinset_pow_subset f k
      (mem_cycleFactorsFinset_supportFinset_le hc (mem_supportFinset_iff.mpr hx))
  have hcx : c = (f ^ k).cycleOf x := cycle_is_cycleOf (mem_supportFinset_iff.mpr hx) hc
  -- the right-hand side is the order of `f ^ k`
  rw [← hcyc.orderOf, ← hf.orderOf, ← orderOf_pow]
  refine orderOf_eq_orderOf_iff.mpr fun m => ?_
  -- both `c ^ m = 1` and `(f ^ k) ^ m = 1` are decided by whether `(f ^ k) ^ m` fixes `x`
  rw [hcyc.pow_eq_one_iff' hx, hcx, cycleOf_pow_apply_self, ← pow_mul]
  exact (hf.pow_apply_eq_self_iff hxf).trans orderOf_dvd_iff_pow_eq_one

/-- The cycle type of a power of a cycle: writing `n = f.support.card` for the length of the
cycle, the permutation `f ^ k` is a product of `gcd n k` disjoint cycles, each of length
`n / gcd n k`.

The exponent is assumed not to be a multiple of `n`, which is exactly what rules out
`f ^ k = 1`. -/
theorem _root_.Equiv.Perm.IsCycle.cycleType_pow_of_not_dvd (hf : f.IsCycle) {k : ℕ}
    (hk : ¬f.supportFinset.card ∣ k) : (f ^ k).cycleType =
      Multiset.replicate (f.supportFinset.card.gcd k)
        (f.supportFinset.card / f.supportFinset.card.gcd k) := by
  have hn : 0 < f.supportFinset.card := zero_lt_two.trans_le hf.two_le_card_supportFinset
  have hd : f.supportFinset.card.gcd k ∣ f.supportFinset.card := Nat.gcd_dvd_left _ _
  have hsupp : (f ^ k).supportFinset = f.supportFinset :=
    hf.supportFinset_pow_eq_iff.mpr (by rwa [hf.orderOf])
  have hrep := Multiset.eq_replicate_sum_div_of_forall_eq (s := (f ^ k).cycleType)
    (fun m hm => by
      rw [cycleType_def, Multiset.mem_map] at hm
      obtain ⟨c, hc, rfl⟩ := hm
      exact card_support_of_mem_cycleFactorsFinset_pow hf hc)
    fun h0 => by have := two_le_of_mem_cycleType h0; omega
  rwa [sum_cycleType, hsupp, Nat.div_div_self hd hn.ne'] at hrep

/-- A power `σ ^ n` of a permutation with exponent `n` prime to the order of `σ` has the same
cycle type as `σ`: each cycle `c` of `σ` has order prime to `n`, so `c ^ n` is again a cycle
on the same points. In particular `σ ^ n` is conjugate to `σ`. -/
theorem _root_.Equiv.Perm.cycleType_pow_of_coprime {σ : Perm α} {n : ℕ}
    (hn : n.Coprime (orderOf σ)) : (σ ^ n).cycleType = σ.cycleType := by
  induction σ using cycle_induction_on with
  | base_one => simp
  | base_cycles σ hσ =>
    rw [hσ.cycleType, (hσ.pow_iff.mpr hn).cycleType, supportFinset_pow_coprime hn]
  | induction_disjoint σ τ hd _ hσ hτ =>
    rw [hd.orderOf] at hn
    rw [hd.commute.mul_pow, (hd.pow_disjoint_pow n n).cycleType_mul, hd.cycleType_mul,
      hσ (hn.coprime_dvd_right (Nat.dvd_lcm_left _ _)),
      hτ (hn.coprime_dvd_right (Nat.dvd_lcm_right _ _))]

end TauCeti
