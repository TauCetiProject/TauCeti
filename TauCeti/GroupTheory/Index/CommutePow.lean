/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Power commutator identities from abelian subgroups of bounded index

If a group `G` has an abelian normal subgroup `A` whose index divides `m`, then every `m`-th power
lies in `A`, so any two `m`-th powers commute: `G` satisfies the identity `[x^m, y^m] = 1`. In
particular, if `G` has an abelian subgroup of index at most `J`, normal or not, then `G` satisfies
`[x^{J!}, y^{J!}] = 1`. Combined with Jordan's theorem, which bounds the index of an abelian normal
subgroup of a finite subgroup of `GL_r(K)` in characteristic zero by a constant `J(r)`, this gives
a single identity satisfied by all finite subgroups of `GL_r(K)`.

The identity fails in `GL₂(𝔽_p)` for every exponent prime to `p`; see
`Matrix.commute_transvection_pow_fin_two_iff_dvd`.

## Main results

* `Subgroup.commute_pow_of_index_dvd`: an abelian normal subgroup of index dividing `m` forces
  `m`-th powers to commute.
* `Subgroup.commute_pow_factorial_of_index_le`: the same with exponent `J!` for an abelian subgroup
  of index at most `J`, normal or not.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), where the identity `[x^m, y^m] = 1` for finite linear groups is used.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (A : Subgroup G)

/-- If the normal subgroup `A` has index dividing `m`, every `m`-th power lies in `A`. -/
theorem pow_mem_of_index_dvd [A.Normal] {m : ℕ} (hm : A.index ∣ m) (x : G) : x ^ m ∈ A := by
  obtain ⟨c, rfl⟩ := hm
  rw [pow_mul]
  exact pow_mem (A.pow_index_mem x) c

/-- **Power commutators vanish.** If `G` has an abelian normal subgroup of index dividing `m`,
then any two `m`-th powers commute. -/
theorem commute_pow_of_index_dvd [A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {m : ℕ}
    (hm : A.index ∣ m) (x y : G) : Commute (x ^ m) (y ^ m) :=
  hA _ (A.pow_mem_of_index_dvd hm x) _ (A.pow_mem_of_index_dvd hm y)

/-- If `G` has an abelian subgroup of finite index at most `J`, then any two `J!`-th powers
commute. Normality is not needed, since every positive integer at most the index divides `J!`. -/
theorem commute_pow_factorial_of_index_le (hA : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {J : ℕ}
    (h0 : A.index ≠ 0) (hJ : A.index ≤ J) (x y : G) :
    Commute (x ^ J.factorial) (y ^ J.factorial) :=
  have hn : ∀ m, 0 < m → m ≤ A.index → m ∣ J.factorial := fun _ hm hle ↦
    Nat.dvd_factorial hm (hle.trans hJ)
  hA _ (A.pow_mem_of_index_ne_zero_of_dvd h0 x hn) _ (A.pow_mem_of_index_ne_zero_of_dvd h0 y hn)

end Subgroup
