/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
public import TauCeti.GroupTheory.ZStar.Isolated
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.GroupTheory.Sylow.Basic

/-!
# Involutions in a group whose Sylow `2`-subgroups have a unique involution

Let `G` be a finite group with a Sylow `2`-subgroup `S` containing at most one involution, for
instance a cyclic or generalized quaternion `S`. Every involution of `G` has a conjugate in `S`, so
all involutions of `G` form a single conjugacy class. By the Sylow characterisation of isolation
(`Sylow.isIsolatedInvolution_iff`) each of them is isolated, and hence the product of any two
involutions of `G` has odd order: either the two coincide, or their product has odd order
greater than one. In particular two commuting involutions of `G` coincide, and no element of even
order of `G` is a product of two involutions.

These facts are used in the character-theoretic proof of the Brauer–Suzuki theorem, where `S` is
generalized quaternion: every involution of `G` is conjugate to the central involution of `S`, and
the class sum of the involutions squares to a combination of class sums of elements of odd order.

All involutions of `G` are conjugate by `Sylow.isConj_of_subsingleton_orderOf_eq`, and
`MulEquiv.subsingleton_orderOf_eq_two_of_quaternionGroup` shows that a generalized quaternion `S`
has at most one involution.

## Main results

* `Sylow.isIsolatedInvolution_of_subsingleton_orderOf_eq_two`: every involution of `G` is
  isolated.
* `Sylow.odd_orderOf_mul_of_subsingleton_orderOf_eq_two`: the product of two involutions of `G`
  has odd order.
* `Sylow.eq_of_commute_of_subsingleton_orderOf_eq_two`: two commuting involutions of `G` coincide.
* `MulEquiv.isConj_symm_quaternionGroup_a_self_of_orderOf_eq_two`: for a Sylow `2`-subgroup
  `S ≃* QuaternionGroup m`, every involution of `G` is conjugate to the image of the central
  involution `QuaternionGroup.a m`.

## References

* R. Brauer and M. Suzuki, *On finite groups of even order whose 2-Sylow group is a quaternion
  group*, Proc. Nat. Acad. Sci. U.S.A. 45 (1959), 1757–1759.
* M. Suzuki, *Group Theory II*, Springer, 1986, Chapter VI, §2.2, Example 3.
-/

public section

open Subgroup TauCeti

variable {G : Type*} [Group G] {x y : G}

namespace Sylow

/-- **Every involution is isolated.** If a Sylow `2`-subgroup `S` of a finite group `G` has at
most one involution, then every involution of `G` commutes with no other involution of `G`
conjugate to it. -/
theorem isIsolatedInvolution_of_subsingleton_orderOf_eq_two [Finite G] (S : Sylow 2 G)
    (hS : {s : S | orderOf s = 2}.Subsingleton) (hx : orderOf x = 2) :
    IsIsolatedInvolution x := by
  obtain ⟨x', hx'2, hx'⟩ := S.exists_isConj_of_orderOf_eq hx
  -- The involution `x'` of `S` is the only `G`-conjugate of itself in `S`.
  refine IsIsolatedInvolution.of_isConj ?_ hx'
  refine (S.isIsolatedInvolution_iff (by rwa [orderOf_coe]) x'.property).mpr fun g hg ↦ ?_
  have hg2 : orderOf (⟨g⁻¹ * x' * g, hg⟩ : S) = 2 := by
    have hc : IsConj (x' : G) (g⁻¹ * x' * g) := isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]⟩
    rw [orderOf_mk, ← hc.orderOf_eq, orderOf_coe, hx'2]
  exact congrArg Subtype.val (hS hg2 hx'2)

/-- **Products of two involutions have odd order.** If a Sylow `2`-subgroup `S` of a finite group
`G` has at most one involution, then the product of two involutions of `G` has odd order: it is
trivial when they coincide. In particular no element of even order is such a product. -/
theorem odd_orderOf_mul_of_subsingleton_orderOf_eq_two [Finite G] (S : Sylow 2 G)
    (hS : {s : S | orderOf s = 2}.Subsingleton) (hx : orderOf x = 2) (hy : orderOf y = 2) :
    Odd (orderOf (x * y)) :=
  (S.isIsolatedInvolution_of_subsingleton_orderOf_eq_two hS hx).odd_orderOf_mul
    (S.isConj_of_subsingleton_orderOf_eq hS hx hy) (isOfFinOrder_of_finite _)

/-- **Commuting involutions coincide.** If a Sylow `2`-subgroup `S` of a finite group `G` has at
most one involution, then two commuting involutions of `G` are equal: `G` contains no Klein
four-group. -/
theorem eq_of_commute_of_subsingleton_orderOf_eq_two [Finite G] (S : Sylow 2 G)
    (hS : {s : S | orderOf s = 2}.Subsingleton) (hx : orderOf x = 2) (hy : orderOf y = 2)
    (hxy : Commute x y) : x = y :=
  (S.isIsolatedInvolution_of_subsingleton_orderOf_eq_two hS hy).eq_of_commute
    (S.isConj_of_subsingleton_orderOf_eq hS hy hx) hxy

end Sylow

namespace MulEquiv

/-- **All involutions are conjugate to the central involution.** If `S ≃* QuaternionGroup m` is a
generalized quaternion Sylow `2`-subgroup of a finite group `G`, then every involution of `G` is
conjugate to the image `z` of the unique involution `QuaternionGroup.a m`. Together with
`Sylow.odd_orderOf_mul_of_subsingleton_orderOf_eq_two` and
`MulEquiv.subsingleton_orderOf_eq_two_of_quaternionGroup`, the product of two involutions of `G`
has odd order. -/
theorem isConj_symm_quaternionGroup_a_self_of_orderOf_eq_two [Finite G] {S : Sylow 2 G} {m : ℕ}
    (e : (S : Subgroup G) ≃* QuaternionGroup m) (hx : orderOf x = 2) :
    IsConj ((e.symm (.a m) : S) : G) x := by
  have := Finite.of_equiv _ e.toEquiv
  have := neZero_of_finite_quaternionGroup m
  refine S.isConj_of_subsingleton_orderOf_eq
    e.subsingleton_orderOf_eq_two_of_quaternionGroup ?_ hx
  rw [orderOf_coe, e.symm.orderOf_eq, orderOf_quaternionGroup_a_self]

end MulEquiv
