/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Hom.GroupNorm
public import Mathlib.Topology.MetricSpace.BundledFun

/-!
# Group seminorms and symmetric subadditive functions

## The pseudometric of a group seminorm

A group seminorm `f` with values in any partially ordered additive commutative monoid gives the
pseudometric `(x, y) ↦ f (x⁻¹ * y)` on the group (`GroupSeminormClass.toPseudoMetric`), as a bundled
function in the sense of Mathlib's `PseudoMetric`. For real-valued seminorms, Mathlib has the
corresponding structure `GroupSeminormClass.toSeminormedGroup`.

## The reverse triangle inequality for unbundled functions

Mathlib proves the reverse triangle inequality `|f x - f y| ≤ f (x / y)` for bundled group
seminorms (`abs_sub_map_le_div`). Here it is stated for an arbitrary function `f` on a group that
is subadditive and invariant under inversion, without requiring `f 1 = 0`; such functions, for
instance word lengths, arise as the length functions of random walks on groups.
-/

public section

namespace GroupSeminormClass

variable {F G Λ : Type*} [Group G] [AddCommMonoid Λ] [PartialOrder Λ] [FunLike F G Λ]
  [GroupSeminormClass F G Λ]

/-- The pseudometric `(x, y) ↦ f (x⁻¹ * y)` on a group given by a group seminorm `f`. -/
@[to_additive /-- The pseudometric `(x, y) ↦ f (-x + y)` on an additive group given by an additive
group seminorm `f`. -/]
def toPseudoMetric (f : F) : PseudoMetric G Λ where
  toFun x y := f (x⁻¹ * y)
  refl' x := by simp
  symm' x y := by rw [← map_inv_eq_map f, mul_inv_rev, inv_inv]
  triangle' x y z := by simpa [mul_assoc] using map_mul_le_add f (x⁻¹ * y) (y⁻¹ * z)

/-- The distance from `x` to `y` in the pseudometric of `f` is `f (x⁻¹ * y)`. -/
@[to_additive (attr := simp)
/-- The distance from `x` to `y` in the pseudometric of `f` is `f (-x + y)`. -/]
theorem toPseudoMetric_apply (f : F) (x y : G) : toPseudoMetric f x y = f (x⁻¹ * y) :=
  (rfl)

end GroupSeminormClass

namespace TauCeti

/-- **Reverse triangle inequality.** A subadditive function `f` on a group that is invariant under
inversion changes by at most `f a` under left multiplication by `a`. -/
@[to_additive /-- **Reverse triangle inequality.** A subadditive function `f` on an additive group
that is invariant under negation changes by at most `f a` under translation by `a`. -/]
theorem abs_map_mul_sub_le_of_map_mul_le_add {α β : Type*} [Group α] [AddCommGroup β]
    [LinearOrder β] [IsOrderedAddMonoid β] {f : α → β} (hmul : ∀ a b, f (a * b) ≤ f a + f b)
    (hinv : ∀ a, f a⁻¹ = f a) (a x : α) : |f (a * x) - f x| ≤ f a := by
  have h := hmul a⁻¹ (a * x)
  rw [inv_mul_cancel_left, hinv] at h
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨hmul a x, h⟩

end TauCeti
