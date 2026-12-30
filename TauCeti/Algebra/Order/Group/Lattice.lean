/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.PosPart

/-!
# Inequalities in lattice-ordered additive groups

Taking the infimum with a fixed nonnegative element is subadditive on the positive cone.
This inequality gives disjointness of finite sums whose terms are crosswise disjoint. The
absolute values of suprema and infima are bounded by the sum of the absolute values, giving
lattice operations on principal order ideals. The positive and negative parts are bounded by the
absolute value.

In any lattice-ordered additive group (not necessarily commutative), clipping to a symmetric
interval `[-M, M]` via `(-M) ⊔ (M ⊓ x)` is bounded in absolute value by `|M|`
(`TauCeti.abs_sup_inf_le`), fixes elements with `|x| ≤ M` (`TauCeti.sup_neg_inf_eq_self_of_abs_le`),
and for `0 ≤ M` does not increase absolute value (`TauCeti.abs_sup_inf_le_abs`); similarly,
truncating from below at any nonpositive height does not increase absolute value
(`TauCeti.abs_sup_le_abs_of_nonpos`).
-/

public section

/-- Taking the infimum with a nonnegative element is subadditive on nonnegative elements. -/
theorem TauCeti.add_inf_le_inf_add_inf_of_nonneg {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {a b c : E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c := by
  rw [inf_add, add_inf, add_inf]
  refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
  · exact inf_le_left
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ a + c := le_add_of_nonneg_left ha
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + b := le_add_of_nonneg_right hb
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + c := le_add_of_nonneg_left hc

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- A sum of two elements disjoint from a third is disjoint from it. -/
theorem add_inf_eq_zero_of_inf_eq_zero {a b c : E}
    (hac : a ⊓ c = 0) (hbc : b ⊓ c = 0) : (a + b) ⊓ c = 0 := by
  have ha : 0 ≤ a := hac.ge.trans inf_le_left
  have hb : 0 ≤ b := hbc.ge.trans inf_le_left
  have hc : 0 ≤ c := hac.ge.trans inf_le_right
  refine le_antisymm ?_ (le_inf (add_nonneg ha hb) hc)
  simpa only [hac, hbc, zero_add] using add_inf_le_inf_add_inf_of_nonneg ha hb hc

/-- Natural multiples preserve disjointness. -/
theorem nsmul_inf_eq_zero_of_inf_eq_zero {p q : E}
    (hpq : p ⊓ q = 0) (n : ℕ) : n • p ⊓ q = 0 := by
  induction n with
  | zero => rw [zero_nsmul, inf_eq_left.mpr (hpq.ge.trans inf_le_right)]
  | succ n ih =>
    rw [succ_nsmul]
    exact add_inf_eq_zero_of_inf_eq_zero ih hpq

/-- An absolute-value bound is equivalent to two bounds on the vector. -/
protected theorem abs_le {v w : E} : |v| ≤ w ↔ -w ≤ v ∧ v ≤ w := by
  rw [abs_le', and_comm, neg_le]

/-- The positive part is bounded by the absolute value. -/
theorem posPart_le_abs (x : E) : x⁺ ≤ |x| := by
  rw [← posPart_add_negPart]
  exact le_add_of_nonneg_right (negPart_nonneg x)

/-- The negative part is bounded by the absolute value. -/
theorem negPart_le_abs (x : E) : x⁻ ≤ |x| := by
  rw [← posPart_add_negPart]
  exact le_add_of_nonneg_left (posPart_nonneg x)

/-- The absolute value of a supremum is bounded by the sum of the absolute values. -/
theorem abs_sup_le_add (a b : E) : |a ⊔ b| ≤ |a| + |b| := by
  refine abs_le'.2 ⟨sup_le ?_ ?_, ?_⟩
  · exact (le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b))
  · exact (le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a))
  · rw [neg_sup]
    exact inf_le_left.trans ((neg_le_abs a).trans (le_add_of_nonneg_right (abs_nonneg b)))

/-- The absolute value of an infimum is bounded by the sum of the absolute values. -/
theorem abs_inf_le_add (a b : E) : |a ⊓ b| ≤ |a| + |b| := by
  have h := abs_sup_le_add (-a) (-b)
  rwa [← neg_inf, abs_neg, abs_neg, abs_neg] at h

end TauCeti

/-- If `y ∈ [0, x]`, then `2 • y - x` lies in the symmetric interval around zero. -/
theorem TauCeti.abs_two_nsmul_sub_le {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    |2 • y - x| ≤ x := by
  refine abs_le'.2 ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add, two_nsmul]
    exact add_le_add hyx hyx
  · rw [neg_sub, sub_le_self_iff, two_nsmul]
    exact add_nonneg hy hy

/-- The absolute value of a monotone additive map is bounded by its value at the absolute value. -/
theorem TauCeti.abs_apply_le_apply_abs {E A F : Type*}
    [AddCommGroup E] [Lattice E] [AddCommGroup A] [Lattice A]
    [FunLike F E A] [AddMonoidHomClass F E A] (f : F) (hf : Monotone f) (x : E) :
    |f x| ≤ f |x| :=
  sup_le (hf (le_abs_self x)) (by simpa only [map_neg] using hf (neg_le_abs x))

namespace TauCeti

section AddGroup

variable {α : Type*} [AddGroup α] [Lattice α] [AddLeftMono α] [AddRightMono α]

/-- The sup-inf clipping formula is bounded by the absolute value of its height,
including when the height is negative. -/
theorem abs_sup_inf_le (M x : α) : |(-M) ⊔ (M ⊓ x)| ≤ |M| :=
  abs_le'.2 ⟨sup_le (neg_le_abs M) (inf_le_left.trans (le_abs_self M)),
    ((neg_le_neg_iff.2 le_sup_left).trans_eq (neg_neg M)).trans (le_abs_self M)⟩

/-- Truncating from below at a nonpositive height does not increase absolute value. -/
theorem abs_sup_le_abs_of_nonpos {a : α} (ha : a ≤ 0) (x : α) : |x ⊔ a| ≤ |x| :=
  abs_le'.2 ⟨sup_le (le_abs_self x) (ha.trans (abs_nonneg x)),
    (neg_le_neg_iff.2 le_sup_left).trans (neg_le_abs x)⟩

/-- Clipping to a symmetric interval does not increase absolute value. -/
theorem abs_sup_inf_le_abs {M : α} (hM : 0 ≤ M) (x : α) :
    |(-M) ⊔ (M ⊓ x)| ≤ |x| :=
  abs_le'.2 ⟨sup_le ((neg_nonpos.2 hM).trans (abs_nonneg x)) (inf_le_right.trans (le_abs_self x)),
    (neg_le_neg_iff.2 le_sup_right).trans <| by
      rw [neg_inf]
      exact sup_le ((neg_nonpos.2 hM).trans (abs_nonneg x)) (neg_le_abs x)⟩

/-- Clipping to a symmetric interval fixes every element whose absolute value is at most
its height. -/
@[simp]
theorem sup_neg_inf_eq_self_of_abs_le {M x : α} (h : |x| ≤ M) :
    (-M) ⊔ (M ⊓ x) = x := by
  rw [inf_eq_right.2 (abs_le'.1 h).1, sup_eq_right.2 (neg_le.1 (abs_le'.1 h).2)]

end AddGroup

end TauCeti
