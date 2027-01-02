/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Order.Monoid.Unbundled.MinMax

/-!
# Inequalities in lattice-ordered additive groups

Taking the infimum with a fixed nonnegative element is subadditive on the positive cone.
This inequality gives disjointness of finite sums whose terms are crosswise disjoint. The
absolute values of suprema and infima are bounded by the sum of the absolute values, giving
lattice operations on principal order ideals. The positive and negative parts are bounded by the
absolute value.

In any lattice-ordered additive group (not necessarily commutative), clipping to a symmetric
interval `[-M, M]` via `(-M) ⊔ (M ⊓ x)` is bounded in absolute value by `|M|`
(`TauCeti.abs_neg_sup_inf_le`), fixes elements with `|x| ≤ M`
(`TauCeti.neg_sup_inf_eq_self_of_abs_le`), and for `0 ≤ M` does not increase absolute value
(`TauCeti.abs_neg_sup_inf_le_abs`); similarly, truncating from below at any nonpositive height does
not increase absolute value (`TauCeti.abs_sup_le_abs_of_nonpos`).

Clamping to `[-r, r]` is written `(-r) ⊔ (x ⊓ r)` for sums. It leaves a nonnegative sum nonnegative
when applied to both summands (`TauCeti.neg_sup_inf_add_neg_sup_inf_nonneg`). For `0 ≤ r` it
commutes with negation (`TauCeti.neg_neg_sup_inf`) and does not increase the positive part or the
absolute value of a sum (`TauCeti.neg_sup_inf_add_neg_sup_inf_le`,
`TauCeti.abs_neg_sup_inf_add_neg_sup_inf_le`). These use the classical theorem of Birkhoff and Fuchs
that every lattice-ordered group, commutative or not, is a distributive lattice
(`Group.toDistribLattice`, `AddGroup.toDistribLattice`).

In a lattice-ordered abelian group, `|x - y| + |y - z| = |x - z|` for `y` between `x ⊓ z` and
`x ⊔ z` (`TauCeti.abs_sub_add_abs_sub_of_inf_le_of_le_sup`). The median
`u = 0 ⊔ (a ⊓ b) + 0 ⊓ (a ⊔ b)` of `0`, `a` and `b` is the common initial segment of `a` and `b`:
it satisfies `|u| + |a - u| = |a|` (`TauCeti.abs_zero_sup_inf_add_zero_inf_sup_add_abs_sub`) and
`2 • |u| = |a| + |b| - |b - a|` (`TauCeti.two_nsmul_abs_zero_sup_inf_add_zero_inf_sup`).

## References

* G. Birkhoff, *Lattice-ordered groups*, Ann. of Math. (2) 43 (1942), 298–331.
* L. Fuchs, *Partially ordered algebraic systems*, Pergamon Press, 1963.
-/

public section

/-- Every lattice-ordered group, commutative or not, is a distributive lattice (Birkhoff 1942,
Fuchs 1963). The commutative case is `CommGroup.toDistribLattice`. -/
@[to_additive /-- Every lattice-ordered additive group, commutative or not, is a distributive
lattice (Birkhoff 1942, Fuchs 1963). The commutative case is `AddCommGroup.toDistribLattice`. -/]
abbrev Group.toDistribLattice (α : Type*) [Group α] [Lattice α] [MulLeftMono α]
    [MulRightMono α] : DistribLattice α :=
  .ofInfSupLe fun z x y ↦ by
    suffices h : ∀ u, z ⊓ x ≤ u → z ⊓ y ≤ u → z ⊓ (x ⊔ y) ≤ u from h _ le_sup_left le_sup_right
    intro u hx hy
    -- Both `x` and `y`, hence `x ⊔ y`, are at most `((x ⊔ y) / z ⊔ 1) * u`.
    have key {v : α} (hv : v ≤ x ⊔ y) (hu : z ⊓ v ≤ u) : v ≤ ((x ⊔ y) / z ⊔ 1) * u :=
      calc v = (v / z ⊔ 1) * (z ⊓ v) := by
            rw [← div_self' v, ← div_inf, inf_comm, div_mul_cancel]
        _ ≤ _ := mul_le_mul' (sup_le_sup_right (div_le_div_right hv z) 1) hu
    calc z ⊓ (x ⊔ y) = ((x ⊔ y) / z ⊔ 1)⁻¹ * (x ⊔ y) := by
          rw [inv_sup, inv_div, inv_one, inf_mul, div_mul_cancel, one_mul]
      _ ≤ u := inv_mul_le_iff_le_mul.2 (sup_le (key le_sup_left hx) (key le_sup_right hy))

/-- Taking the infimum with a nonnegative element is subadditive on nonnegative elements. -/
theorem TauCeti.add_inf_le_inf_add_inf_of_nonneg {E : Type*}
    [AddGroup E] [SemilatticeInf E] [AddLeftMono E] [AddRightMono E] {a b c : E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c :=
  inf_le_inf_add_inf_of_nonneg (fun a ↦ (OrderIso.addLeft a).map_inf)
    (fun a b c ↦ (OrderIso.addRight c).map_inf a b) ha hb hc le_rfl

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
theorem abs_neg_sup_inf_le (M x : α) : |(-M) ⊔ (M ⊓ x)| ≤ |M| :=
  abs_le'.2 ⟨sup_le (neg_le_abs M) (inf_le_left.trans (le_abs_self M)),
    ((neg_le_neg_iff.2 le_sup_left).trans_eq (neg_neg M)).trans (le_abs_self M)⟩

/-- Truncating from below at a nonpositive height does not increase absolute value. -/
theorem abs_sup_le_abs_of_nonpos {a : α} (ha : a ≤ 0) (x : α) : |x ⊔ a| ≤ |x| :=
  abs_le'.2 ⟨sup_le (le_abs_self x) (ha.trans (abs_nonneg x)),
    (neg_le_neg_iff.2 le_sup_left).trans (neg_le_abs x)⟩

/-- Clipping to a symmetric interval does not increase absolute value. -/
theorem abs_neg_sup_inf_le_abs {M : α} (hM : 0 ≤ M) (x : α) :
    |(-M) ⊔ (M ⊓ x)| ≤ |x| := by
  have hM' : -M ≤ 0 := neg_nonpos.2 hM
  rw [sup_comm]
  refine (abs_sup_le_abs_of_nonpos hM' _).trans ?_
  rw [← abs_neg (M ⊓ x), neg_inf, sup_comm, ← abs_neg x]
  exact abs_sup_le_abs_of_nonpos hM' (-x)

/-- Clipping to a symmetric interval fixes every element whose absolute value is at most
its height. -/
@[simp]
theorem neg_sup_inf_eq_self_of_abs_le {M x : α} (h : |x| ≤ M) :
    (-M) ⊔ (M ⊓ x) = x := by
  rw [inf_eq_right.2 (abs_le'.1 h).1, sup_eq_right.2 (neg_le.1 (abs_le'.1 h).2)]

/-- Negation commutes with clamping to a symmetric interval `[-r, r]`. -/
theorem neg_neg_sup_inf {r : α} (hr : 0 ≤ r) (x : α) :
    -((-r) ⊔ (x ⊓ r)) = (-r) ⊔ (-x ⊓ r) := by
  let : DistribLattice α := AddGroup.toDistribLattice α
  rw [neg_sup, neg_neg, neg_inf, inf_sup_left, inf_eq_right.2 ((neg_nonpos.2 hr).trans hr),
    sup_comm, inf_comm]

/-- Clamping two elements with nonnegative sum to `[-r, r]` leaves a nonnegative sum. -/
theorem neg_sup_inf_add_neg_sup_inf_nonneg {r a b : α} (h : 0 ≤ a + b) :
    0 ≤ ((-r) ⊔ (a ⊓ r)) + ((-r) ⊔ (b ⊓ r)) := by
  let : DistribLattice α := AddGroup.toDistribLattice α
  rw [← neg_le_iff_add_nonneg, neg_sup, neg_neg, neg_inf, inf_sup_left]
  exact sup_le ((inf_comm _ _).trans_le (inf_le_inf_right r (neg_le_iff_add_nonneg.2 h))
    |>.trans le_sup_right) (inf_le_right.trans le_sup_left)

/-- Clamping both summands to the same symmetric interval does not increase the positive part of
their sum. -/
theorem neg_sup_inf_add_neg_sup_inf_le {r : α} (hr : 0 ≤ r) (a b : α) :
    ((-r) ⊔ (a ⊓ r)) + ((-r) ⊔ (b ⊓ r)) ≤ (a + b) ⊔ 0 := by
  rw [← le_sub_iff_add_le, sub_eq_add_neg, neg_neg_sup_inf hr]
  -- Clamping `a = (a + b) + -b` raises the clamped value of `-b` by at most `(a + b) ⊔ 0`.
  have h (y : α) : y ≤ ((a + b) ⊔ 0) + y := le_add_of_nonneg_left le_sup_right
  refine sup_le (le_sup_left.trans (h _)) ?_
  refine le_trans ?_ (add_le_add_right le_sup_right _)
  rw [add_inf]
  refine inf_le_inf ?_ (h r)
  rw [← sub_le_iff_le_add, sub_neg_eq_add]
  exact le_sup_left

/-- Clamping both summands to the same symmetric interval does not increase the absolute
value of their sum. -/
theorem abs_neg_sup_inf_add_neg_sup_inf_le {r : α} (hr : 0 ≤ r) (a b : α) :
    |((-r) ⊔ (a ⊓ r)) + ((-r) ⊔ (b ⊓ r))| ≤ |a + b| := by
  refine abs_le'.2 ⟨(neg_sup_inf_add_neg_sup_inf_le hr a b).trans
    (sup_le (le_abs_self _) (abs_nonneg _)), ?_⟩
  rw [neg_add_rev, neg_neg_sup_inf hr, neg_neg_sup_inf hr]
  refine (neg_sup_inf_add_neg_sup_inf_le hr (-b) (-a)).trans ?_
  rw [← neg_add_rev]
  exact sup_le (neg_le_abs _) (abs_nonneg _)

end AddGroup

section AddCommGroup

variable {α : Type*} [AddCommGroup α] [Lattice α] [AddLeftMono α]

/-- If `y` lies between `x ⊓ z` and `x ⊔ z`, then the distances from `x` to `y` and from `y` to `z`
add up to the distance from `x` to `z`. -/
theorem abs_sub_add_abs_sub_of_inf_le_of_le_sup {x y z : α} (h₁ : x ⊓ z ≤ y) (h₂ : y ≤ x ⊔ z) :
    |x - y| + |y - z| = |x - z| := by
  let : DistribLattice α := AddCommGroup.toDistribLattice α
  have hsup : (x ⊔ y) + (y ⊔ z) = y + (x ⊔ z) := by
    rw [← inf_add_sup (x ⊔ y), sup_comm x y, ← sup_inf_left, sup_eq_left.2 h₁, sup_sup_sup_comm,
      sup_idem, sup_eq_right.2 h₂]
  have hinf : (x ⊓ y) + (y ⊓ z) = y + (x ⊓ z) := by
    rw [← inf_add_sup (x ⊓ y), inf_comm x y, ← inf_sup_left, inf_eq_left.2 h₂, inf_inf_inf_comm,
      inf_idem, inf_eq_right.2 h₁, add_comm]
  rw [abs_sub_comm x y, abs_sub_comm y z, abs_sub_comm x z, ← sup_sub_inf_eq_abs_sub,
    ← sup_sub_inf_eq_abs_sub, ← sup_sub_inf_eq_abs_sub, sub_add_sub_comm, hsup, hinf,
    add_sub_add_left_eq_sub]

/-- The median `u = 0 ⊔ (a ⊓ b) + 0 ⊓ (a ⊔ b)` of `0`, `a` and `b` lies between `0` and `a`:
`|u| + |a - u| = |a|`. -/
theorem abs_zero_sup_inf_add_zero_inf_sup_add_abs_sub (a b : α) :
    |(0 ⊔ (a ⊓ b)) + (0 ⊓ (a ⊔ b))| + |a - ((0 ⊔ (a ⊓ b)) + (0 ⊓ (a ⊔ b)))| = |a| := by
  simpa only [zero_sub, abs_neg, abs_sub_comm a] using
    abs_sub_add_abs_sub_of_inf_le_of_le_sup (x := 0) (z := a)
      ((inf_le_inf_left 0 le_sup_left).trans (le_add_of_nonneg_left le_sup_left))
      ((add_le_of_nonpos_right inf_le_left).trans (sup_le_sup_left inf_le_left 0))

/-- Twice the absolute value of the median `u = 0 ⊔ (a ⊓ b) + 0 ⊓ (a ⊔ b)` of `0`, `a` and `b` is
`|a| + |b| - |b - a|`: `u` is the common initial segment of `a` and `b`. -/
theorem two_nsmul_abs_zero_sup_inf_add_zero_inf_sup (a b : α) :
    2 • |(0 ⊔ (a ⊓ b)) + (0 ⊓ (a ⊔ b))| = |a| + |b| - |b - a| := by
  have ha := abs_zero_sup_inf_add_zero_inf_sup_add_abs_sub a b
  have hb := abs_zero_sup_inf_add_zero_inf_sup_add_abs_sub b a
  rw [inf_comm b a, sup_comm b a] at hb
  have hsum (y : α) : (0 ⊔ y) + (0 ⊓ y) = y := by rw [add_comm, inf_add_sup, zero_add]
  have hab := abs_sub_add_abs_sub_of_inf_le_of_le_sup (x := b) (z := a)
    (y := (0 ⊔ (a ⊓ b)) + (0 ⊓ (a ⊔ b)))
    (by
      rw [inf_comm b a]
      exact (hsum _).ge.trans (add_le_add_right (inf_le_inf_left 0 inf_le_sup) _))
    (by
      rw [sup_comm b a]
      exact (add_le_add_left (sup_le_sup_left inf_le_sup 0) _).trans (hsum _).le)
  rw [abs_sub_comm _ a] at hab
  rw [← ha, ← hb, ← hab, two_nsmul]
  abel

end AddCommGroup

end TauCeti
