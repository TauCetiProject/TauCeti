/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Nat.Cast.Order.Ring
import TauCeti.Algebra.CharP.Interval

/-!
# Examples of Freiman isomorphisms

This file gives two families of Freiman isomorphisms:

* `Set.isMulFreimanIso_smul`, `Set.isAddFreimanIso_vadd`: translation by an element `a`, from a
  set `s` to its translate, of every order;
* `CharP.isAddFreimanIso_intCast`: the cast of integers to a group of characteristic `p`, such as
  reduction modulo `p`, on a set of integers contained in an interval `[a, b]`, of every order
  `n ≠ 0` with `n * (b - a) < p`. This lets questions about sums of integers in an interval be
  moved to a finite cyclic group.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press, 2006, Section 5.3.
-/

public section

open scoped Pointwise

/-- Translation by `a` is a Freiman isomorphism of every order from `s` to `a • s`. -/
@[to_additive /-- Translation by `a` is a Freiman isomorphism of every order from `s` to
`a +ᵥ s`. -/]
theorem Set.isMulFreimanIso_smul {G : Type*} [CancelCommMonoid G] (s : Set G) (n : ℕ) (a : G) :
    IsMulFreimanIso n s (a • s) (a * ·) where
  bijOn := by
    simp_rw [← Set.image_smul, smul_eq_mul]
    exact (mul_right_injective a).injOn.bijOn_image
  map_prod_eq_map_prod u v _ _ hu hv := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_mul]
    simp [hu, hv]

/-- **No wrap-around principle** for integer intervals: if `n ≠ 0` and `n * (b - a) < p`,
then on a set of integers contained in `[a, b]` the cast to an additive group with one of
characteristic `p`, such as `ZMod p`, is a Freiman isomorphism of order `n` onto its image. -/
theorem CharP.isAddFreimanIso_intCast (R : Type*) [AddCommGroupWithOne R] {n p : ℕ} [CharP R p]
    (hn : n ≠ 0) {a b : ℤ} (hp : n * (b - a) < p) {s : Set ℤ} (hs : s ⊆ Set.Icc a b) :
    IsAddFreimanIso n s ((Int.cast : ℤ → R) '' s) Int.cast := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hab : 0 ≤ b - a := sub_nonneg.2 ((hs hx).1.trans (hs hx).2)
  have : NeZero p := ⟨by rintro rfl; exact hp.not_ge (mul_nonneg n.cast_nonneg hab)⟩
  have hn1 : (1 : ℤ) ≤ n := mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hsum {w : Multiset ℤ} (hw : ∀ ⦃x⦄, x ∈ w → x ∈ s) (hc : Multiset.card w = n) :
      w.sum ∈ Set.Icc (n * a) (n * b) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← hc]
    exact ⟨Multiset.card_nsmul_le_sum fun x hx ↦ (hs (hw hx)).1,
      Multiset.sum_le_card_nsmul _ _ fun x hx ↦ (hs (hw hx)).2⟩
  refine ⟨Set.InjOn.bijOn_image (Set.InjOn.mono hs ?_), fun u v hu hv hcu hcv ↦ ?_⟩
  · exact (intCast_injOn_Icc_iff R p a b).2 ((le_mul_of_one_le_left hab hn1).trans_lt hp)
  · rw [← Int.cast_multiset_sum, ← Int.cast_multiset_sum]
    exact ((intCast_injOn_Icc_iff R p (n * a) (n * b)).2 (by rwa [← mul_sub])).eq_iff
      (hsum hu hcu) (hsum hv hcv)
