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
import TauCeti.Algebra.Group.Pointwise.Set.Pow

/-!
# Criteria for and examples of Freiman isomorphisms

A map `f` from a cancellative commutative monoid to a commutative monoid is a Freiman isomorphism
of order `n ≠ 0` from a set `A` onto its image as soon as it preserves and reflects equality of
products of `n` elements of `A` (`TauCeti.isMulFreimanIso_image_iff`,
`TauCeti.isAddFreimanIso_image_iff`): by cancellation, injectivity on `A` is automatic. For a
homomorphism from a commutative group to a commutative monoid this says that the kernel meets
`A ^ n / A ^ n` only in `1` (`MonoidHomClass.isMulFreimanIso_image_iff`,
`AddMonoidHomClass.isAddFreimanIso_image_iff`).

The file also gives two families of Freiman isomorphisms:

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

namespace TauCeti

/-- A map from a cancellative commutative monoid to a commutative monoid is a Freiman isomorphism
of order `n ≠ 0` from `A` onto its image if and only if products of `n` elements of `A` are equal
exactly when the products of their images are. -/
@[to_additive /-- A map from an additive cancellative commutative monoid to an additive commutative
monoid is a Freiman isomorphism of order `n ≠ 0` from `A` onto its image if and only if sums of `n`
elements of `A` are equal exactly when the sums of their images are. -/]
theorem isMulFreimanIso_image_iff {α β : Type*} [CancelCommMonoid α] [CommMonoid β] {f : α → β}
    {A : Set α} {n : ℕ} (hn : n ≠ 0) :
    IsMulFreimanIso n A (f '' A) f ↔ ∀ ⦃s t : Multiset α⦄, (∀ ⦃x⦄, x ∈ s → x ∈ A) →
      (∀ ⦃x⦄, x ∈ t → x ∈ A) → Multiset.card s = n → Multiset.card t = n →
        ((s.map f).prod = (t.map f).prod ↔ s.prod = t.prod) := by
  refine ⟨fun h ↦ h.map_prod_eq_map_prod, fun h ↦ ⟨Set.InjOn.bijOn_image ?_, h⟩⟩
  intro a ha b hb hab
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := h (s := a ::ₘ Multiset.replicate n a) (t := b ::ₘ Multiset.replicate n a)
    (by simp +contextual [ha, Multiset.mem_replicate])
    (by simp +contextual [ha, hb, Multiset.mem_replicate]) (by simp) (by simp)
  simpa [hab] using this

end TauCeti

/-- A homomorphism from a commutative group to a commutative monoid is a Freiman isomorphism of
order `n ≠ 0` from `A` onto its image if and only if its kernel meets `A ^ n / A ^ n` only in
`1`. -/
@[to_additive /-- A homomorphism from an additive commutative group to an additive commutative
monoid is a Freiman isomorphism of order `n ≠ 0` from `A` onto its image if and only if its kernel
meets `n • A - n • A` only in `0`. -/]
theorem MonoidHomClass.isMulFreimanIso_image_iff {F G H : Type*} [CommGroup G] [CommMonoid H]
    [FunLike F G H] [MonoidHomClass F G H] (f : F) {A : Set G} {n : ℕ} (hn : n ≠ 0) :
    IsMulFreimanIso n A (f '' A) f ↔ ∀ x ∈ A ^ n / A ^ n, f x = 1 → x = 1 := by
  rw [TauCeti.isMulFreimanIso_image_iff hn]
  simp only [← map_multiset_prod, Set.mem_div, Set.mem_pow_iff_exists_multiset]
  constructor
  · rintro h _ ⟨_, ⟨s, hs, hsA, rfl⟩, _, ⟨t, ht, htA, rfl⟩, rfl⟩ hx
    refine div_eq_one.2 ((h hsA htA hs ht).1 ?_)
    rw [← div_mul_cancel s.prod t.prod, map_mul, hx, one_mul]
  · intro h s t hsA htA hs ht
    refine ⟨fun hst ↦ div_eq_one.1 (h _ ⟨_, ⟨s, hs, hsA, rfl⟩, _, ⟨t, ht, htA, rfl⟩, rfl⟩ ?_),
      fun hst ↦ by rw [hst]⟩
    rw [div_eq_mul_inv, map_mul, hst, ← map_mul, mul_inv_cancel, map_one]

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
