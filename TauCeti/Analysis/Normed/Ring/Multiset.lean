/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Norm bounds for multiset products in seminormed commutative rings

In a seminormed commutative ring `α`, submultiplicativity of the norm extends to nonempty multiset
products (`Multiset.norm_prod_le'`), and to arbitrary multiset products when `‖(1 : α)‖ = 1`
(`Multiset.norm_prod_le`). Uniform factor bounds `‖f x‖ ≤ B` then yield power bounds `B ^ s.card`
(`Multiset.norm_prod_le_pow_card`, `Multiset.norm_prod_map_le_pow_card`). These are the `Multiset`
counterparts of `List.norm_prod_le` and `Finset.norm_prod_le`. If `‖(1 : α)‖ ≤ 1`, the triangle
inequality bounds the elementary symmetric functions: `‖s.esymm k‖ ≤ (s.map norm).esymm k`
(`Multiset.norm_esymm_le_esymm_map_norm`). If `‖(1 : α)‖ = 1` and the elements of `s` have norm at
most `M`, then `‖s.esymm k‖ ≤ s.card.choose k * M ^ k` (`Multiset.norm_esymm_le`).
Bounds for the factors also bound the products of the differences of the elements of a multiset.

## Main results

* `Multiset.norm_prod_le'`, `Multiset.norm_prod_le`: submultiplicativity of `norm` on multiset
  products.
* `Multiset.norm_prod_le_pow_card`, `Multiset.norm_prod_map_le_pow_card`: uniform factor bounds give
  `‖(s.map f).prod‖ ≤ B ^ s.card`.
* `Multiset.norm_esymm_le_esymm_map_norm`: the triangle inequality for elementary symmetric
  functions.
* `Multiset.norm_esymm_le`: the bound of the elementary symmetric functions by a uniform bound on
  the elements.
* `Multiset.norm_prod_map_prod_map_sub_erase_le`,
  `Multiset.norm_prod_map_prod_map_sub_filter_ne_le`: if `‖x‖ ≤ r` on `s`, the product of the
  differences over pairs of distinct positions, or (for `1 ≤ 2 * r`) over pairs of positions with
  distinct values (multiplicities kept), has norm at most `(2 * r) ^ (s.card * (s.card - 1))`.
-/

public section

namespace Multiset

variable {ι α : Type*}

/-- In a seminormed commutative ring, the norm of a nonempty multiset product is at most the
product of the norms. -/
theorem norm_prod_le' [SeminormedCommRing α] (s : Multiset α) (hs : s ≠ 0) :
    ‖s.prod‖ ≤ (s.map norm).prod := by
  rcases s with ⟨l⟩
  have hl : l ≠ [] := by simpa using hs
  simpa using List.norm_prod_le' hl

/-- In a seminormed commutative ring with `‖1‖ = 1`, the norm of a multiset product is at most the
product of the norms. -/
theorem norm_prod_le [SeminormedCommRing α] [NormOneClass α] (s : Multiset α) :
    ‖s.prod‖ ≤ (s.map norm).prod := by
  rcases s with ⟨l⟩
  simpa using l.norm_prod_le

/-- If every element of `s` has norm at most `B`, then `‖s.prod‖ ≤ B ^ s.card`. -/
theorem norm_prod_le_pow_card [SeminormedCommRing α] [NormOneClass α] (s : Multiset α) {B : ℝ}
    (hs : ∀ x ∈ s, ‖x‖ ≤ B) : ‖s.prod‖ ≤ B ^ s.card := by
  refine s.norm_prod_le.trans ?_
  simpa using prod_map_le_prod_map₀ norm (fun _ ↦ B) (fun _ _ ↦ norm_nonneg _) hs

/-- If `‖f x‖ ≤ B` for every `x ∈ s`, then `‖(s.map f).prod‖ ≤ B ^ s.card`. -/
theorem norm_prod_map_le_pow_card [SeminormedCommRing α] [NormOneClass α] (s : Multiset ι)
    (f : ι → α) {B : ℝ} (hf : ∀ x ∈ s, ‖f x‖ ≤ B) : ‖(s.map f).prod‖ ≤ B ^ s.card := by
  simpa using (s.map f).norm_prod_le_pow_card (by simpa using hf)

/-- **The triangle inequality for elementary symmetric functions.** If `‖(1 : α)‖ ≤ 1`, the norm of
`s.esymm k` is at most the elementary symmetric function `esymm k` of the norms of the elements of
`s`. -/
theorem norm_esymm_le_esymm_map_norm [SeminormedCommRing α] (h_one : ‖(1 : α)‖ ≤ 1)
    (s : Multiset α) (k : ℕ) : ‖s.esymm k‖ ≤ (s.map norm).esymm k := by
  rw [esymm, esymm, powersetCard_map, map_map]
  refine (norm_multiset_sum_le _).trans ?_
  rw [map_map]
  exact sum_map_le_sum_map _ _ fun t _ ↦
    le_prod_of_submultiplicative_of_nonneg norm norm_nonneg h_one norm_mul_le t

/-- **Elementary symmetric functions are bounded by the elements.** If every element of a
multiset `s` has norm at most `M`, then `‖s.esymm k‖ ≤ s.card.choose k * M ^ k`. Since the
coefficients of `∏_{a ∈ s} (X - a)` are `± s.esymm k`, this bounds the coefficients of a monic
polynomial by its roots. The proof generalizes the elementary-symmetric-function argument inside
the proof of Mathlib's `Polynomial.coeff_le_of_roots_le` from normed fields. -/
theorem norm_esymm_le [SeminormedCommRing α] [NormOneClass α] {s : Multiset α} {M : ℝ}
    (hM : ∀ a ∈ s, ‖a‖ ≤ M) (k : ℕ) :
    ‖s.esymm k‖ ≤ (card s).choose k * M ^ k := by
  refine (s.norm_esymm_le_esymm_map_norm norm_one.le k).trans ?_
  rw [esymm, powersetCard_map, map_map]
  refine (sum_le_card_nsmul _ (M ^ k) fun r hr ↦ ?_).trans_eq ?_
  · obtain ⟨t, ht, rfl⟩ := mem_map.1 hr
    rw [mem_powersetCard] at ht
    rw [Function.comp_apply, ← ht.2]
    calc (t.map norm).prod ≤ (t.map fun _ ↦ M).prod :=
          prod_map_le_prod_map₀ _ _ (fun a _ ↦ norm_nonneg a) fun a ha ↦
            hM a (mem_of_le ht.1 ha)
      _ = M ^ card t := by rw [map_const', prod_replicate]
  · rw [card_map, card_powersetCard, nsmul_eq_mul]

/-- If every element of `s` has norm at most `r`, then the product of the differences `x - y` over
the ordered pairs of distinct positions of `s` has norm at most `(2 * r) ^ (n * (n - 1))`, where
`n = s.card`. -/
theorem norm_prod_map_prod_map_sub_erase_le [SeminormedCommRing α] [NormOneClass α] [DecidableEq α]
    (s : Multiset α) {r : ℝ} (hs : ∀ x ∈ s, ‖x‖ ≤ r) :
    ‖(s.map fun x ↦ ((s.erase x).map fun y ↦ x - y).prod).prod‖ ≤
      (2 * r) ^ (s.card * (s.card - 1)) := by
  rw [mul_comm s.card, pow_mul]
  refine s.norm_prod_map_le_pow_card (α := α) _ fun x hx ↦ ?_
  rw [← Nat.pred_eq_sub_one, ← card_erase_of_mem hx]
  refine (s.erase x).norm_prod_map_le_pow_card (α := α) _ fun y hy ↦ ?_
  rw [two_mul]
  exact (norm_sub_le x y).trans (add_le_add (hs x hx) (hs y (mem_of_mem_erase hy)))

/-- If every element of `s` has norm at most `r` and `1 ≤ 2 * r`, then the product of the
differences `x - y` over the ordered pairs of positions of `s` with distinct values has norm at
most `(2 * r) ^ (n * (n - 1))`, where `n = s.card`. Multiplicities are kept. -/
theorem norm_prod_map_prod_map_sub_filter_ne_le [SeminormedCommRing α] [NormOneClass α]
    [DecidableEq α] (s : Multiset α) {r : ℝ} (hr : 1 ≤ 2 * r) (hs : ∀ x ∈ s, ‖x‖ ≤ r) :
    ‖(s.map fun x ↦ ((s.filter (x ≠ ·)).map fun y ↦ x - y).prod).prod‖ ≤
      (2 * r) ^ (s.card * (s.card - 1)) := by
  rw [mul_comm s.card, pow_mul]
  refine s.norm_prod_map_le_pow_card (α := α) _ fun x hx ↦ ?_
  have hle : s.filter (x ≠ ·) ≤ s.erase x := by
    conv_lhs => rw [← cons_erase hx]
    rw [filter_cons_of_neg (p := (x ≠ ·)) _ (by simp)]
    exact filter_le _ _
  rw [← Nat.pred_eq_sub_one, ← card_erase_of_mem hx]
  refine le_trans ?_ (pow_le_pow_right₀ hr (card_le_card hle))
  refine (s.filter (x ≠ ·)).norm_prod_map_le_pow_card (α := α) _ fun y hy ↦ ?_
  rw [two_mul]
  exact (norm_sub_le x y).trans (add_le_add (hs x hx) (hs y (mem_of_mem_filter hy)))

end Multiset
