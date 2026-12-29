/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Descartes quadruples and their swaps

Four pairwise tangent circles with disjoint interiors have oriented curvatures `a₀, a₁, a₂, a₃` with
`(a₀ + a₁ + a₂ + a₃)² = 2 (a₀² + a₁² + a₂² + a₃²)` and positive sum. This file studies the
quadruples with these two properties, the *Descartes quadruples*, over an ordered commutative ring:
the real ones are the curvature quadruples of circles, and those over `ℤ` are the integral ones.

The equation is quadratic in each entry with leading coefficient `-1`, and replacing one entry by
the other root is the *swap* `S_i`, which replaces `a_i` by `2 ∑_{j ≠ i} a_j - a_i`. Geometrically
it replaces one of the four circles by the other circle tangent to the remaining three. Swaps are
involutions which preserve Descartes quadruples.

Quadruples are functions `Fin 4 → R`, so that permutations of the entries are precompositions.

## Main definitions

* `TauCeti.descartesForm`: the Descartes form `Q_D(a) = (∑ aᵢ)² - 2 ∑ aᵢ²`.
* `TauCeti.descartesSwap i`: the swap `S_i`, defined on all quadruples.
* `TauCeti.IsDescartesQuadruple`: the quadruples with `Q_D(a) = 0` and `∑ aᵢ > 0`.

## Main results

* `TauCeti.descartesForm_update`: the factorisation of the Descartes form as a quadratic in one
  entry.
* `TauCeti.descartesForm_descartesSwap`: swaps preserve the Descartes form.
* `TauCeti.isDescartesQuadruple_descartesSwap_iff`: swaps preserve Descartes quadruples.
* `TauCeti.IsDescartesQuadruple.add_nonneg`: two entries of a Descartes quadruple have
  nonnegative sum.
* `TauCeti.IsDescartesQuadruple.lt_of_sum_lt_two_mul`: an entry which exceeds the sum of the other
  three is larger than each of them.

## References

* R. L. Graham, J. C. Lagarias, C. L. Mallows, A. R. Wilks and C. H. Yan, *Apollonian circle
  packings: number theory*, J. Number Theory 100 (2003), 1–45, §§1–2.
* J. C. Lagarias, C. L. Mallows and A. R. Wilks, *Beyond the Descartes circle theorem*,
  Amer. Math. Monthly 109 (2002), 338–361, §1.
-/

public section

namespace TauCeti

open Finset

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### The Descartes form -/

/-- The Descartes form `Q_D(a) = (∑ aᵢ)² - 2 ∑ aᵢ²` of a quadruple `a : Fin 4 → R`. -/
def descartesForm (a : Fin 4 → R) : R :=
  (∑ i, a i) ^ 2 - 2 * ∑ i, a i ^ 2

/-- The defining formula of the Descartes form. -/
theorem descartesForm_def (a : Fin 4 → R) :
    descartesForm a = (∑ i, a i) ^ 2 - 2 * ∑ i, a i ^ 2 :=
  (rfl)

/-- The Descartes form is symmetric. -/
@[simp]
theorem descartesForm_comp_perm (a : Fin 4 → R) (σ : Equiv.Perm (Fin 4)) :
    descartesForm (a ∘ σ) = descartesForm a := by
  simp only [descartesForm_def, Function.comp_apply, Equiv.sum_comp σ a,
    Equiv.sum_comp σ fun i => a i ^ 2]

/-- The Descartes form commutes with ring homomorphisms. -/
theorem descartesForm_ringHom_comp (a : Fin 4 → R) (f : R →+* S) :
    descartesForm (f ∘ a) = f (descartesForm a) := by
  simp [descartesForm_def, map_sum, map_ofNat]

/-- The Descartes form is even. -/
@[simp]
theorem descartesForm_neg (a : Fin 4 → R) : descartesForm (-a) = descartesForm a := by
  simp [descartesForm_def]

/-! ### Swaps -/

/-- The swap `S_i` of a quadruple: it replaces the entry `a i` by `2 ∑_{j ≠ i} a j - a i` and keeps
the other three. -/
def descartesSwap (i : Fin 4) (a : Fin 4 → R) : Fin 4 → R :=
  Function.update a i (2 * ∑ j ∈ univ.erase i, a j - a i)

/-- The swap `S_i` keeps the entries other than the `i`-th. -/
@[simp]
theorem descartesSwap_apply_of_ne {i j : Fin 4} (h : j ≠ i) (a : Fin 4 → R) :
    descartesSwap i a j = a j := by
  rw [descartesSwap, Function.update_of_ne h]

/-- The swap `S_i` replaces the `i`-th entry `a i` by `2 ∑_{j ≠ i} a j - a i`. -/
theorem descartesSwap_apply_self (i : Fin 4) (a : Fin 4 → R) :
    descartesSwap i a i = 2 * ∑ j ∈ univ.erase i, a j - a i := by
  rw [descartesSwap, Function.update_self]

/-- The new entry of a swap in terms of the sum of all four entries. -/
theorem descartesSwap_apply_self_eq (i : Fin 4) (a : Fin 4 → R) :
    descartesSwap i a i = 2 * ∑ j, a j - 3 * a i := by
  rw [descartesSwap_apply_self, ← add_sum_erase univ a (mem_univ i)]
  ring

/-- Updating the `i`-th entry of a quadruple to its value after the swap `S_i` performs the
swap. -/
@[simp]
theorem update_descartesSwap_apply_self (i : Fin 4) (a : Fin 4 → R) :
    Function.update a i (descartesSwap i a i) = descartesSwap i a := by
  rw [descartesSwap_apply_self, descartesSwap]

/-- The sum of the entries after a swap. -/
theorem sum_descartesSwap (i : Fin 4) (a : Fin 4 → R) :
    ∑ j, descartesSwap i a j = 3 * ∑ j, a j - 4 * a i := by
  rw [← add_sum_erase univ _ (mem_univ i), descartesSwap_apply_self_eq,
    sum_congr rfl fun j hj => descartesSwap_apply_of_ne (ne_of_mem_erase hj) a,
    ← add_sum_erase univ a (mem_univ i)]
  ring

/-- Swapping twice in the same place gives back the original quadruple. -/
@[simp]
theorem descartesSwap_descartesSwap (i : Fin 4) (a : Fin 4 → R) :
    descartesSwap i (descartesSwap i a) = a := by
  ext j
  obtain rfl | h := eq_or_ne j i
  · rw [descartesSwap_apply_self_eq, sum_descartesSwap, descartesSwap_apply_self_eq]
    ring
  · simp [h]

/-- Each swap is an involution. -/
theorem descartesSwap_involutive (i : Fin 4) :
    Function.Involutive (descartesSwap i : (Fin 4 → R) → Fin 4 → R) :=
  descartesSwap_descartesSwap i

/-- The swap at `i` fixes a quadruple exactly when the `i`-th entry is the sum of the other
three. -/
theorem descartesSwap_eq_self_iff [NoZeroDivisors R] [NeZero (2 : R)] {i : Fin 4}
    {a : Fin 4 → R} : descartesSwap i a = a ↔ 2 * a i = ∑ j, a j := by
  rw [descartesSwap, Function.update_eq_self_iff, ← descartesSwap_apply_self,
    descartesSwap_apply_self_eq]
  exact ⟨fun h => mul_left_cancel₀ two_ne_zero (by linear_combination -h),
    fun h => by linear_combination -2 * h⟩

/-- Permutations of the entries normalise the swaps. -/
theorem descartesSwap_comp_perm (i : Fin 4) (a : Fin 4 → R) (σ : Equiv.Perm (Fin 4)) :
    descartesSwap i (a ∘ σ) = descartesSwap (σ i) a ∘ σ := by
  ext j
  obtain rfl | h := eq_or_ne j i
  · simp [descartesSwap_apply_self_eq, Equiv.sum_comp σ a]
  · simp [h]

/-- Swaps commute with ring homomorphisms. -/
theorem descartesSwap_ringHom_comp (i : Fin 4) (a : Fin 4 → R) (f : R →+* S) :
    descartesSwap i (f ∘ a) = f ∘ descartesSwap i a := by
  ext j
  obtain rfl | h := eq_or_ne j i
  · simp [descartesSwap_apply_self, map_sum, map_ofNat]
  · simp [h]

/-- As a polynomial in its `i`-th entry `x`, the Descartes form minus its value at `a` is
`-(x - a i) (x - a' i)`, where `a'` is the swap of `a` at `i`. -/
theorem descartesForm_update (a : Fin 4 → R) (i : Fin 4) (x : R) :
    descartesForm (Function.update a i x) =
      descartesForm a - (x - a i) * (x - descartesSwap i a i) := by
  have h (f : Fin 4 → R) : ∑ j, f j = f i + ∑ j ∈ univ.erase i, f j :=
    (add_sum_erase univ f (mem_univ i)).symm
  have h₁ : ∑ j ∈ univ.erase i, Function.update a i x j = ∑ j ∈ univ.erase i, a j :=
    sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  have h₂ : ∑ j ∈ univ.erase i, Function.update a i x j ^ 2 = ∑ j ∈ univ.erase i, a j ^ 2 :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [descartesForm_def, descartesForm_def, descartesSwap_apply_self, h, h a,
    h fun j => Function.update a i x j ^ 2, h fun j => a j ^ 2, h₁, h₂, Function.update_self]
  ring

/-- The values of the `i`-th entry which keep the Descartes form of a quadruple are the present
value and the value after the swap. -/
theorem descartesForm_update_eq_iff [NoZeroDivisors R] {a : Fin 4 → R} {i : Fin 4} {x : R} :
    descartesForm (Function.update a i x) = descartesForm a ↔
      x = a i ∨ x = descartesSwap i a i := by
  rw [descartesForm_update, sub_eq_self, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Swaps preserve the Descartes form. -/
@[simp]
theorem descartesForm_descartesSwap (i : Fin 4) (a : Fin 4 → R) :
    descartesForm (descartesSwap i a) = descartesForm a := by
  rw [← update_descartesSwap_apply_self, descartesForm_update, sub_self, mul_zero, sub_zero]

/-- Two indices of a quadruple are complemented by two others, and sums over the quadruple split
accordingly. -/
private theorem exists_sum_eq_add_add {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l, k ≠ l ∧ ∀ f : Fin 4 → R, ∑ m, f m = f i + f j + (f k + f l) := by
  have key : ∀ i j : Fin 4, i ≠ j → ∃ k l, k ≠ l ∧ i ∉ ({j, k, l} : Finset (Fin 4)) ∧
      j ∉ ({k, l} : Finset (Fin 4)) ∧ univ = ({i, j, k, l} : Finset (Fin 4)) := by
    decide
  obtain ⟨k, l, hkl, hi, hj, huniv⟩ := key i j hij
  refine ⟨k, l, hkl, fun f => ?_⟩
  rw [huniv, sum_insert hi, sum_insert hj, sum_pair hkl, add_assoc]

end CommRing

/-! ### Descartes quadruples -/

section Ordered

variable {R S : Type*} [CommRing R] [LinearOrder R] [CommRing S] [LinearOrder S]

/-- A *Descartes quadruple* over an ordered commutative ring: a zero of the Descartes form whose
entries have positive sum. -/
@[mk_iff]
structure IsDescartesQuadruple (a : Fin 4 → R) : Prop where
  /-- The Descartes form vanishes. -/
  descartesForm_eq_zero : descartesForm a = 0
  /-- The sum of the entries is positive. -/
  sum_pos : 0 < ∑ i, a i

/-- The definition of a Descartes quadruple as an equation between the entries. -/
theorem isDescartesQuadruple_iff_sq_sum_eq {a : Fin 4 → R} :
    IsDescartesQuadruple a ↔ (∑ i, a i) ^ 2 = 2 * ∑ i, a i ^ 2 ∧ 0 < ∑ i, a i := by
  rw [isDescartesQuadruple_iff, descartesForm_def, sub_eq_zero]

/-- Being a Descartes quadruple is decidable by its defining equation and inequality. -/
instance : DecidablePred (IsDescartesQuadruple (R := R)) :=
  fun _ => decidable_of_iff' _ isDescartesQuadruple_iff_sq_sum_eq

/-- Descartes quadruples are stable under permutations of the entries. -/
@[simp]
theorem isDescartesQuadruple_comp_perm_iff {a : Fin 4 → R} {σ : Equiv.Perm (Fin 4)} :
    IsDescartesQuadruple (a ∘ σ) ↔ IsDescartesQuadruple a := by
  simp only [isDescartesQuadruple_iff, descartesForm_comp_perm, Function.comp_apply,
    Equiv.sum_comp σ a]

/-- A strictly monotone ring homomorphism preserves and reflects Descartes quadruples. -/
theorem isDescartesQuadruple_ringHom_comp_iff {a : Fin 4 → R} {f : R →+* S} (hf : StrictMono f) :
    IsDescartesQuadruple (f ∘ a) ↔ IsDescartesQuadruple a := by
  have hsum : ∑ i, (f ∘ a) i = f (∑ i, a i) := by simp [map_sum]
  rw [isDescartesQuadruple_iff, isDescartesQuadruple_iff, descartesForm_ringHom_comp, hsum,
    map_eq_zero_iff f hf.injective, ← hf.lt_iff_lt, map_zero]

variable [IsStrictOrderedRing R] {a : Fin 4 → R} {i j : Fin 4}

/-- An integral quadruple is a Descartes quadruple exactly when it is one over any ordered
commutative ring, such as `ℝ`. -/
@[simp]
theorem isDescartesQuadruple_intCast_comp_iff {a : Fin 4 → ℤ} :
    IsDescartesQuadruple ((Int.cast : ℤ → R) ∘ a) ↔ IsDescartesQuadruple a := by
  rw [← Int.coe_castRingHom]
  exact isDescartesQuadruple_ringHom_comp_iff (by simpa using Int.cast_strictMono)

/-- Exactly one of a zero of the Descartes form with nonzero sum and its negative is a Descartes
quadruple. -/
theorem isDescartesQuadruple_neg_iff_not (h : descartesForm a = 0) (hs : ∑ i, a i ≠ 0) :
    IsDescartesQuadruple (-a) ↔ ¬ IsDescartesQuadruple a := by
  simp [isDescartesQuadruple_iff, h, hs.le_iff_lt]

namespace IsDescartesQuadruple

/-- Two entries of a Descartes quadruple have nonnegative sum. In particular at most one entry is
negative. -/
theorem add_nonneg (h : IsDescartesQuadruple a) (hij : i ≠ j) : 0 ≤ a i + a j := by
  obtain ⟨k, l, -, hsum⟩ := exists_sum_eq_add_add (R := R) hij
  have hq := h.descartesForm_eq_zero
  have hs := h.sum_pos
  rw [descartesForm_def, hsum, hsum fun m => a m ^ 2] at hq
  rw [hsum] at hs
  -- The equation says that `2 (aᵢ + aⱼ) (aₖ + aₗ) = (aᵢ - aⱼ)² + (aₖ - aₗ)²`.
  by_contra! hneg
  nlinarith [sq_nonneg (a i - a j), sq_nonneg (a k - a l),
    mul_neg_of_neg_of_pos hneg (by linarith : 0 < a k + a l)]

/-- Two entries of a Descartes quadruple which are at most `0` both vanish. -/
theorem eq_zero_of_nonpos (h : IsDescartesQuadruple a) (hij : i ≠ j) (hi : a i ≤ 0)
    (hj : a j ≤ 0) : a i = 0 ∧ a j = 0 := by
  have := h.add_nonneg hij
  constructor <;> linarith

/-- An entry of a Descartes quadruple which exceeds the sum of the other three is larger than each
of them. -/
theorem lt_of_sum_lt_two_mul (h : IsDescartesQuadruple a) (hi : ∑ k, a k < 2 * a i)
    (hij : j ≠ i) : a j < a i := by
  obtain ⟨k, l, hkl, hsum⟩ := exists_sum_eq_add_add (R := R) hij.symm
  rw [hsum] at hi
  linarith [h.add_nonneg hkl]

/-- At most one entry of a Descartes quadruple exceeds the sum of the other three. -/
theorem eq_of_sum_lt_two_mul (h : IsDescartesQuadruple a) (hi : ∑ k, a k < 2 * a i)
    (hj : ∑ k, a k < 2 * a j) : i = j := by
  by_contra hij
  exact (h.lt_of_sum_lt_two_mul hi (Ne.symm hij)).asymm (h.lt_of_sum_lt_two_mul hj hij)

end IsDescartesQuadruple

/-- Swaps preserve Descartes quadruples, in both directions. -/
@[simp]
theorem isDescartesQuadruple_descartesSwap_iff :
    IsDescartesQuadruple (descartesSwap i a) ↔ IsDescartesQuadruple a := by
  suffices H : ∀ b : Fin 4 → R, IsDescartesQuadruple b → IsDescartesQuadruple (descartesSwap i b) by
    exact ⟨fun h => by simpa using H _ h, H a⟩
  refine fun b hb => ⟨by rw [descartesForm_descartesSwap, hb.descartesForm_eq_zero], ?_⟩
  -- The sum after the swap is `t + (2 * t - b i)`, where `t` is the sum of the other entries, and
  -- its product with the old sum is `2 * t ^ 2 + 2 * ∑_{j ≠ i} b j ^ 2`.
  have hs := hb.sum_pos
  have hq := hb.descartesForm_eq_zero
  rw [descartesForm_def] at hq
  have hsq : b i ^ 2 ≤ ∑ j, b j ^ 2 :=
    single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg (b j)) (mem_univ i)
  rw [sum_descartesSwap]
  nlinarith [sq_nonneg (∑ j, b j - 2 * b i)]

/-- The swap at `i` lowers the `i`-th entry exactly when that entry exceeds the sum of the other
three. -/
theorem descartesSwap_apply_self_lt_iff :
    descartesSwap i a i < a i ↔ ∑ j, a j < 2 * a i := by
  rw [descartesSwap_apply_self_eq]
  constructor <;> intro h <;> linarith

/-- The swap at `i` does not lower the `i`-th entry exactly when that entry is at most the sum of
the other three. -/
theorem le_descartesSwap_apply_self_iff :
    a i ≤ descartesSwap i a i ↔ 2 * a i ≤ ∑ j, a j := by
  rw [← not_lt, descartesSwap_apply_self_lt_iff, not_lt]

end Ordered

end TauCeti
