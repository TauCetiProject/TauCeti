/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Algebra.Order.Archimedean.Basic

/-!
# Nonarchimedean absolute values on ordered semirings

Order-algebraic characterizations of nonarchimedean absolute values, without reference to real
numbers, completions, or field extensions.

## Main results

* `AbsoluteValue.bddAbove_range_natCast_of_isNonarchimedean`: a nonarchimedean absolute value into
  a linearly ordered semiring is bounded on `ℕ` by its value at `1`.
* `AbsoluteValue.isNonarchimedean_iff_bddAbove_range_natCast`: an absolute value on a commutative
  semiring with values in an Archimedean linearly ordered strictly ordered semiring with
  `ExistsAddOfLE` is nonarchimedean if and only if it is bounded on `ℕ`.
* `AbsoluteValue.charZero_of_not_isNonarchimedean`: a commutative semiring carrying an archimedean
  absolute value into such a codomain has characteristic zero.
* `AbsoluteValue.isNonarchimedean_of_charP`: every absolute value on a commutative semiring of
  positive characteristic into such a codomain is nonarchimedean.
-/

public section

namespace AbsoluteValue

/-- A nonarchimedean absolute value into a linearly ordered semiring is bounded on the natural
numbers by its value at `1`. -/
theorem bddAbove_range_natCast_of_isNonarchimedean {F S : Type*} [Semiring F] [Semiring S]
    [LinearOrder S] {v : AbsoluteValue F S} (hv : IsNonarchimedean v) :
    BddAbove (Set.range fun n : ℕ ↦ v n) :=
  ⟨v 1, Set.forall_mem_range.2 fun n ↦ by
    simpa only [nsmul_one] using hv.nsmul_le (a := (1 : F)) (n := n) (by simp)⟩

section CommSemiring

variable {F S : Type*} [CommSemiring F] [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
  [ExistsAddOfLE S] [Archimedean S] {v : AbsoluteValue F S}

/-- An absolute value on a commutative semiring with values in an Archimedean linearly ordered
strictly ordered semiring with `ExistsAddOfLE` is nonarchimedean if and only if it is bounded on
the natural numbers.

The reverse implication adapts the binomial-expansion argument of
`RingSeminorm.isNonarchimedean_of_isPowMul_of_forall_natCast_le_one`, generalizing Mathlib's
`AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one` from real-valued absolute values on
fields. -/
theorem isNonarchimedean_iff_bddAbove_range_natCast :
    IsNonarchimedean v ↔ BddAbove (Set.range fun n : ℕ ↦ v n) := by
  refine ⟨bddAbove_range_natCast_of_isNonarchimedean, fun ⟨B, hB⟩ x y ↦ ?_⟩
  rcases subsingleton_or_nontrivial F with _ | _
  · simp [Subsingleton.elim (x + y) 0]
  have hnat (n : ℕ) : v n ≤ 1 := by
    by_contra! hn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hn
    exact hk.not_ge <| by simpa using hB (Set.mem_range_self (n ^ k))
  set M := max (v x) (v y)
  have hM0 : 0 ≤ M := (v.nonneg x).trans (le_max_left _ _)
  refine TauCeti.le_of_forall_pow_le_succ_mul_pow fun n ↦ ?_
  rw [← map_pow, add_pow]
  refine (v.sum_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (M ^ n) fun i hi ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
  rw [map_mul, map_mul, map_pow, map_pow]
  have h1 : v x ^ i * v y ^ (n - i) ≤ M ^ i * M ^ (n - i) :=
    mul_le_mul (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _)
      (pow_nonneg (v.nonneg _) _) (pow_nonneg hM0 _)
  rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at h1
  exact (mul_le_mul_of_nonneg_left (hnat _) (mul_nonneg (pow_nonneg (v.nonneg _) _)
    (pow_nonneg (v.nonneg _) _))).trans (by simpa using h1)

/-- A commutative semiring carrying an archimedean absolute value with values in an Archimedean
linearly ordered strictly ordered semiring with `ExistsAddOfLE` has characteristic zero. -/
theorem charZero_of_not_isNonarchimedean (hv : ¬ IsNonarchimedean v) : CharZero F := by
  refine ⟨fun a b hab ↦ ?_⟩
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hred (n : ℕ) : ∃ m : Fin b, (n : F) = (m : ℕ) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < b
      · exact ⟨⟨n, hn⟩, rfl⟩
      · obtain ⟨m, hm⟩ := ih (n - b + a) (by omega)
        refine ⟨m, ?_⟩
        rw [← hm, Nat.cast_add, hab, ← Nat.cast_add, Nat.sub_add_cancel (not_lt.mp hn)]
  refine hv <| isNonarchimedean_iff_bddAbove_range_natCast.mpr <|
    ((Set.finite_range fun m : Fin b ↦ v (m : ℕ)).bddAbove).mono ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨m, hm⟩ := hred n
  exact ⟨m, by dsimp only; rw [hm]⟩

/-- Every absolute value on a commutative semiring of positive characteristic with values in an
Archimedean linearly ordered strictly ordered semiring with `ExistsAddOfLE` is nonarchimedean. -/
theorem isNonarchimedean_of_charP (p : ℕ) [CharP F p] [NeZero p] (v : AbsoluteValue F S) :
    IsNonarchimedean v := by
  by_contra hv
  have := charZero_of_not_isNonarchimedean hv
  exact NeZero.ne p (CharP.eq F ‹CharP F p› (CharP.ofCharZero F))

end CommSemiring

end AbsoluteValue
