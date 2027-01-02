/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Module.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.IntegralDomain

/-!
# Nonzero elements of a field with a nontrivial power

A finite field `F` with more than `k + 1` elements has a nonzero element whose `k`-th power is not
one, for every positive `k`: its unit group is cyclic of order `Nat.card F - 1 > k`, and a generator
has order larger than `k`. For `k = 2` and finite fields with at least four elements this is the
input to the perfectness of the special linear groups in rank two.

More generally, for `m < n`, a finite field with more than `n - m + 1` elements admits a nonzero
element with `a ^ m ≠ a ^ n`. In both statements the size hypothesis is a lower bound on
`Nat.card F`, which is `0` for an infinite field, so it implies that `F` is finite.

Conversely, for an integer `m`, every unit `a` of a finite field `F` satisfies `a ^ m = 1` exactly
when `Nat.card F - 1` divides `m`. So a vector is fixed by the scalars `a ^ m` for all units `a` if
and only if it is zero or `Nat.card F - 1` divides `m`.

## Main results

* `TauCeti.FiniteField.exists_ne_zero_pow_ne_one`: for `k ≠ 0`, a finite field with more than
  `k + 1` elements has a nonzero element `a` with `a ^ k ≠ 1`.
* `TauCeti.FiniteField.exists_ne_zero_pow_ne_pow`: for `m < n`, a finite field with more than
  `n - m + 1` elements has a nonzero element `a` with `a ^ m ≠ a ^ n`.
* `TauCeti.FiniteField.forall_zpow_eq_one_iff`: the integers `m` with `a ^ m = 1` for every unit `a`
  of a finite field.
* `TauCeti.FiniteField.forall_zpow_smul_eq_self_iff`: the vectors fixed by the scalars `a ^ m`, for
  all units `a` of a finite field.
-/

public section

namespace TauCeti.FiniteField

variable {F : Type*} [Field F]

/-- A finite field with more than `k + 1` elements has a nonzero element whose `k`-th power is not
one, for every positive `k`. The hypothesis `k + 1 < Nat.card F` implies that `F` is finite, since
`Nat.card F = 0` for infinite `F`. The unit group is cyclic of order larger than `k`, so this is
`exists_pow_ne_one_of_isCyclic`. -/
theorem exists_ne_zero_pow_ne_one {k : ℕ} (hk : k ≠ 0) (hF : k + 1 < Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ^ k ≠ 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a, ha⟩ := exists_pow_ne_one_of_isCyclic (G := Fˣ) hk
    (by rw [Nat.card_eq_card_units_add_one F] at hF; omega)
  exact ⟨a, a.ne_zero, fun h ↦ ha (Units.ext <| by simpa using h)⟩

/-- In a finite field with more than `n - m + 1` elements, for `m < n`, some nonzero element has
distinct `m`-th and `n`-th powers. The hypothesis `n - m + 1 < Nat.card F` implies that `F` is
finite. -/
theorem exists_ne_zero_pow_ne_pow {m n : ℕ} (hmn : m < n) (hF : n - m + 1 < Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ^ m ≠ a ^ n := by
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_pow_ne_one (Nat.sub_ne_zero_of_lt hmn) hF
  refine ⟨a, ha0, fun heq ↦ ha ?_⟩
  rw [pow_sub_of_lt a hmn, ← heq, ← div_eq_mul_inv, div_self (pow_ne_zero m ha0)]

section Finite

variable [Finite F]

variable (F) in
/-- The `m`-th power of every unit of a finite field `F` is one if and only if `Nat.card F - 1`
divides the integer `m`. This is the form of `FiniteField.forall_pow_eq_one_iff` for integer
exponents. -/
theorem forall_zpow_eq_one_iff (m : ℤ) :
    (∀ a : Fˣ, a ^ m = 1) ↔ (Nat.card F : ℤ) - 1 ∣ m := by
  rw [← Group.exponent_dvd_iff_forall_zpow_eq_one, IsCyclic.exponent_eq_card, Nat.card_units,
    Nat.cast_pred Nat.card_pos]

/-- A vector `v` over a finite field `F` is fixed by the scalar `a ^ m` for every unit `a` of `F` if
and only if `v = 0` or `Nat.card F - 1` divides `m`. -/
theorem forall_zpow_smul_eq_self_iff {V : Type*} [AddCommGroup V] [Module F V] (m : ℤ) (v : V) :
    (∀ a : Fˣ, a ^ m • v = v) ↔ v = 0 ∨ (Nat.card F : ℤ) - 1 ∣ m := by
  rw [← forall_zpow_eq_one_iff]
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hv a ↦ Units.ext (smul_left_injective F hv ?_), ?_⟩
  · simpa [Units.smul_def] using h a
  · rintro (rfl | h) a
    · exact smul_zero _
    · rw [h a, one_smul]

end Finite

end TauCeti.FiniteField
