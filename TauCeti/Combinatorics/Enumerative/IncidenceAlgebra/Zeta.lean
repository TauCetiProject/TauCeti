/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Order.Chain.Count

/-!
# Powers of the zeta function of an incidence algebra

This file evaluates the powers of `ζ` and of `ζ - 1` in the incidence algebra of a locally finite
order by the chain counts of `TauCeti.Order.Chain.Count`.

## Main statements

* `TauCeti.zeta_sub_one_pow_apply`: `(ζ - 1) ^ k (a, b) = c_k(a, b)`, the number of chains of
  length `k` from `a` to `b`.
* `TauCeti.zeta_sub_one_pow_card_eq_zero`: in a finite poset `P`, `(ζ - 1) ^ #P = 0`.
* `TauCeti.zeta_pow_apply`: `ζ ^ m (a, b)` is the number of `m`-step multichains.
-/

public section

open Finset IncidenceAlgebra

namespace TauCeti

section Chains

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

/-- `(ζ - 1) ^ k (a, b)` is the number `c_k(a, b)` of chains of length `k` from `a` to `b`. -/
theorem zeta_sub_one_pow_apply {𝕜 : Type*} [Ring 𝕜] [DecidableLE P] (k : ℕ) (a b : P) :
    ((zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 P) a b = numChains P k a b := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply, numChains_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [numChains_succ, Nat.cast_sum, pow_succ,
      IncidenceAlgebra.mul_apply, ← sum_subset Ico_subset_Icc_self fun x hx hx' ↦ ?_]
    · refine sum_congr rfl fun x hx ↦ ?_
      have hxb := (mem_Ico.1 hx).2
      simp [ih, hxb.le, hxb.ne]
    · obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
      obtain rfl := hxb.eq_of_not_lt fun h ↦ hx' (mem_Ico.2 ⟨hax, h⟩)
      simp

/-- The element `ζ - 1` of the incidence algebra of a finite poset `P` has `(ζ - 1) ^ #P = 0`,
since a chain has at most `#P` elements. -/
theorem zeta_sub_one_pow_card_eq_zero {𝕜 : Type*} [Ring 𝕜] [Fintype P] [DecidableLE P] :
    ((zeta 𝕜 - 1) ^ Fintype.card P : IncidenceAlgebra 𝕜 P) = 0 := by
  refine ext fun a b _ ↦ ?_
  rw [zeta_sub_one_pow_apply, IncidenceAlgebra.zero_apply, numChains_card_eq_zero, Nat.cast_zero]

end Chains

section Multichains

variable {P : Type*} [Preorder P] [LocallyFiniteOrder P]

/-- `ζ ^ m (a, b)` is the number of `m`-step multichains from `a` to `b`. -/
theorem zeta_pow_apply {𝕜 : Type*} [Semiring 𝕜] [DecidableEq P] [DecidableLE P] (m : ℕ) (a b : P) :
    (zeta 𝕜 ^ m : IncidenceAlgebra 𝕜 P) a b = numMultichains P m a b := by
  induction m generalizing b with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply, numMultichains_zero]
    split_ifs <;> simp
  | succ m ih =>
    rw [numMultichains_succ, Nat.cast_sum, pow_succ, IncidenceAlgebra.mul_apply]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [zeta_of_le (mem_Icc.1 hx).2, mul_one, ih]

end Multichains

end TauCeti
