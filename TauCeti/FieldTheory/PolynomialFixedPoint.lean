/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Nonzero fixed points of polynomials over separably closed fields

Over an algebraically closed field, a nonzero polynomial `g` divisible by `X ^ 2` has a nonzero
fixed point: writing `g = X ^ 2 * h`, any root `t` of `X * h - 1` satisfies `g t = t`. Over a
separably closed field the same holds if `g` has derivative zero, because `X * h - 1` then divides
the separable polynomial `g - X`.

This is used to find nonzero fixed vectors of Frobenius-semilinear maps, where the fixed-point
condition reduces to an equation `∑ cᵢ t ^ (qⁱ) = t` with every exponent `qⁱ ≥ 2`.

## Main results

* `IsAlgClosed.exists_ne_zero_eval_eq_self`: a nonzero `g` with `X ^ 2 ∣ g` has a nonzero `t`
  with `g.eval t = t`.
* `IsSepClosed.exists_ne_zero_eval_eq_self`: the same over a separably closed field, if `g` has
  derivative zero.
-/

public section

open Polynomial

namespace Polynomial

variable {k : Type*} [Field k]

/-- The polynomial `X * h - 1` with `h ≠ 0` is not constant. -/
private theorem degree_X_mul_sub_one_ne_zero {h : k[X]} (hh : h ≠ 0) :
    (X * h - 1).degree ≠ 0 := by
  have hdeg : (X * h - 1).natDegree = h.natDegree + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hh]
  exact degree_ne_of_natDegree_ne (by rw [hdeg]; exact Nat.succ_ne_zero _)

/-- A root of `X * h - 1` is a nonzero fixed point of `X ^ 2 * h`. -/
private theorem ne_zero_and_eval_eq_self_of_isRoot {h : k[X]} {t : k} (ht : (X * h - 1).IsRoot t) :
    t ≠ 0 ∧ (X ^ 2 * h).eval t = t := by
  have ht' : t * h.eval t = 1 := by simpa [sub_eq_zero] using ht
  refine ⟨fun h0 ↦ by simp [h0] at ht', ?_⟩
  rw [eval_mul, eval_pow, eval_X, sq, mul_assoc, ht', mul_one]

end Polynomial

/-- Over an algebraically closed field, a nonzero polynomial divisible by `X ^ 2` has a nonzero
fixed point. -/
theorem IsAlgClosed.exists_ne_zero_eval_eq_self {k : Type*} [Field k] [IsAlgClosed k] {g : k[X]}
    (hg : g ≠ 0) (h2 : X ^ 2 ∣ g) : ∃ t ≠ 0, g.eval t = t := by
  obtain ⟨h, rfl⟩ := h2
  obtain ⟨t, ht⟩ := exists_root _ (degree_X_mul_sub_one_ne_zero (right_ne_zero_of_mul hg))
  exact ⟨t, ne_zero_and_eval_eq_self_of_isRoot ht⟩

/-- Over a separably closed field, a nonzero polynomial which is divisible by `X ^ 2` and has
derivative zero has a nonzero fixed point. -/
theorem IsSepClosed.exists_ne_zero_eval_eq_self {k : Type*} [Field k] [IsSepClosed k] {g : k[X]}
    (hg : g ≠ 0) (h2 : X ^ 2 ∣ g) (hd : derivative g = 0) : ∃ t ≠ 0, g.eval t = t := by
  obtain ⟨h, rfl⟩ := h2
  -- `X * h - 1` divides `X ^ 2 * h - X`, whose derivative is `-1`
  have hsep : (X ^ 2 * h - X : k[X]).Separable := by
    rw [separable_def, derivative_sub, hd, derivative_X, zero_sub]
    exact isCoprime_one_right.neg_right
  obtain ⟨t, ht⟩ := exists_root _ (degree_X_mul_sub_one_ne_zero (right_ne_zero_of_mul hg))
    (hsep.of_dvd ⟨X, by ring⟩)
  exact ⟨t, ne_zero_and_eval_eq_self_of_isRoot ht⟩
