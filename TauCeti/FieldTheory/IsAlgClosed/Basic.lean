/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Polynomial roots over an algebraically closed field

Over an algebraically closed field a polynomial of degree `n + 1` has a root `σ`
(`IsAlgClosed.exists_root`), so it is `q * (X - C σ)` for a nonzero `q` of degree `n`. This is the
step of an induction on the degree that peels off one linear factor at a time.

## Main results

* `Polynomial.exists_eq_mul_X_sub_C_of_natDegree_eq_add_one`: a polynomial of degree `n + 1` over
  an algebraically closed field is `q * (X - C σ)` with `q ≠ 0` of degree `n`.
* `IsAlgClosed.exists_sq_sub_mul_add_eq_zero`: every monic quadratic has a root.
* `IsAlgClosed.exists_mul_sub_eq_and_sub_eq_div`: every `u` is `x + c / x` for some `x` with
  `x * (u - x) = c`.
-/

public section

namespace Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field a polynomial of degree `n + 1` is `q * (X - C σ)` for a
nonzero polynomial `q` of degree `n`. -/
theorem exists_eq_mul_X_sub_C_of_natDegree_eq_add_one {p : k[X]} {n : ℕ}
    (hn : p.natDegree = n + 1) : ∃ σ q, p = q * (X - C σ) ∧ q.natDegree = n ∧ q ≠ 0 := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree (by rintro rfl; simp at hn), hn]; exact_mod_cast Nat.succ_ne_zero n)
  have hp : (X - C σ) * (p /ₘ (X - C σ)) = p := mul_divByMonic_eq_iff_isRoot.mpr hσ
  refine ⟨σ, p /ₘ (X - C σ), by rw [mul_comm, hp], ?_, ?_⟩
  · rw [natDegree_divByMonic _ (monic_X_sub_C σ), natDegree_X_sub_C, hn, Nat.add_sub_cancel]
  · intro h0
    rw [h0, mul_zero] at hp
    simp [← hp] at hn

end Polynomial

open Polynomial in
/-- Every monic quadratic `X² - a X + b` has a root in an algebraically closed field,
including in characteristic two. -/
theorem IsAlgClosed.exists_sq_sub_mul_add_eq_zero {k : Type*} [Field k] [IsAlgClosed k]
    (a b : k) : ∃ x : k, x ^ 2 - a * x + b = 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (C 1 * X ^ 2 + C (-a) * X + C b)
    (by rw [degree_quadratic one_ne_zero]; decide)
  exact ⟨x, by simpa [sub_eq_add_neg] using hx⟩

/-- Over an algebraically closed field, for all `u` and `c` there is `x` with `x * (u - x) = c` and
`u - x = c / x`: a root `x` of `X² - u X + c`, taken to be `u` when `c = 0`. So `u = x + c / x`. -/
theorem IsAlgClosed.exists_mul_sub_eq_and_sub_eq_div {k : Type*} [Field k] [IsAlgClosed k]
    (u c : k) : ∃ x : k, x * (u - x) = c ∧ u - x = c / x := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨u, by simp⟩
  obtain ⟨x, hx⟩ := exists_sq_sub_mul_add_eq_zero u c
  have hx : x * (u - x) = c := by linear_combination -hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hx.symm)
  exact ⟨x, hx, by rw [eq_div_iff hx0, mul_comm, hx]⟩
