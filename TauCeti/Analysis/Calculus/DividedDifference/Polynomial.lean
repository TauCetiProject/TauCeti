/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DividedDifference.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Divided differences of polynomials

At nondecreasing nodes, including repeated nodes, the divided difference of order `n` of a
polynomial of degree at most `n` is its coefficient of degree `n`. As a corollary, at
nondecreasing nodes the divided difference of order `n` vanishes on every polynomial of degree
less than `n`.

## Main statements

* `TauCeti.dividedDifference_polynomial`: the order-`n` divided difference of a polynomial of
  degree at most `n` is its coefficient of degree `n`.
* `TauCeti.dividedDifference_polynomial_eq_zero`: it vanishes on polynomials of degree less
  than `n`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 4,
  §7, properties (b) and (d).
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 2.51, (2.94).
-/

public section

open Polynomial

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem dividedDifference_eval_divX_const_nodes [CharZero 𝕜] (p : 𝕜[X]) (n : ℕ) (a : 𝕜) :
    dividedDifference p.eval (n + 1) (fun _ ↦ a) =
      dividedDifference p.divX.eval n (fun _ ↦ a) +
        a * dividedDifference p.divX.eval (n + 1) (fun _ ↦ a) := by
  simp only [dividedDifference_const_nodes, Polynomial.iteratedDeriv]
  have h := congrArg (fun q : 𝕜[X] ↦ (derivative^[n + 1] q).eval a) (X_mul_divX_add p)
  rw [mul_comm X, iterate_map_add derivative, iterate_derivative_C (Nat.succ_pos n),
    add_zero, iterate_derivative_mul_X] at h
  simp only [Nat.add_sub_cancel, eval_add, eval_mul, eval_X, eval_natCast, nsmul_eq_mul] at h
  rw [← h, Nat.factorial_succ]
  push_cast
  field_simp
  ring

variable [PartialOrder 𝕜] [CharZero 𝕜]

/-- The recurrences obtained by writing `p = X * p.divX + C (p.coeff 0)`, in the forms that
retain the first and last node respectively. The two lower-order terms in the recurrence for
distinct endpoints cancel on the common interior tuple. -/
private theorem dividedDifference_eval_divX (p : 𝕜[X]) (n : ℕ) {x : Fin (n + 2) → 𝕜}
    (hx : Monotone x) :
    (dividedDifference p.eval (n + 1) x =
      dividedDifference p.divX.eval n (Fin.tail x) +
        x 0 * dividedDifference p.divX.eval (n + 1) x) ∧
    (dividedDifference p.eval (n + 1) x =
      dividedDifference p.divX.eval n (Fin.init x) +
        x (Fin.last (n + 1)) * dividedDifference p.divX.eval (n + 1) x) := by
  induction n with
  | zero =>
    by_cases he : x 0 = x (Fin.last 1)
    · have hc : x = fun _ ↦ x 0 :=
        funext fun i ↦ hx.eq_of_ge_of_le he (Fin.zero_le i) (Fin.le_last i)
      rw [hc]
      exact ⟨dividedDifference_eval_divX_const_nodes p 0 _,
        dividedDifference_eval_divX_const_nodes p 0 _⟩
    · have h (a : 𝕜) := congrArg (eval a) (X_mul_divX_add p)
      simp only [eval_add, eval_mul, eval_X, eval_C] at h
      have hlast : Fin.last 1 = (1 : Fin 2) := rfl
      rw [dividedDifference_succ_of_ne _ he, dividedDifference_succ_of_ne _ he]
      simp only [dividedDifference_zero, Fin.init, Fin.tail, Fin.castSucc_zero,
        Fin.succ_zero_eq_one, hlast, ← h (x 0), ← h (x 1)]
      have hden : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hlast ▸ Ne.symm he)
      constructor <;> field_simp [hden] <;> ring
  | succ n ih =>
    by_cases he : x 0 = x (Fin.last (n + 2))
    · have hc : x = fun _ ↦ x 0 :=
        funext fun i ↦ hx.eq_of_ge_of_le he (Fin.zero_le i) (Fin.le_last i)
      rw [hc]
      exact ⟨dividedDifference_eval_divX_const_nodes p _ _,
        dividedDifference_eval_divX_const_nodes p _ _⟩
    · have ht := (ih (x := Fin.tail x) (hx.comp fun _ _ ↦ Fin.succ_le_succ_iff.mpr)).2
      have hi := (ih (x := Fin.init x) (hx.comp fun _ _ ↦ Fin.castSucc_le_castSucc_iff.mpr)).1
      have hden : x (Fin.last (n + 2)) - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
      rw [dividedDifference_succ_of_ne _ he, dividedDifference_succ_of_ne _ he, ht, hi,
        Fin.tail_init_eq_init_tail]
      simp only [Fin.tail, Fin.succ_last, Fin.init, Fin.castSucc_zero]
      constructor <;> field_simp [hden] <;> ring

/-- At nondecreasing nodes, the divided difference of order `n` of a polynomial of degree at
most `n` equals its coefficient of degree `n`, even when nodes repeat. -/
theorem dividedDifference_polynomial (p : 𝕜[X]) (n : ℕ) (hp : p.natDegree ≤ n)
    {x : Fin (n + 1) → 𝕜} (hx : Monotone x) :
    dividedDifference p.eval n x = p.coeff n := by
  generalize hd : p.natDegree = d at hp
  induction d generalizing p n with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hd.le]
    cases n <;> simp
  | succ d ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hdeg : p.divX.natDegree = d := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      exact congrArg (· - 1) hd
    have hdn : d ≤ n := Nat.le_of_succ_le_succ hp
    have hz : p.divX.coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact Nat.lt_succ_of_le hdn)
    have htail : dividedDifference p.divX.eval n (Fin.tail x) = p.divX.coeff n :=
      ih p.divX n (hx.comp fun _ _ ↦ Fin.succ_le_succ_iff.mpr) hdeg hdn
    have hfull : dividedDifference p.divX.eval (n + 1) x = p.divX.coeff (n + 1) :=
      ih p.divX (n + 1) hx hdeg (hdn.trans (Nat.le_succ n))
    rw [(dividedDifference_eval_divX p n hx).1, htail, hfull, coeff_divX, hz, mul_zero, add_zero]

/-- The divided difference of order `n` vanishes on polynomials of degree less than `n`
at nondecreasing nodes. -/
theorem dividedDifference_polynomial_eq_zero (p : 𝕜[X]) (n : ℕ) (hp : p.natDegree < n)
    {x : Fin (n + 1) → 𝕜} (hx : Monotone x) : dividedDifference p.eval n x = 0 :=
  (dividedDifference_polynomial p n hp.le hx).trans (coeff_eq_zero_of_natDegree_lt hp)

end TauCeti
