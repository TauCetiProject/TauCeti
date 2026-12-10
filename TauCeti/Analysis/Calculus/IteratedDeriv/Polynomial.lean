/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions with vanishing iterated derivative

If a function on `ℝ` or `ℂ` is sufficiently differentiable everywhere and its `k`-th iterated
derivative vanishes identically, then it is a polynomial function of degree strictly less than `k`.
By induction on `k`, an antiderivative of a polynomial of degree `< k` gives a polynomial of degree
`< k + 1` whose derivative agrees with that of the function everywhere, so the two differ by a
constant.

## Main results

* `TauCeti.exists_mem_degreeLT_of_iteratedDeriv_eq_zero`: a function whose `k`-th iterated
  derivative vanishes everywhere is a polynomial of degree `< k`.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- Any polynomial of degree strictly less than `k` over a field of characteristic zero has an
antiderivative of degree strictly less than `k + 1` with prescribed constant term `c`. -/
private theorem exists_mem_degreeLT_derivative_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {q : 𝕜[X]} {k : ℕ} (hq : q ∈ Polynomial.degreeLT 𝕜 k) (c : 𝕜) :
    ∃ p ∈ Polynomial.degreeLT 𝕜 (k + 1), p.derivative = q ∧ p.eval 0 = c := by
  let p : 𝕜[X] :=
    (∑ j ∈ range k, Polynomial.C (q.coeff j / (j + 1 : 𝕜)) * Polynomial.X ^ (j + 1)) +
      Polynomial.C c
  refine ⟨p, Submodule.add_mem _ (Submodule.sum_mem _ fun j hj => ?_) ?_, ?_,
    by simp [p, eval_finsetSum]⟩
  · rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (by exact_mod_cast Nat.succ_lt_succ (mem_range.mp hj))
  · rw [Polynomial.mem_degreeLT]
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.zero_lt_succ k)
  · have hsum : p.derivative = ∑ j ∈ range k, Polynomial.C (q.coeff j) * Polynomial.X ^ j := by
      simp only [p, derivative_add, derivative_C, add_zero, derivative_sum, derivative_C_mul,
        derivative_X_pow]
      refine sum_congr rfl fun j _ => ?_
      have hj1 : (j + 1 : 𝕜) ≠ 0 := Nat.cast_add_one_ne_zero j
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← mul_assoc, ← C_mul,
        div_mul_cancel₀ _ hj1]
    ext n
    rw [hsum, finsetSum_coeff]
    by_cases hn : n < k
    · rw [sum_eq_single n (fun j _ hjn => by simp [hjn.symm])
        (fun h => (h (mem_range.mpr hn)).elim)]
      simp
    · have hq0 : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hq).trans_le (by exact_mod_cast not_lt.mp hn))
      rw [hq0, sum_eq_zero]
      intro j hj
      exact by simp [show n ≠ j from fun h => hn (h ▸ mem_range.mp hj)]

/-- A function on `ℝ` or `ℂ` whose `k`-th iterated derivative vanishes everywhere, and whose
lower iterated derivatives are differentiable everywhere, is a polynomial function of degree
strictly less than `k`. -/
theorem exists_mem_degreeLT_of_iteratedDeriv_eq_zero {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {k : ℕ}
    (hd : ∀ j < k, Differentiable 𝕜 (iteratedDeriv j f))
    (hk : ∀ x, iteratedDeriv k f x = 0) :
    ∃ p ∈ Polynomial.degreeLT 𝕜 k, ∀ x, f x = p.eval x := by
  induction k generalizing f with
  | zero =>
    exact ⟨0, Polynomial.mem_degreeLT.mpr (by simp), fun x => by simpa using hk x⟩
  | succ k ih =>
    have hf : Differentiable 𝕜 f := by simpa using hd 0 (Nat.zero_lt_succ k)
    obtain ⟨q, hq, hq_deriv⟩ := ih
      (fun j hj => by simpa only [iteratedDeriv_succ'] using hd (j + 1) (Nat.succ_lt_succ hj))
      (fun x => by simpa only [iteratedDeriv_succ'] using hk x)
    obtain ⟨p, hp_mem, hp_deriv, hp0⟩ := exists_mem_degreeLT_derivative_eq hq (f 0)
    refine ⟨p, hp_mem, fun x => ?_⟩
    have hx : f x - p.eval x = f 0 - p.eval 0 :=
      is_const_of_deriv_eq_zero (hf.sub p.differentiable) (fun y => by
        rw [deriv_sub (hf y) (p.differentiable y), p.deriv, hp_deriv, hq_deriv, sub_self]) x 0
    rwa [hp0, sub_self, sub_eq_zero] at hx

end TauCeti
