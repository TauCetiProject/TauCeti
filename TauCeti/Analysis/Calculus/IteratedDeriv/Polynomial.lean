/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.RingTheory.Polynomial.DegreeLT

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

open Polynomial

namespace TauCeti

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
    obtain ⟨p, hp_mem, hp_deriv, hp0⟩ := Polynomial.exists_mem_degreeLT_derivative_eq hq (f 0)
    refine ⟨p, hp_mem, fun x => ?_⟩
    have hx : f x - p.eval x = f 0 - p.eval 0 :=
      is_const_of_deriv_eq_zero (hf.sub p.differentiable) (fun y => by
        rw [deriv_sub (hf y) (p.differentiable y), p.deriv, hp_deriv, hq_deriv, sub_self]) x 0
    rwa [hp0, sub_self, sub_eq_zero] at hx

end TauCeti
