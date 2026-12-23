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

If a function on `ℝ` or `ℂ` is sufficiently differentiable on an open preconnected set and its
`k`-th iterated derivative vanishes there, then it agrees there with a polynomial function of degree
strictly less than `k`; taking the whole field gives the global statement.
By induction on `k`, an antiderivative of a polynomial of degree `< k` gives a polynomial of degree
`< k + 1` whose derivative agrees with that of the function on the set, so the two differ by a
constant there.

## Main results

* `TauCeti.exists_mem_degreeLT_eqOn_of_iteratedDeriv_eq_zero`: a function whose `k`-th iterated
  derivative vanishes on an open preconnected set agrees there with a polynomial of degree `< k`.
* `TauCeti.exists_mem_degreeLT_of_iteratedDeriv_eq_zero`: a function whose `k`-th iterated
  derivative vanishes everywhere is a polynomial of degree `< k`.
-/

public section

open Polynomial

namespace TauCeti

/-- A function on `ℝ` or `ℂ` whose `k`-th iterated derivative vanishes on an open preconnected
set `s`, and whose lower iterated derivatives are differentiable on `s`, agrees on `s` with a
polynomial function of degree strictly less than `k`. -/
theorem exists_mem_degreeLT_eqOn_of_iteratedDeriv_eq_zero {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜}
    {k : ℕ} {s : Set 𝕜} (hs : IsOpen s) (hsc : IsPreconnected s)
    (hd : ∀ j < k, DifferentiableOn 𝕜 (iteratedDeriv j f) s)
    (hk : s.EqOn (iteratedDeriv k f) 0) :
    ∃ p ∈ Polynomial.degreeLT 𝕜 k, s.EqOn f p.eval := by
  induction k generalizing f with
  | zero =>
    exact ⟨0, Polynomial.mem_degreeLT.mpr (by simp), fun x hx => by simpa using hk hx⟩
  | succ k ih =>
    have hf : DifferentiableOn 𝕜 f s := by simpa using hd 0 (Nat.zero_lt_succ k)
    obtain ⟨q, hq, hq_deriv⟩ := ih
      (fun j hj => by simpa only [iteratedDeriv_succ'] using hd (j + 1) (Nat.succ_lt_succ hj))
      (fun x hx => by simpa only [iteratedDeriv_succ'] using hk hx)
    obtain ⟨p, hp_mem, hp_deriv, -⟩ := Polynomial.exists_mem_degreeLT_derivative_eq hq 0
    obtain ⟨c, hc⟩ := hs.exists_is_const_of_deriv_eq_zero hsc (f := fun x => f x - p.eval x)
      (hf.sub p.differentiable.differentiableOn) fun x hx => by
        have hfx := hf.differentiableAt (hs.mem_nhds hx)
        rw [Pi.zero_apply, deriv_fun_sub hfx (p.differentiable x), p.deriv, hp_deriv,
          hq_deriv hx]
        exact sub_self _
    refine ⟨p + Polynomial.C c, Submodule.add_mem _ hp_mem
      (Polynomial.mem_degreeLT.mpr ((Polynomial.degree_C_le).trans_lt (by
        exact_mod_cast Nat.succ_pos k))), fun x hx => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    rw [← hc x hx]
    ring

/-- A function on `ℝ` or `ℂ` whose `k`-th iterated derivative vanishes everywhere, and whose
lower iterated derivatives are differentiable everywhere, is a polynomial function of degree
strictly less than `k`. -/
theorem exists_mem_degreeLT_of_iteratedDeriv_eq_zero {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {k : ℕ}
    (hd : ∀ j < k, Differentiable 𝕜 (iteratedDeriv j f))
    (hk : ∀ x, iteratedDeriv k f x = 0) :
    ∃ p ∈ Polynomial.degreeLT 𝕜 k, ∀ x, f x = p.eval x := by
  obtain ⟨p, hp, hfp⟩ := exists_mem_degreeLT_eqOn_of_iteratedDeriv_eq_zero isOpen_univ
    isPreconnected_univ (fun j hj => (hd j hj).differentiableOn) fun x _ => hk x
  exact ⟨p, hp, fun x => hfp (Set.mem_univ x)⟩

end TauCeti
