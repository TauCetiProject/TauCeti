/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Polynomials in a meromorphic function

Let `g : 𝕜 → 𝕜'` be meromorphic at `x`, with values in a normed field extension `𝕜'` of `𝕜`, and
let `P` be a polynomial over `𝕜'`. Then `z ↦ P (g z)` is meromorphic at `x`. If `g` has a pole at
`x` and `P` is nonzero, the leading term of `P` dominates near `x`, so the order of `P (g z)` is
the order of `g` times the degree of `P`.

## Main results

* `MeromorphicAt.polynomial_eval`: a polynomial in a function meromorphic at `x` is meromorphic
  at `x`.
* `TauCeti.meromorphicOrderAt_polynomial_eval`: if `g` has negative order `n` at `x`, a nonzero
  polynomial `P` in `g` has order `n · deg P` at `x`.
-/

public section

open Polynomial

namespace TauCeti

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {g : 𝕜 → 𝕜'} {x : 𝕜}

/-- A polynomial in a function meromorphic at `x` is meromorphic at `x`. -/
theorem _root_.MeromorphicAt.polynomial_eval (hg : MeromorphicAt g x) (P : 𝕜'[X]) :
    MeromorphicAt (fun z ↦ P.eval (g z)) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [eval_add]
    exact hP.add hQ
  | monomial n c =>
    simp only [eval_monomial]
    exact (MeromorphicAt.const c x).mul (hg.pow n)

/-- If `g` has a pole at `x`, of negative order `n`, then a nonzero polynomial `P` in `g` has order
`n · deg P` at `x`: the leading term dominates. -/
theorem meromorphicOrderAt_polynomial_eval {n : ℤ} (hg : meromorphicOrderAt g x = n)
    (hn : n < 0) {P : 𝕜'[X]} (hP : P ≠ 0) :
    meromorphicOrderAt (fun z ↦ P.eval (g z)) x = ((n * P.natDegree : ℤ) : WithTop ℤ) := by
  classical
  have hgm : MeromorphicAt g x :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hg]; exact_mod_cast hn.ne)
  induction P using Polynomial.recOnHorner with
  | M0 => exact absurd rfl hP
  | MC p c hp0 hc ih =>
    rcases eq_or_ne p 0 with rfl | hp
    · simp [meromorphicOrderAt_const, hc]
    have hdeg : p.natDegree ≠ 0 := fun h ↦ hp (by rw [eq_C_of_natDegree_eq_zero h, hp0, C_0])
    have hlt : meromorphicOrderAt (fun z ↦ p.eval (g z)) x <
        meromorphicOrderAt (fun _ ↦ c) x := by
      simp only [ih hp, meromorphicOrderAt_const, hc, ↓reduceIte]
      exact_mod_cast mul_neg_of_neg_of_pos hn (by omega)
    have hadd := meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const c x) hlt
    rw [Pi.add_def] at hadd
    simp only [eval_add, eval_C]
    rw [hadd, ih hp, natDegree_add_C]
  | MX p hp ih =>
    simp only [eval_mul, eval_X]
    rw [fun_meromorphicOrderAt_mul (hgm.polynomial_eval p) hgm, ih hp, hg, natDegree_mul_X hp,
      ← WithTop.coe_add]
    congr 1
    push_cast
    ring

end TauCeti
