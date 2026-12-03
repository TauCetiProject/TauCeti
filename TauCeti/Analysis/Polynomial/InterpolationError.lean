/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange

import TauCeti.Analysis.Calculus.HermiteInterpolation

/-!
# The Lagrange interpolation error

`TauCeti.exists_sub_eval_interpolate_eq` proves Cauchy’s remainder formula for Lagrange
interpolation by specializing `TauCeti.exists_sub_eval_eq_hermite` to nodes of multiplicity one.
-/

public section

open Set Polynomial Lagrange
open scoped Nat

namespace TauCeti

/-- **Cauchy’s interpolation error formula.** Let the nodes `v i`, `i ∈ s`, be distinct points
of `Icc a b` and let `f` be `s.card` times continuously differentiable there. At `x ∈ Icc a b`,
the Lagrange interpolation error is the node polynomial evaluated at `x` times the
`s.card`-th derivative of `f` within `Icc a b` at some point of that interval, divided by
`s.card!`. -/
theorem exists_sub_eval_interpolate_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s.card f (Icc a b))
    (hv : InjOn v s) (hvab : ∀ i ∈ s, v i ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, f x - (interpolate s v (f ∘ v)).eval x =
      iteratedDerivWithin s.card f (Icc a b) ξ / (s.card ! : ℝ) * (nodal s v).eval x := by
  have hcard : (∑ _ ∈ s, (1 : ℕ)) = s.card := (Finset.card_eq_sum_ones s).symm
  have hfit : ∀ i ∈ s, ∀ k < (1 : ℕ),
      iteratedDerivWithin k f (Icc a b) (v i) =
        (derivative^[k] (interpolate s v (f ∘ v))).eval (v i) := by
    intro i hi k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp only [iteratedDerivWithin_zero, Function.iterate_zero_apply,
      eval_interpolate_at_node (f ∘ v) hv hi, Function.comp_apply]
  have hdegree : (interpolate s v (f ∘ v)).degree < (s.card : WithBot ℕ) :=
    degree_interpolate_lt (f ∘ v) hv
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_eq_hermite hv (fun _ ↦ 1) hvab
    (by simpa only [hcard] using hf) (by simpa only [hcard] using hdegree) hfit hx
  exact ⟨ξ, hξ, by simpa only [hcard, pow_one, eval_nodal] using herr⟩

end TauCeti
