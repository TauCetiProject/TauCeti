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
`TauCeti.exists_sub_linear_interpolation_eq` is its case of two nodes, written out explicitly:
the error of linear interpolation.

## Main results

* `TauCeti.exists_sub_eval_interpolate_eq`: the interpolation error for distinct nodes.
* `TauCeti.exists_sub_linear_interpolation_eq`: for distinct `a, b ∈ [l, r]` and `x ∈ [l, r]`,
  `f x - (f b + (f b - f a) / (b - a) * (x - b)) = f'' (ξ) / 2 * ((x - a) * (x - b))` for some
  `ξ ∈ [l, r]`.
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

/-- **The error of linear interpolation.** Let `f` be twice continuously differentiable on
`[l, r]` and let `a ≠ b` and `x` lie in `[l, r]`. The error at `x` of the line through
`(a, f a)` and `(b, f b)` is `f'' (ξ) / 2 * ((x - a) * (x - b))` for some `ξ ∈ [l, r]`, with the
second derivative taken within `[l, r]`. -/
theorem exists_sub_linear_interpolation_eq {f : ℝ → ℝ} {l r a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l r)) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b)
    (hx : x ∈ Icc l r) :
    ∃ ξ ∈ Icc l r, f x - (f b + (f b - f a) / (b - a) * (x - b)) =
      iteratedDerivWithin 2 f (Icc l r) ξ / 2 * ((x - a) * (x - b)) := by
  -- The two nodes `![a, b]`, each of multiplicity one: the total multiplicity is `2`.
  have hsum : (∑ _ : Fin 2, (1 : ℕ)) = 2 := rfl
  have hv : InjOn ![a, b] (Finset.univ : Finset (Fin 2)) := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hvab : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ![a, b] i ∈ Icc l r := by
    intro i _
    fin_cases i
    exacts [ha, hb]
  -- The interpolating line `p = f b + (f b - f a) / (b - a) * (X - b)`.
  set p : ℝ[X] := C (f b) + C ((f b - f a) / (b - a)) * (X - C b) with hp
  have hpeval (y : ℝ) : p.eval y = f b + (f b - f a) / (b - a) * (y - b) := by simp [hp]
  have hdeg : p.degree < ((∑ _ : Fin 2, (1 : ℕ) : ℕ) : WithBot ℕ) := by
    rw [hsum, hp]
    compute_degree!
  have hfit : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ k < (fun _ ↦ 1 : Fin 2 → ℕ) i,
      iteratedDerivWithin k f (Icc l r) (![a, b] i) = (derivative^[k] p).eval (![a, b] i) := by
    intro i _ k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [iteratedDerivWithin_zero, Function.iterate_zero_apply, hpeval]
    fin_cases i
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp
  obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_hermite hv (fun _ ↦ 1) hvab
    (by rwa [hsum]) hdeg hfit hx
  refine ⟨ξ, hξ, ?_⟩
  -- Write out the sum and product over the two nodes.
  rw [hsum, hpeval, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, pow_one, pow_one, Nat.factorial_two, Nat.cast_ofNat] at he
  exact he

end TauCeti
