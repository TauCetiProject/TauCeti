/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity.Finset

/-!
# The quadratic form of the difference with an involution

An involution `e` of a finite type `α` acts on the functions `u : α → 𝕜`, where `𝕜` is `ℝ` or `ℂ`.
The operator `u ↦ u - u ∘ e` is positive semidefinite: its quadratic form is half the sum of the
squares `‖u a - u (e a)‖ ^ 2`. Hence so is a sum of such operators over a finite family of
involutions, for instance the Laplacian `u ↦ ∑ (u - u (· * s))` of a finite group for a family of
elements `s` with `s * s = 1`.

## Main results

* `Function.Involutive.sum_conj_mul_sub_comp`: the quadratic form of `u ↦ u - u ∘ e`.
* `TauCeti.re_sum_conj_mul_sum_sub_comp_nonneg`: a sum of these operators over a finite family of
  involutions, multiplied by a scalar with nonnegative real part, has nonnegative real part.
-/

public section

open scoped ComplexConjugate

variable {α 𝕜 : Type*} [Fintype α] [RCLike 𝕜]

/-- For an involution `e` the quadratic form of `u ↦ u - u ∘ e` is half the sum of the squares
of the differences. -/
theorem Function.Involutive.sum_conj_mul_sub_comp {e : α → α} (he : Function.Involutive e)
    (u : α → 𝕜) :
    ∑ a, conj (u a) * (u a - u (e a)) = ((∑ a, ‖u a - u (e a)‖ ^ 2 / 2 : ℝ) : 𝕜) := by
  have h : ∑ a, conj (u (e a)) * (u (e a) - u a) = ∑ a, conj (u a) * (u a - u (e a)) := by
    simpa [he _] using Equiv.sum_comp he.toPerm fun a ↦ conj (u a) * (u a - u (e a))
  have h2 : ∑ a, ((‖u a - u (e a)‖ ^ 2 : ℝ) : 𝕜) =
      2 * ∑ a, conj (u a) * (u a - u (e a)) := by
    rw [two_mul]
    nth_rewrite 2 [← h]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast
    rw [← RCLike.conj_mul, map_sub]
    ring
  rw [← Finset.sum_div, RCLike.ofReal_div, RCLike.ofReal_sum, h2]
  push_cast
  field_simp

namespace TauCeti

/-- **Differences with involutions are positive semidefinite**: for `0 ≤ re k` and a finite family
of involutions `e i`, the operator `u ↦ k ∑ᵢ (u - u ∘ e i)` has nonnegative real part. -/
theorem re_sum_conj_mul_sum_sub_comp_nonneg {κ : Type*} {k : 𝕜} (hk : 0 ≤ RCLike.re k)
    (s : Finset κ) {e : κ → α → α} (he : ∀ i ∈ s, Function.Involutive (e i)) (u : α → 𝕜) :
    0 ≤ RCLike.re (∑ a, conj (u a) * (k * ∑ i ∈ s, (u a - u (e i a)))) := by
  have h : ∑ a, conj (u a) * (k * ∑ i ∈ s, (u a - u (e i a))) =
      ((∑ i ∈ s, ∑ a, ‖u a - u (e i a)‖ ^ 2 / 2 : ℝ) : 𝕜) * k := by
    rw [RCLike.ofReal_sum, ← Finset.sum_congr rfl fun i hi ↦ (he i hi).sum_conj_mul_sub_comp u,
      Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  rw [h, RCLike.re_ofReal_mul]
  positivity

end TauCeti
