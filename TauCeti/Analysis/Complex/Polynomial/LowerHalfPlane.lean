/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex polynomials with roots in the lower half-plane

If a complex polynomial `h` has no root in the closed upper half-plane, then neither has
`h + h'`. This follows from the logarithmic derivative formula and is used to prove closure of
real stability under nonnegative directional derivatives.

For real coefficients, absence of roots in the open upper half-plane implies splitting over
`ℝ` (`Polynomial.splits_of_aeval_ne_zero_of_im_pos`).
-/

public section

namespace Polynomial

open Complex

open scoped ComplexConjugate in
/-- A real polynomial that does not vanish in the open upper half-plane splits over `ℝ`. -/
theorem splits_of_aeval_ne_zero_of_im_pos {p : ℝ[X]}
    (h : ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0) : p.Splits := by
  refine Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _) fun z hz ↦ ?_
  rw [mem_rootSet'] at hz
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · exact absurd (by rw [aeval_conj, hz.2, map_zero]) (h (conj z) (by simpa using hi))
  · exact ⟨z.re, Complex.ext (by simp) (by simp [hi])⟩
  · exact absurd hz.2 (h z hi)

/-- If a complex polynomial `h` has no root in the closed upper half-plane, then neither has
`h + h'`. -/
theorem eval_add_derivative_ne_zero {h : ℂ[X]} (hh : ∀ u : ℂ, 0 ≤ u.im → h.eval u ≠ 0) {u : ℂ}
    (hu : 0 ≤ u.im) : (h + derivative h).eval u ≠ 0 := by
  have h0 := hh u hu
  rw [eval_add, (IsAlgClosed.splits h).eval_derivative_eq_eval_mul_sum h0, ← mul_one_add]
  refine mul_ne_zero h0 fun hS ↦ ?_
  have him : ∀ r ∈ h.roots, (1 / (u - r)).im < 0 := by
    intro r hr
    have hr : r.im < 0 := by
      by_contra! hr'
      exact hh r hr' (isRoot_of_mem_roots hr)
    have hur : 0 < (u - r).im := by rw [sub_im]; linarith
    rw [one_div, inv_im, neg_div, neg_lt_zero]
    exact div_pos hur (normSq_pos.2 fun h' ↦ by simp [h'] at hur)
  rcases eq_or_ne h.roots 0 with hr | hr
  · simp [hr] at hS
  · have hlt : (h.roots.map fun z ↦ 1 / (u - z)).sum.im < 0 := by
      have := map_multiset_sum imAddGroupHom (h.roots.map fun z ↦ 1 / (u - z))
      simp only [coe_imAddGroupHom, Multiset.map_map, Function.comp_def] at this
      rw [this]
      exact (Multiset.sum_lt_sum_of_nonempty hr him).trans_eq (by simp)
    have := congrArg im hS
    simp only [add_im, one_im, zero_im, zero_add] at this
    linarith

end Polynomial
