/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex polynomials with roots in the lower half-plane

A monic complex polynomial whose roots lie in the closed lower half-plane has norm at least
`x.im ^ p.natDegree` at any `x` in the closed upper half-plane. This follows by bounding each
root factor, and provides a uniform bound for real specialisation of real stable polynomials.

If a complex polynomial `h` has no root in the closed upper half-plane, then neither has
`h + h'`. This follows from the logarithmic derivative formula and is used to prove closure of
real stability under nonnegative directional derivatives.
-/

public section

namespace Polynomial

open Complex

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

/-- A monic complex polynomial whose roots all lie in the closed lower half-plane has absolute
value at least `(Im x)ⁿ` at every point `x` of the closed upper half-plane, `n` being its degree. -/
theorem im_pow_natDegree_le_norm_eval_of_roots_im_nonpos {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hroots : ∀ r ∈ Q.roots, r.im ≤ 0) {x : ℂ} (hx : 0 ≤ x.im) :
    x.im ^ Q.natDegree ≤ ‖Q.eval x‖ := by
  have hspl := IsAlgClosed.splits Q
  rw [hspl.eval_eq_prod_roots_of_monic hQ, Multiset.norm_prod_map, hspl.natDegree_eq_card_roots,
    ← Multiset.prod_replicate, ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hx) fun r hr ↦ ?_
  calc x.im ≤ (x - r).im := by rw [sub_im]; linarith [hroots r hr]
    _ ≤ ‖x - r‖ := im_le_norm _

end Polynomial
