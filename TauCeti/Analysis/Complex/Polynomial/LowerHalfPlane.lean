/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bounds for polynomials with roots in the lower half-plane

A monic complex polynomial whose roots lie in the closed lower half-plane has norm at least
`x.im ^ p.natDegree` at any `x` in the closed upper half-plane. This follows by bounding each
root factor, and provides a uniform bound for real specialisation of real stable polynomials.
-/

public section

namespace Polynomial

open Complex

/-- A monic complex polynomial whose roots all lie in the closed lower half-plane has absolute
value at least `(Im x)ⁿ` at every point `x` of the closed upper half-plane, `n` being its degree. -/
theorem pow_natDegree_le_norm_eval_of_roots_im_nonpos {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hroots : ∀ r ∈ Q.roots, r.im ≤ 0) {x : ℂ} (hx : 0 ≤ x.im) :
    x.im ^ Q.natDegree ≤ ‖Q.eval x‖ := by
  have hspl := IsAlgClosed.splits Q
  rw [hspl.eval_eq_prod_roots_of_monic hQ, Multiset.norm_prod_map, hspl.natDegree_eq_card_roots,
    ← Multiset.prod_replicate, ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hx) fun r hr ↦ ?_
  calc x.im ≤ (x - r).im := by rw [sub_im]; linarith [hroots r hr]
    _ ≤ ‖x - r‖ := im_le_norm _

end Polynomial
