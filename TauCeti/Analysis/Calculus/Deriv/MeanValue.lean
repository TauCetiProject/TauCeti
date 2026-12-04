/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mean value theorem and monotonicity

Mathlib's `monotoneOn_of_hasDerivWithinAt_nonneg` asks for continuity on a convex set `D ⊆ ℝ` and
for derivatives within `interior D` at each interior point
(`HasDerivWithinAt f (f' x) (interior D) x`). When the function has a derivative (`HasDerivAt`)
at every point of `D`, both hypotheses follow, and `TauCeti.monotoneOn_of_hasDerivAt_nonneg`
packages this common special case; as in Mathlib, the derivative need only be nonnegative on
`interior D`.

`TauCeti.exists_derivWithin_Icc_eq_slope` is the mean value theorem for a function differentiable
on a closed interval `[l, r]`, with the derivative taken within `[l, r]` and the two points of
`[l, r]` in either order.

## Main results

* `TauCeti.monotoneOn_of_hasDerivAt_nonneg`: monotonicity from a nonnegative derivative.
* `TauCeti.exists_derivWithin_Icc_eq_slope`: the slope of `f` between two distinct points of
  `[l, r]` is the derivative of `f` within `[l, r]` at some point of `[l, r]`.
-/

public section

open Set

namespace TauCeti

/-- A function with a derivative at every point of a convex set `D ⊆ ℝ`, nonnegative on the
interior of `D`, is monotone on `D`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

/-- **Mean value theorem inside an interval.** If `f` is differentiable on `[l, r]` and `a ≠ b`
lie in `[l, r]`, the slope of `f` between `a` and `b` is the derivative of `f` within `[l, r]` at
some point of `[l, r]`. -/
theorem exists_derivWithin_Icc_eq_slope {f : ℝ → ℝ} {l r a b : ℝ}
    (hf : DifferentiableOn ℝ f (Icc l r)) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b) :
    ∃ t ∈ Icc l r, derivWithin f (Icc l r) t = (f b - f a) / (b - a) := by
  have key {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hlt : a < b) :
      ∃ t ∈ Icc l r, derivWithin f (Icc l r) t = (f b - f a) / (b - a) := by
    have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hlt (hf.continuousOn.mono hsub)
      (hf.mono (Ioo_subset_Icc_self.trans hsub))
    refine ⟨t, hsub (Ioo_subset_Icc_self ht), ?_⟩
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds (ha.1.trans_lt ht.1) (ht.2.trans_le hb.2))]
  rcases hab.lt_or_gt with hab | hba
  · exact key ha hb hab
  · obtain ⟨t, ht, h⟩ := key hb ha hba
    exact ⟨t, ht, h.trans (by rw [← neg_sub (f b), ← neg_sub b, neg_div_neg_eq])⟩

end TauCeti
