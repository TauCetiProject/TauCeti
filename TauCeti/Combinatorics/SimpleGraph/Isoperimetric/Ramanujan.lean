/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Cheeger
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.ExpanderFamily
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius

/-!
# Ramanujan graphs are expanders

A connected Ramanujan graph (`SimpleGraph.IsRamanujan`) for the parameter `q` has second largest
adjacency eigenvalue `θ₂ ≤ 2 √q` (`SimpleGraph.IsRamanujan.secondAdjEigenvalue_le_two_mul_sqrt`),
so if it is `(q + 1)`-regular its spectral gap is at least `q + 1 - 2 √q = (√q - 1) ^ 2`. By the
lower half of the Cheeger inequality its isoperimetric constant is then at least
`(√q - 1) ^ 2 / 2`. This bound depends only on `q`, and is positive for `q ≠ 1`; so connected
`(q + 1)`-regular Ramanujan graphs whose orders tend to infinity form an expander family.

The case `q = 1` is a genuine exception: every `2`-regular graph is Ramanujan for `q = 1`, and the
cycles are not an expander family (`SimpleGraph.not_isExpanderFamily_cycleGraph`).

## Main results

* `SimpleGraph.IsRamanujan.sqrt_sub_one_sq_div_two_le_isoperimetricConstant`: a connected
  `(q + 1)`-regular Ramanujan graph has isoperimetric constant at least `(√q - 1) ^ 2 / 2`.
* `SimpleGraph.isExpanderFamily_of_isRamanujan`: for `q ≠ 1`, connected `(q + 1)`-regular
  Ramanujan graphs whose orders tend to infinity form an expander family.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  Definition 0.9.9 and the discussion after it, p. 4, and Theorem 1.2.3, p. 13.
-/

public section

open Filter

namespace SimpleGraph

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ}

/-- **Ramanujan graphs expand.** A connected `(q + 1)`-regular Ramanujan graph has isoperimetric
constant at least `(√q - 1) ^ 2 / 2`, half of the lower bound `q + 1 - 2 √q` on its spectral
gap. -/
theorem IsRamanujan.sqrt_sub_one_sq_div_two_le_isoperimetricConstant (hR : G.IsRamanujan q)
    (hc : G.Connected) (hG : G.IsRegularOfDegree (q + 1)) :
    (√q - 1) ^ 2 / 2 ≤ G.isoperimetricConstant := by
  have := hc.nonempty
  refine le_trans ?_ (isoperimetricConstant_bounds_of_isRegularOfDegree hG).1
  have hθ := hR.secondAdjEigenvalue_le_two_mul_sqrt hc
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  push_cast
  linarith [hθ, hsq]

end Graph

/-- **Ramanujan families are expander families** (Davidoff–Sarnak–Valette, p. 4). For `q ≠ 1`, a
family of connected `(q + 1)`-regular Ramanujan graphs whose orders tend to infinity is an
expander family of degree `q + 1`: the isoperimetric constant of every member is at least
`(√q - 1) ^ 2 / 2 > 0`. -/
theorem isExpanderFamily_of_isRamanujan {q : ℕ} (hq : q ≠ 1) {V : ℕ → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)] {X : ∀ m, SimpleGraph (V m)}
    [∀ m, DecidableRel (X m).Adj] (hc : ∀ m, (X m).Connected)
    (hr : ∀ m, (X m).IsRegularOfDegree (q + 1)) (hR : ∀ m, (X m).IsRamanujan q)
    (hn : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) :
    IsExpanderFamily (q + 1) X := by
  have hq' : √(q : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hq (by exact_mod_cast Real.sqrt_eq_one.1 h)
  exact ⟨hc, hr, hn, (√q - 1) ^ 2 / 2, by positivity,
    fun m _ ↦ (hR m).sqrt_sub_one_sq_div_two_le_isoperimetricConstant (hc m) (hr m)⟩

end SimpleGraph
