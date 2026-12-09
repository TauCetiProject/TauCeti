/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Muirhead

/-!
# Checks for the Muirhead symmetric sum

* In two variables, `muirheadSum α x = x₀ ^ α₀ x₁ ^ α₁ + x₁ ^ α₀ x₀ ^ α₁`
  (`muirheadSum_fin_two`). At `x = (1, 2)`, `muirheadSum (1, 1) x = 4` and
  `muirheadSum (2, 0) x = 5`, which matches `(1, 1) ≺ (2, 0)` (`muirheadSum_one_one`,
  `muirheadSum_two_zero`).
* `muirheadSum 0 x = (card ι)!` for every `x` (`TauCeti.muirheadSum_zero_left`).
* The arithmetic-geometric mean inequality is the Muirhead inequality for the constant exponent
  `(∑ β) / card ι`, which is majorized by `β` (`muirheadSum_const_sum_div_card_le`).
-/

public section

open Finset

namespace TauCeti.Examples.Muirhead

/-- The Muirhead sum in two variables: `x₀ ^ α₀ x₁ ^ α₁ + x₁ ^ α₀ x₀ ^ α₁`. -/
theorem muirheadSum_fin_two (α x : Fin 2 → ℝ) :
    muirheadSum α x = x 0 ^ α 0 * x 1 ^ α 1 + x 1 ^ α 0 * x 0 ^ α 1 := by
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [muirheadSum_def, huniv, sum_pair (by decide)]
  simp [Fin.prod_univ_two]

/-- `muirheadSum (1, 1) (1, 2) = 4`. -/
theorem muirheadSum_one_one : muirheadSum ![1, 1] (![1, 2] : Fin 2 → ℝ) = 4 := by
  norm_num [muirheadSum_fin_two]

/-- `muirheadSum (2, 0) (1, 2) = 5`. -/
theorem muirheadSum_two_zero : muirheadSum ![2, 0] (![1, 2] : Fin 2 → ℝ) = 5 := by
  norm_num [muirheadSum_fin_two]

/-- The Muirhead sum with the zero exponent is `(card ι)!`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    muirheadSum 0 x = (Fintype.card ι).factorial :=
  muirheadSum_zero_left x

/-- The arithmetic-geometric mean inequality as a Muirhead inequality: the constant exponent
`(∑ β) / card ι` is majorized by `β`. -/
theorem muirheadSum_const_sum_div_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    muirheadSum (fun _ ↦ (∑ j, β j) / Fintype.card ι) x ≤ muirheadSum β x :=
  (majorizes_const_sum_div_card β).muirheadSum_le hx

end TauCeti.Examples.Muirhead
