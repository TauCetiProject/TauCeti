/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic

/-!
# The genus of `y² = x²ⁿ - 1`

Let `F = k(x, y)` with `y² = x²ⁿ - 1`, over a field `k` in which `2n ≠ 0`. Then `x²ⁿ - 1` is
squarefree of degree `2n`, so the genus formula for `y² = f(x)`
(`TauCeti.genus_eq_of_sq_eq`) gives genus `n - 1`. For `n = 3` this is the genus-two field
`y² = x⁶ - 1`.

## Main results

* `TauCeti.genus_eq_of_sq_eq_X_pow_sub_one`: `y² = x²ⁿ - 1` has genus `n - 1`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Example 3.7.6.
-/

public section

open Polynomial

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] {n : ℕ} {y : F}

/-- **The genus of `y² = x²ⁿ - 1`** is `n - 1` when `2n ≠ 0` in `k`. -/
theorem genus_eq_of_sq_eq_X_pow_sub_one (hn : (2 * n : k) ≠ 0) (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ (2 * n) - 1))) :
    genus k F = n - 1 := by
  have hdeg : (X ^ (2 * n) - 1 : k[X]).natDegree = 2 * n := by
    rw [← C_1, natDegree_X_pow_sub_C]
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  rw [genus_eq_of_sq_eq (left_ne_zero_of_mul hn)
    (X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hn)).squarefree (by omega) hgen hy, hdeg]
  omega

end TauCeti
