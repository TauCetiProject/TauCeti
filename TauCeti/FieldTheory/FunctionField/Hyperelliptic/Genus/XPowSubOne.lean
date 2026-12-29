/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# The genus of `y² = xᵐ - 1`

Let `F = k(x, y)` with `y² = xᵐ - 1`, over a field `k` in which `2 ≠ 0` and `m ≠ 0`. Then
`xᵐ - 1` is squarefree of degree `m`, so the genus formula for `y² = f(x)`
(`TauCeti.genus_eq_of_sq_eq`) gives genus `(m - 1) / 2`. For `m = 5` and `m = 6` these are the
genus-two fields `y² = x⁵ - 1` and `y² = x⁶ - 1`.

## Main results

* `TauCeti.genus_eq_of_sq_eq_X_pow_sub_one`: `y² = xᵐ - 1` has genus `(m - 1) / 2`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Example 3.7.6.
-/

public section

open Polynomial

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] {m : ℕ} {y : F}

/-- **The genus of `y² = xᵐ - 1`** is `(m - 1) / 2` when `2 ≠ 0` and `m ≠ 0` in `k`. -/
theorem genus_eq_of_sq_eq_X_pow_sub_one (h2 : (2 : k) ≠ 0) (hm : (m : k) ≠ 0)
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X ^ m - 1))) :
    genus k F = (m - 1) / 2 := by
  have : NeZero (m : k) := ⟨hm⟩
  simpa using genus_eq_of_sq_eq h2 (X_pow_sub_one_separable_iff.mpr hm).squarefree
    (by rw [natDegree_X_pow_sub_one]; exact NeZero.pos_of_neZero_natCast k) hgen hy

end TauCeti
