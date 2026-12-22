/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Coefficient sums of square matrices

The sum of squared entries of a sum of two matrices minus a scalar multiple of the identity
expands into the two squared sums, the entrywise product sum, and the two diagonal sums.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

namespace Matrix

/-- Expand the sum of squared entries of `A + B - c • 1`. -/
theorem sum_sq_add_sub_smul_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B : Matrix ι ι R) (c : R) :
    (∑ i, ∑ j, ((A + B - c • 1) i j) ^ 2) =
      (∑ i, ∑ j, A i j ^ 2) + 2 * (∑ i, ∑ j, A i j * B i j) +
        (∑ i, ∑ j, B i j ^ 2) - 2 * c * ((∑ i, A i i) + (∑ i, B i i)) +
        (Fintype.card ι : R) * c ^ 2 := by
  have h (i j : ι) :
      ((A + B - c • 1) i j) ^ 2 =
        A i j ^ 2 + 2 * (A i j * B i j) + B i j ^ 2 +
          (if i = j then -2 * c * A i i - 2 * c * B i i + c ^ 2 else 0) := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs with hij
    · subst j
      ring
    · ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Matrix
