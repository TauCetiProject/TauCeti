/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree

/-!
# Rooted forests of the complete graph

On `n` labelled vertices, the number of forests rooted at a prescribed set `R` of `k` vertices
(every component contains exactly one vertex of `R`) is `k n ^ (n - k - 1)` if `k < n`, and `1` if
`k = n`. Both cases are the division-free identity `n * #forests = k * n ^ (n - k)`. By the
rooted-forest theorem the number is the determinant of `n I - J`, with `J` the all-ones matrix, on
the `n - k` vertices off `R`. Summing over the root sets, there are
`(n - 1).choose (k - 1) * n ^ (n - k)` forests of `k` rooted trees on `n ≥ 1` labelled vertices,
for `k ≥ 1`.

## Main results

* `SimpleGraph.mul_card_rootedForests_top`: `n * #forests = k * n ^ (n - k)`.
* `SimpleGraph.card_rootedForests_top`: the number is `k * n ^ (n - k - 1)` if `R` is not the whole
  vertex set.
* `SimpleGraph.sum_card_rootedForests_top`: the number of forests of `k + 1` rooted trees.

## References

* Richard P. Stanley, *Enumerative Combinatorics*, Volume 2, 2nd ed., Cambridge University Press,
  2024, Proposition 5.3.2, p. 26.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Forests with prescribed roots.** On `n` labelled vertices, the number of forests rooted at a
set `R` of `k` vertices satisfies `n * #forests = k * n ^ (n - k)`. Both sides are `0` for `n = 0`
and for `k = 0`. -/
theorem mul_card_rootedForests_top (R : Finset V) :
    Fintype.card V * #((⊤ : SimpleGraph V).rootedForests R) =
      #R * Fintype.card V ^ (Fintype.card V - #R) := by
  -- The determinant of `n I - J` off `R` is the characteristic polynomial of `J` evaluated at `n`.
  have hdet : ((⊤ : SimpleGraph V).lapMatrix ℤ).submatrix (fun x : {x // x ∉ R} => x.val)
      (fun x => x.val) = scalar _ (Fintype.card V : ℤ) - vecMulVec 1 1 := by
    ext i j
    simp [lapMatrix_top, Matrix.natCast_apply, Subtype.ext_iff]
  have hcard : Fintype.card {x // x ∉ R} = Fintype.card V - #R := by simp
  have hR : #R ≤ Fintype.card V := card_le_univ R
  zify
  rw [← det_submatrix_lapMatrix, hdet, ← eval_charpoly, charpoly_vecMulVec, hcard]
  simp only [dotProduct_one, Pi.one_apply, sum_const, card_univ, hcard, nsmul_one, eval_sub,
    eval_smul, eval_pow, eval_X, smul_eq_mul]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hR
  rw [show Fintype.card V - #R = m by omega]
  cases m with
  | zero => simp [hm]
  | succ m =>
    rw [hm, Nat.add_sub_cancel]
    push_cast
    ring

/-- On `n` labelled vertices, the number of forests rooted at a set `R` of `k < n` vertices is
`k * n ^ (n - k - 1)`. For `k = n` the number is `1` (`SimpleGraph.rootedForests_univ`). -/
theorem card_rootedForests_top {R : Finset V} (hR : R ≠ univ) :
    #((⊤ : SimpleGraph V).rootedForests R) =
      #R * Fintype.card V ^ (Fintype.card V - #R - 1) := by
  have hlt : #R < Fintype.card V := (card_lt_iff_ne_univ R).mpr hR
  refine Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hlt) ?_
  rw [mul_card_rootedForests_top, mul_left_comm, mul_pow_sub_one (by omega)]

/-- On `n ≥ 1` labelled vertices there are `(n - 1).choose k * n ^ (n - (k + 1))` forests of
`k + 1` rooted trees, counted as pairs of a set of `k + 1` roots and a forest rooted at it. -/
theorem sum_card_rootedForests_top [Nonempty V] (k : ℕ) :
    ∑ R ∈ (univ : Finset V).powersetCard (k + 1), #((⊤ : SimpleGraph V).rootedForests R) =
      (Fintype.card V - 1).choose k * Fintype.card V ^ (Fintype.card V - (k + 1)) := by
  refine Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := V)) ?_
  rw [mul_sum, sum_congr rfl fun R hR => by
    rw [mul_card_rootedForests_top, (mem_powersetCard.mp hR).2], sum_const, card_powersetCard,
    card_univ, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := V))
  rw [hn, Nat.add_sub_cancel, Nat.add_one_mul_choose_eq]

end SimpleGraph
