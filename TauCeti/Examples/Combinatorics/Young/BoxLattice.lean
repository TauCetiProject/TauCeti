/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BoxLattice.Operators
import Mathlib.Algebra.Polynomial.CoeffList
import TauCeti.Combinatorics.Young.BoxLattice.RankGeneratingFunction

/-!
# Examples on Young's lattice `L(m, n)`

These examples compute rank numbers of Young's lattice `L(m, n)` of partitions in an `m × n` box
(`TauCeti.YoungBox.card_filter_grade_eq_coeff_gaussianPoly`) and evaluate its explicit `sl₂`
structure (`TauCeti.YoungBox.isProctorStructure_raising_cornerWeight_lowering`).

* The rank numbers of `L(2, 2)` are `1, 1, 2, 1, 1` and those of `L(3, 4)` are
  `1, 1, 2, 3, 4, 4, 5, 4, 4, 3, 2, 1, 1`, the coefficients of `[4 2]` and `[7 3]`.
* In `L(1, n)`, the raising coefficients are the chain weights `(v + 1)(n - v)`. In `L(2, 2)`,
  the raising operator sends `e_∅` to `4 e_{(1)}`, and the commutator acts on `e_∅` by `-4`.

## References

* R. A. Proctor, *Solution of two difficult combinatorial problems with linear algebra*,
  Amer. Math. Monthly 89 (1982), 721–734.
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapter 6.
-/

public section

open Finset Polynomial TauCeti.YoungBox

namespace TauCeti.Examples.YoungBox

/-! ### Rank numbers of Young's lattice -/

/-- The rank numbers of `L(2, 2)` are `1, 1, 2, 1, 1`. -/
example :
    (List.range 5).map (fun j ↦ #{l : YoungBox 2 2 | grade ℕ l = j}) = [1, 1, 2, 1, 1] := by
  have h : gaussianPoly 4 2 = ofCoeffList [1, 1, 2, 1, 1] := by
    simp [gaussianPoly_succ_succ, ofCoeffList_cons]
    ring
  simp only [card_filter_grade_eq_coeff_gaussianPoly, Nat.reduceAdd, h, coeff_ofCoeffList]
  rfl

/-- The rank numbers of `L(3, 4)` are `1, 1, 2, 3, 4, 4, 5, 4, 4, 3, 2, 1, 1`. -/
example : (List.range 13).map (fun j ↦ #{l : YoungBox 3 4 | grade ℕ l = j}) =
    [1, 1, 2, 3, 4, 4, 5, 4, 4, 3, 2, 1, 1] := by
  have h : gaussianPoly 7 3 = ofCoeffList [1, 1, 2, 3, 4, 4, 5, 4, 4, 3, 2, 1, 1] := by
    simp [gaussianPoly_succ_succ, ofCoeffList_cons]
    ring
  simp only [card_filter_grade_eq_coeff_gaussianPoly, Nat.reduceAdd, h, coeff_ofCoeffList]
  rfl

/-! ### The explicit `sl₂` structure on Young's lattice -/

/-- In a one-row rectangle `L(1, n)`, adding the box in column `v + 1` has coefficient
`(v + 1)(n - v)`, the weight of the edge from `v` to `v + 1` in the chain Proctor structure
`TauCeti.exists_isProctorStructure_fin` with `t = n`. -/
example {n : ℕ} (x : YoungBox 1 n) (h : x.IsAddable 0) :
    raising (fun (r : Fin 1) c ↦ cornerWeight 1 n ((c : ℚ) - r.val - 1)) n (Pi.single x 1)
        (x.addCell 0 h) =
      ((x.val 0 : ℚ) + 1) * (n - (x.val 0 : ℚ)) := by
  simp [cornerWeight_def]
  ring

/-- In `L(2, 2)`, the raising operator sends `e_∅` to `4 e_{(1)}`. -/
example : raising (fun (r : Fin 2) c ↦ cornerWeight 2 2 ((c : ℚ) - r.val - 1)) 2
    (Pi.single ⊥ 1) = (4 : ℚ) • Pi.single (⟨![1, 0], by decide⟩ : YoungBox 2 2) 1 := by
  have h0 : (⊥ : YoungBox 2 2).IsAddable 0 := by decide
  have hadd : ∀ r : Fin 2, (⊥ : YoungBox 2 2).IsAddable r → r = 0 := by decide
  have hcell : (⊥ : YoungBox 2 2).addCell 0 h0 = ⟨![1, 0], by decide⟩ := by
    ext r : 2
    fin_cases r <;> apply Fin.ext <;> simp [addCell_apply_self, addCell_apply_of_ne]
  rw [raising_single_one, Fintype.sum_eq_single ⟨0, h0⟩ fun r hr ↦
    (hr (Subtype.ext (hadd r.val r.property))).elim]
  ext y
  simp [hcell, cornerWeight_def, Pi.single_apply]
  norm_num

/-- In `L(2, 2)`, the commutator of the raising and lowering operators acts on `e_∅` by
`2 · 0 - 4 = -4`. -/
example : (raising (fun (r : Fin 2) c ↦ cornerWeight 2 2 ((c : ℚ) - r.val - 1)) 2 *
      lowering ℚ 2 2 - lowering ℚ 2 2 *
      raising (fun (r : Fin 2) c ↦ cornerWeight 2 2 ((c : ℚ) - r.val - 1)) 2)
      (Pi.single ⊥ 1) = (-4 : ℚ) • Pi.single ⊥ 1 := by
  rw [(isProctorStructure_raising_cornerWeight_lowering 2 2).mul_sub_mul, gradeOp_single]
  norm_num

end TauCeti.Examples.YoungBox
