/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Algebra.Star.BigOperators
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Words in unitary conjugates of matrices

For a family `U i`, `i : ι`, of `n × n` unitary matrices over `ℝ` or `ℂ` and a list `w` of letters
`(i, X)`, each a label together with an `n × n` matrix, `TauCeti.conjWord U w` is the ordered
product of the conjugates `U i * X * star (U i)`. These are the monomials whose traces are averaged
over Haar distributed unitaries when one studies the joint moments of the matrices
`U i * B i * star (U i)`: different letters with the same label are conjugated by the same unitary.

## Main definitions

* `TauCeti.conjWord U w`: the value of the word `w` at the unitaries `U`.

## Main results

* `TauCeti.star_conjWord`: the adjoint of a word is the reversed word of adjoint letters.
* `TauCeti.conjWord_mul_left`, `TauCeti.trace_conjWord_mul_left`: multiplying all unitaries on the
  left by the same unitary conjugates the value of a word and keeps its trace.
* `TauCeti.l2_opNorm_conjWord_le`: a word of `k` letters of operator norm at most `D` has operator
  norm at most `D ^ k`.
-/

public section

open Matrix

namespace TauCeti

variable {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The value at a family `U` of unitary matrices of a word `w` of letters `(i, X)`: the ordered
product of the conjugates `U i * X * star (U i)`. -/
def conjWord (U : ι → unitaryGroup n 𝕜) (w : List (ι × Matrix n n 𝕜)) : Matrix n n 𝕜 :=
  (w.map fun x ↦ Unitary.conjStarAlgAut 𝕜 _ (U x.1) x.2).prod

/-- The value of a word, as the product of a list. -/
theorem conjWord_def (U : ι → unitaryGroup n 𝕜) (w : List (ι × Matrix n n 𝕜)) :
    conjWord U w = (w.map fun x ↦ Unitary.conjStarAlgAut 𝕜 _ (U x.1) x.2).prod := by
  rw [conjWord]

/-- The empty word has value `1`. -/
@[simp]
theorem conjWord_nil (U : ι → unitaryGroup n 𝕜) :
    conjWord U ([] : List (ι × Matrix n n 𝕜)) = 1 := by
  simp [conjWord]

/-- The value of a word is the conjugate of its first letter times the value of the rest. -/
@[simp]
theorem conjWord_cons (U : ι → unitaryGroup n 𝕜) (x : ι × Matrix n n 𝕜)
    (w : List (ι × Matrix n n 𝕜)) :
    conjWord U (x :: w) = Unitary.conjStarAlgAut 𝕜 _ (U x.1) x.2 * conjWord U w := by
  simp [conjWord]

/-- Concatenation of words multiplies their values. -/
@[simp]
theorem conjWord_append (U : ι → unitaryGroup n 𝕜) (v w : List (ι × Matrix n n 𝕜)) :
    conjWord U (v ++ w) = conjWord U v * conjWord U w := by
  simp [conjWord]

/-- Multiplying every unitary on the left by `g` conjugates the value of a word by `g`. -/
theorem conjWord_mul_left (g : unitaryGroup n 𝕜) (U : ι → unitaryGroup n 𝕜)
    (w : List (ι × Matrix n n 𝕜)) :
    conjWord (fun i ↦ g * U i) w = Unitary.conjStarAlgAut 𝕜 _ g (conjWord U w) := by
  simp only [conjWord_def, Unitary.conjStarAlgAut_mul_apply, map_list_prod, List.map_map,
    Function.comp_def]

/-- Multiplying every unitary on the left by `g` does not change the trace of a word. -/
theorem trace_conjWord_mul_left (g : unitaryGroup n 𝕜) (U : ι → unitaryGroup n 𝕜)
    (w : List (ι × Matrix n n 𝕜)) :
    (conjWord (fun i ↦ g * U i) w).trace = (conjWord U w).trace := by
  rw [conjWord_mul_left, trace_conjStarAlgAut]

/-- The value of a word depends continuously on the unitaries. -/
theorem continuous_conjWord (w : List (ι × Matrix n n 𝕜)) :
    Continuous fun U : ι → unitaryGroup n 𝕜 ↦ conjWord U w := by
  simp only [conjWord_def, Unitary.conjStarAlgAut_apply]
  exact continuous_list_prod _ fun x _ ↦ by fun_prop

/-- Taking adjoints reverses a word and takes the adjoints of its letters. -/
theorem star_conjWord (U : ι → unitaryGroup n 𝕜) (w : List (ι × Matrix n n 𝕜)) :
    star (conjWord U w) = conjWord U (w.map (Prod.map id star)).reverse := by
  simp only [conjWord_def, star_list_prod, List.map_reverse, List.map_map, Function.comp_def,
    Prod.map_fst, Prod.map_snd, id_eq, map_star]

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of a word of `k` letters of norm at most `D` is at most `D ^ k`. -/
theorem l2_opNorm_conjWord_le (U : ι → unitaryGroup n 𝕜) {w : List (ι × Matrix n n 𝕜)} {D : ℝ}
    (hw : ∀ x ∈ w, ‖x.2‖ ≤ D) : ‖conjWord U w‖ ≤ D ^ w.length := by
  rcases eq_or_ne w [] with rfl | hne
  · simpa using CStarRing.norm_one_le (E := Matrix n n 𝕜)
  · rw [conjWord_def, ← List.prod_replicate, ← List.map_const']
    refine (List.norm_prod_le' (by simpa using hne)).trans ?_
    rw [List.map_map]
    refine List.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) fun x hx ↦ ?_
    rw [Function.comp_apply, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hw x hx

end TauCeti
