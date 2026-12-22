/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Algebra.Star.BigOperators
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# Words in unitary conjugates of matrices

For a family `U i`, `i : ι`, of `n × n` unitary matrices and a list `w` of letters `(i, X)`, each a
label together with an `n × n` matrix, `TauCeti.conjWord U w` is the ordered product of the
conjugates `U i * X * star (U i)`. These are the monomials whose traces are averaged over Haar
distributed unitaries when one studies the joint moments of the matrices `U i * B i * star (U i)`:
different letters with the same label are conjugated by the same unitary.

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

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- The value at a family `U` of unitary matrices of a word `w` of letters `(i, X)`: the ordered
product of the conjugates `U i * X * star (U i)`. -/
def conjWord (U : ι → unitaryGroup n ℂ) (w : List (ι × Matrix n n ℂ)) : Matrix n n ℂ :=
  (w.map fun x ↦ Unitary.conjStarAlgAut ℂ _ (U x.1) x.2).prod

/-- The value of a word, as the product of a list. -/
theorem conjWord_def (U : ι → unitaryGroup n ℂ) (w : List (ι × Matrix n n ℂ)) :
    conjWord U w = (w.map fun x ↦ Unitary.conjStarAlgAut ℂ _ (U x.1) x.2).prod := by
  rw [conjWord]

/-- The empty word has value `1`. -/
@[simp]
theorem conjWord_nil (U : ι → unitaryGroup n ℂ) :
    conjWord U ([] : List (ι × Matrix n n ℂ)) = 1 := by
  simp [conjWord]

/-- The value of a word is the conjugate of its first letter times the value of the rest. -/
@[simp]
theorem conjWord_cons (U : ι → unitaryGroup n ℂ) (x : ι × Matrix n n ℂ)
    (w : List (ι × Matrix n n ℂ)) :
    conjWord U (x :: w) = Unitary.conjStarAlgAut ℂ _ (U x.1) x.2 * conjWord U w := by
  simp [conjWord]

/-- The value of a one-letter word is the conjugate of its letter. -/
theorem conjWord_singleton (U : ι → unitaryGroup n ℂ) (x : ι × Matrix n n ℂ) :
    conjWord U [x] = Unitary.conjStarAlgAut ℂ _ (U x.1) x.2 := by
  simp [conjWord]

/-- Concatenation of words multiplies their values. -/
@[simp]
theorem conjWord_append (U : ι → unitaryGroup n ℂ) (v w : List (ι × Matrix n n ℂ)) :
    conjWord U (v ++ w) = conjWord U v * conjWord U w := by
  simp [conjWord]

/-- Multiplying every unitary on the left by `g` conjugates the value of a word by `g`. -/
theorem conjWord_mul_left (g : unitaryGroup n ℂ) (U : ι → unitaryGroup n ℂ)
    (w : List (ι × Matrix n n ℂ)) :
    conjWord (fun i ↦ g * U i) w = Unitary.conjStarAlgAut ℂ _ g (conjWord U w) := by
  simp only [conjWord_def, Unitary.conjStarAlgAut_mul_apply, map_list_prod, List.map_map,
    Function.comp_def]

/-- Multiplying every unitary on the left by `g` does not change the trace of a word. -/
theorem trace_conjWord_mul_left (g : unitaryGroup n ℂ) (U : ι → unitaryGroup n ℂ)
    (w : List (ι × Matrix n n ℂ)) :
    (conjWord (fun i ↦ g * U i) w).trace = (conjWord U w).trace := by
  rw [conjWord_mul_left, Unitary.conjStarAlgAut_apply]
  exact trace_units_conj (Unitary.toUnits g) _

/-- The value of a word depends continuously on the unitaries. -/
theorem continuous_conjWord (w : List (ι × Matrix n n ℂ)) :
    Continuous fun U : ι → unitaryGroup n ℂ ↦ conjWord U w := by
  simp only [conjWord_def, Unitary.conjStarAlgAut_apply]
  exact continuous_list_prod _ fun x _ ↦ by fun_prop

/-- Taking adjoints reverses a word and takes the adjoints of its letters. -/
theorem star_conjWord (U : ι → unitaryGroup n ℂ) (w : List (ι × Matrix n n ℂ)) :
    star (conjWord U w) = conjWord U (w.map (Prod.map id star)).reverse := by
  simp only [conjWord_def, star_list_prod, List.map_reverse, List.map_map, Function.comp_def,
    Prod.map_fst, Prod.map_snd, id_eq, map_star]

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of a word of `k` letters of norm at most `D` is at most `D ^ k`. -/
theorem l2_opNorm_conjWord_le (U : ι → unitaryGroup n ℂ) {w : List (ι × Matrix n n ℂ)} {D : ℝ}
    (hw : ∀ x ∈ w, ‖x.2‖ ≤ D) : ‖conjWord U w‖ ≤ D ^ w.length := by
  induction w with
  | nil => simpa using CStarRing.norm_one_le (E := Matrix n n ℂ)
  | cons x w ih =>
    rw [List.forall_mem_cons] at hw
    rw [conjWord_cons, List.length_cons, pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (ih hw.2) (norm_nonneg _)
      ((norm_nonneg _).trans hw.1))
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
    exact hw.1

end TauCeti
