/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
import TauCeti.Analysis.Matrix.SpectralMeasure.PointMeasure
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.MeasureTheory.Function.ToIntervalMod

/-!
# The point measure of eigenangles of a complex matrix

The eigenangles of a complex matrix `A` are the arguments of the roots of its characteristic
polynomial, reduced modulo `2π` to `[0, 2π)`, with algebraic multiplicity. A zero root, whose
argument is `0` by convention, contributes the angle `0`. The eigenangles have no canonical order,
so they are recorded as a point measure on `ℝ`, `Matrix.eigenanglePointMeasure A`. For a unitary
matrix, whose eigenvalues lie on the unit circle, the eigenangles determine the eigenvalues. The
eigenvalues themselves form the point measure `Matrix.eigenvaluePointMeasure A` on `ℂ`.

## Main definitions

* `Matrix.eigenanglePointMeasure`: the point measure of the eigenangles of a complex matrix.

## Main results

* `Matrix.count_eigenanglePointMeasure`: the eigenangle point measure counts characteristic roots.
* `Matrix.count_Ico_eigenanglePointMeasure`: all of them have their eigenangle in `[0, 2π)`.
* `Matrix.eigenanglePointMeasure_units_conj`: it is invariant under conjugation.
* `Matrix.measurable_eigenanglePointMeasure`: it is a measurable function of the matrix.
* `Matrix.eigenanglePointMeasure_diagonal_exp_mul_I`: the eigenangles of `diag(e^{iθ})` are the
  entries of `θ` modulo `2π`; `Matrix.eigenanglePointMeasure_diagonal_exp_mul_I_of_mem_Ico`: for
  `θ ∈ [0, 2π) ^ n` they are the entries of `θ`.
-/

public section

noncomputable section

open Complex MeasureTheory TauCeti

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **eigenangle point measure** of a complex square matrix `A`: the point measure on `ℝ` with
an atom at the argument, reduced modulo `2π` to `[0, 2π)`, of each root of the characteristic
polynomial of `A`, counted with algebraic multiplicity. A zero root contributes an atom at `0`. -/
def eigenanglePointMeasure (A : Matrix ι ι ℂ) : PointMeasure ℝ :=
  (A.charpoly.roots.map fun z ↦ PointMeasure.dirac (toIcoMod Real.two_pi_pos 0 (arg z))).sum

/-- The defining formula of the eigenangle point measure. -/
theorem eigenanglePointMeasure_def (A : Matrix ι ι ℂ) :
    A.eigenanglePointMeasure = (A.charpoly.roots.map fun z ↦
      PointMeasure.dirac (toIcoMod Real.two_pi_pos 0 (arg z))).sum := (rfl)

/-- The number of eigenangles of `A` in a set `B` is the number of roots of the characteristic
polynomial of `A` whose argument, reduced modulo `2π` to `[0, 2π)`, lies in `B`, counted with
algebraic multiplicity. -/
theorem count_eigenanglePointMeasure (A : Matrix ι ι ℂ) (B : Set ℝ)
    [DecidablePred fun z ↦ toIcoMod Real.two_pi_pos 0 (arg z) ∈ B] :
    A.eigenanglePointMeasure.count B =
      (A.charpoly.roots.filter fun z ↦ toIcoMod Real.two_pi_pos 0 (arg z) ∈ B).card := by
  classical
  rw [PointMeasure.count_eq_iff, eigenanglePointMeasure_def, ENat.toENNReal_coe,
    ← PointMeasure.toMeasureAddMonoidHom_apply, map_multiset_sum, Multiset.map_map]
  have h := Multiset.measure_apply_sum_map_dirac
    (A.charpoly.roots.map fun z ↦ toIcoMod Real.two_pi_pos 0 (arg z)) B
  simpa only [Multiset.map_map, Multiset.filter_map, Multiset.card_map, Function.comp_def,
    PointMeasure.toMeasureAddMonoidHom_apply, PointMeasure.toMeasure_dirac] using h

/-- Conjugating a matrix by an invertible matrix does not change its eigenangles. -/
@[simp]
theorem eigenanglePointMeasure_units_conj (M : (Matrix ι ι ℂ)ˣ) (A : Matrix ι ι ℂ) :
    (M.val * A * M.val⁻¹).eigenanglePointMeasure = A.eigenanglePointMeasure := by
  rw [eigenanglePointMeasure_def, eigenanglePointMeasure_def, charpoly_units_conj]

/-- The total number of eigenangles is the size of the matrix. -/
@[simp]
theorem count_univ_eigenanglePointMeasure (A : Matrix ι ι ℂ) :
    A.eigenanglePointMeasure.count Set.univ = Fintype.card ι := by
  classical
  rw [count_eigenanglePointMeasure, Multiset.filter_eq_self.2 fun _ _ ↦ Set.mem_univ _,
    card_roots_charpoly_of_isAlgClosed]

/-- All eigenangles lie in `[0, 2π)`: their number there is the size of the matrix. -/
@[simp]
theorem count_Ico_eigenanglePointMeasure (A : Matrix ι ι ℂ) :
    A.eigenanglePointMeasure.count (Set.Ico 0 (2 * Real.pi)) = Fintype.card ι := by
  classical
  have h (z : ℂ) : toIcoMod Real.two_pi_pos 0 (arg z) ∈ Set.Ico 0 (2 * Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 (arg z)
  rw [← count_univ_eigenanglePointMeasure A, count_eigenanglePointMeasure,
    count_eigenanglePointMeasure]
  simp only [h, Set.mem_univ]

/-- The eigenangle point measure depends measurably on the matrix. -/
@[fun_prop]
theorem measurable_eigenanglePointMeasure :
    Measurable (eigenanglePointMeasure : Matrix ι ι ℂ → PointMeasure ℝ) := by
  classical
  refine PointMeasure.measurable_iff_count.2 fun B hB ↦ ?_
  have hm : Measurable fun z : ℂ ↦ toIcoMod Real.two_pi_pos 0 (arg z) :=
    (measurable_toIcoMod Real.two_pi_pos 0).comp measurable_arg
  -- The eigenangles in `B` are the eigenvalues in the Borel set of `z` with angle in `B`.
  have h := (PointMeasure.measurable_count (hm hB)).comp
    (measurable_eigenvaluePointMeasure (n := ι))
  simpa only [Function.comp_def, count_eigenvaluePointMeasure, Set.mem_preimage,
    count_eigenanglePointMeasure] using h

/-- The eigenangles of `diag(e^{iθ})` are the entries of `θ`, reduced modulo `2π` to `[0, 2π)`. -/
theorem eigenanglePointMeasure_diagonal_exp_mul_I (θ : ι → ℝ) :
    (diagonal fun i ↦ exp (θ i * I)).eigenanglePointMeasure =
      ∑ i, PointMeasure.dirac (toIcoMod Real.two_pi_pos 0 (θ i)) := by
  rw [eigenanglePointMeasure_def, roots_charpoly_diagonal, Multiset.map_map, Finset.sum]
  simp only [Function.comp_def, toIcoMod_arg_exp_mul_I]

/-- The eigenangles of `diag(e^{iθ})`, for `θ ∈ [0, 2π) ^ n`, are the entries of `θ`. -/
theorem eigenanglePointMeasure_diagonal_exp_mul_I_of_mem_Ico {n : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) :
    (diagonal fun i ↦ exp (θ i * I)).eigenanglePointMeasure = PointMeasure.ofTuple θ := by
  have h (i : Fin n) : toIcoMod Real.two_pi_pos 0 (θ i) = θ i :=
    (toIcoMod_eq_self Real.two_pi_pos).2 (by simpa only [zero_add] using hθ i)
  simp only [eigenanglePointMeasure_diagonal_exp_mul_I, h, PointMeasure.ofTuple_def]

end Matrix
