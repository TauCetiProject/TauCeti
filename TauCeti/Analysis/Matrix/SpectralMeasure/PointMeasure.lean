/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.MeasureTheory.Measure.PointMeasure.Map
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
import TauCeti.Analysis.Matrix.SpectralMeasure.Continuous
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.MeasureTheory.Measure.Dirac
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The eigenvalue point measure of a complex matrix

The eigenvalues of a complex square matrix `A`, counted with algebraic multiplicity, form the
point measure `N_A = ∑_z δ_z` on `ℂ`, the sum running over the roots `z` of the characteristic
polynomial (`Matrix.eigenvaluePointMeasure`). Its count on a set `B` is the number of eigenvalues
in `B`, and its total count is the size of the matrix. For a matrix of positive size `n` it is `n`
times the empirical eigenvalue measure `Matrix.eigenvalueMeasure`; unlike that probability
measure it is defined for the empty matrix too, where it is `0`.

The point measure depends measurably on the matrix, so the eigenvalues of a random matrix form a
point process on `ℂ`, and the numbers of eigenvalues in measurable windows are random variables.
No measurable ordering of the eigenvalues is involved.

## Main definitions

* `Matrix.eigenvaluePointMeasure`: the point measure of the eigenvalues, counted with algebraic
  multiplicity.

## Main results

* `Matrix.count_eigenvaluePointMeasure`: the count on a set is the number of characteristic roots
  in it, with multiplicity.
* `Matrix.count_eigenvaluePointMeasure_eq_zero_iff`: the count on `B` vanishes exactly when `B`
  contains no point of the spectrum.
* `Matrix.toMeasure_eigenvaluePointMeasure_eq_smul`: `N_A = n L_A`.
* `Matrix.eigenvaluePointMeasure_eq_ofTuple`: any listing of the characteristic roots computes the
  point measure.
* `Matrix.eigenvaluePointMeasure_aeval`, `Matrix.eigenvaluePointMeasure_smul`: the eigenvalues of
  `p(A)`, and of `c A` for `c ≠ 0`.
* `Matrix.measurable_eigenvaluePointMeasure`: measurability in the matrix.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §4.2.1 (point processes and their counts).
-/

public section

noncomputable section

open MeasureTheory Polynomial TauCeti
open scoped ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **eigenvalue point measure** `N_A = ∑_z δ_z` of a complex square matrix, the sum running
over the roots `z` of its characteristic polynomial with algebraic multiplicity. -/
def eigenvaluePointMeasure (A : Matrix n n ℂ) : PointMeasure ℂ :=
  (A.charpoly.roots.map PointMeasure.dirac).sum

/-- Defining formula for `Matrix.eigenvaluePointMeasure`. -/
theorem eigenvaluePointMeasure_def (A : Matrix n n ℂ) :
    A.eigenvaluePointMeasure = (A.charpoly.roots.map PointMeasure.dirac).sum :=
  (rfl)

/-- The measure underlying the eigenvalue point measure is the sum of the Dirac masses at the
characteristic roots, counted with algebraic multiplicity. -/
theorem toMeasure_eigenvaluePointMeasure (A : Matrix n n ℂ) :
    (A.eigenvaluePointMeasure : Measure ℂ) = (A.charpoly.roots.map Measure.dirac).sum := by
  rw [eigenvaluePointMeasure_def, ← PointMeasure.toMeasureAddMonoidHom_apply,
    map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, PointMeasure.toMeasureAddMonoidHom_apply,
    PointMeasure.toMeasure_dirac]

/-- The eigenvalue point measure of a matrix of positive size `n` is `n` times its empirical
eigenvalue measure. -/
theorem toMeasure_eigenvaluePointMeasure_eq_smul [Nonempty n] (A : Matrix n n ℂ) :
    (A.eigenvaluePointMeasure : Measure ℂ) =
      (Fintype.card n : ℝ≥0∞) • (A.eigenvalueMeasure : Measure ℂ) := by
  rw [toMeasure_eigenvaluePointMeasure, eigenvalueMeasure_toMeasure, smul_smul,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_smul]

/-- The number of eigenvalues in a set `B` is the number of characteristic roots in `B`, counted
with algebraic multiplicity. -/
theorem count_eigenvaluePointMeasure (A : Matrix n n ℂ) (B : Set ℂ) [DecidablePred (· ∈ B)] :
    A.eigenvaluePointMeasure.count B = Multiset.card (A.charpoly.roots.filter (· ∈ B)) := by
  rw [PointMeasure.count_eq_iff, toMeasure_eigenvaluePointMeasure,
    Multiset.measure_apply_sum_map_dirac, ENat.toENNReal_coe]

/-- A complex matrix has as many eigenvalues, counted with algebraic multiplicity, as its size. -/
@[simp]
theorem count_univ_eigenvaluePointMeasure (A : Matrix n n ℂ) :
    A.eigenvaluePointMeasure.count Set.univ = Fintype.card n := by
  classical
  rw [count_eigenvaluePointMeasure, Multiset.filter_eq_self.2 fun _ _ ↦ Set.mem_univ _,
    IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]

/-- The number of eigenvalues in `B` vanishes exactly when no point of the spectrum lies in
`B`. -/
theorem count_eigenvaluePointMeasure_eq_zero_iff (A : Matrix n n ℂ) (B : Set ℂ) :
    A.eigenvaluePointMeasure.count B = 0 ↔ Disjoint (spectrum ℂ A) B := by
  classical
  rw [count_eigenvaluePointMeasure, Nat.cast_eq_zero, Multiset.card_eq_zero,
    Multiset.filter_eq_nil, Set.disjoint_left]
  simp only [mem_roots A.charpoly_monic.ne_zero, Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- Any listing `z` of the characteristic roots with multiplicity computes the eigenvalue point
measure: it is the point measure of the tuple `z`. -/
theorem eigenvaluePointMeasure_eq_ofTuple {A : Matrix n n ℂ} {k : ℕ} {z : Fin k → ℂ}
    (h : A.charpoly.roots = Finset.univ.val.map z) :
    A.eigenvaluePointMeasure = PointMeasure.ofTuple z := by
  rw [eigenvaluePointMeasure_def, h, Multiset.map_map, PointMeasure.ofTuple_def,
    Finset.sum_eq_multiset_sum]
  simp only [Function.comp_def]

/-- The eigenvalue point measure of a diagonal matrix is the point measure of its diagonal
entries. -/
@[simp]
theorem eigenvaluePointMeasure_diagonal {k : ℕ} (d : Fin k → ℂ) :
    (diagonal d).eigenvaluePointMeasure = PointMeasure.ofTuple d :=
  eigenvaluePointMeasure_eq_ofTuple (roots_charpoly_diagonal d)

/-- Conjugating a complex square matrix by an invertible matrix does not change its eigenvalue
point measure. -/
@[simp]
theorem eigenvaluePointMeasure_units_conj (M : (Matrix n n ℂ)ˣ) (A : Matrix n n ℂ) :
    (M.val * A * M.val⁻¹).eigenvaluePointMeasure = A.eigenvaluePointMeasure := by
  rw [eigenvaluePointMeasure_def, eigenvaluePointMeasure_def, charpoly_units_conj]

/-- **Spectral mapping for eigenvalue point measures**: for a polynomial `p`, the point measure of
`p(A)` sums the Dirac masses at `p(z)` over the characteristic roots `z` of `A`, with
multiplicity. -/
theorem eigenvaluePointMeasure_aeval (A : Matrix n n ℂ) (p : ℂ[X]) :
    (aeval A p).eigenvaluePointMeasure =
      (A.charpoly.roots.map fun z ↦ PointMeasure.dirac (p.eval z)).sum := by
  have h : (aeval A p).charpoly.roots = A.charpoly.roots.map p.eval := by
    rw [charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    simpa only [Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C (A.charpoly.roots.map p.eval)
  rw [eigenvaluePointMeasure_def, h, Multiset.map_map]
  simp only [Function.comp_def]

/-- Multiplying a complex square matrix by `c ≠ 0` moves each eigenvalue `z` to `c z`. -/
theorem eigenvaluePointMeasure_smul {c : ℂ} (hc : c ≠ 0) (A : Matrix n n ℂ) :
    (c • A).eigenvaluePointMeasure =
      A.eigenvaluePointMeasure.map (Homeomorph.smulOfNeZero c hc) := by
  have hp : c • A = aeval A (C c * X) := by simp [Algebra.smul_def]
  rw [hp, eigenvaluePointMeasure_aeval, eigenvaluePointMeasure_def,
    ← PointMeasure.mapAddMonoidHom_apply, map_multiset_sum, Multiset.map_map]
  simp

/-- The eigenvalue point measure depends measurably on the matrix, for the entrywise measurable
structure. So the eigenvalues of a random complex matrix form a point process on `ℂ`. -/
@[fun_prop]
theorem measurable_eigenvaluePointMeasure :
    Measurable (eigenvaluePointMeasure : Matrix n n ℂ → PointMeasure ℂ) := by
  refine PointMeasure.measurable_iff.2 ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · -- There is only one matrix of size zero.
    exact Subsingleton.measurable
  · simp_rw [toMeasure_eigenvaluePointMeasure_eq_smul]
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hB).comp
      (measurable_subtypeVal.comp measurable_eigenvalueMeasure)).const_mul _

end Matrix
