/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.Kernel.Matrix.Spectral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Data.Multiset.Sort
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.MeasureTheory.Measure.Real

/-!
# The real eigenvalues of a transition matrix

For a kernel `κ` on a finite state space with real transition matrix `P x y = κ x {y}`,
`Kernel.transitionEigenvalues κ` is the list of the real roots of the characteristic polynomial
of `P`, with multiplicity, sorted in decreasing order. Its entries are the real points of the
spectrum of `P` (`Kernel.mem_transitionEigenvalues`), and it has at most as many entries as
there are states.

A transition matrix need not have a real spectrum, and then some roots are missing from the
list. When `κ` is reversible for a finite measure `π` that charges every state, the transition
matrix is conjugate to the symmetric matrix `A x y = √(π {x}) · P x y / √(π {y})`
(`Kernel.symmetrizedTransitionMatrix`), so its spectrum is real: the list is then exactly the
decreasing enumeration `Matrix.IsHermitian.eigenvalues₀` of the eigenvalues of `A`
(`Kernel.IsReversible.transitionEigenvalues_eq_ofFn`), and it has one entry per state
(`Kernel.IsReversible.length_transitionEigenvalues`). This lets the min–max theorem of
Courant and Fischer for `A` describe each eigenvalue of `P` in turn, as in the comparison of
the eigenvalues of two chains through their Dirichlet forms.

The lazy chain `(I + P) / 2` has the eigenvalues `(1 + λ) / 2`, in the same order
(`Kernel.transitionEigenvalues_lazyKernel`), so laziness halves every `1 - λ`. The list is
computed for the identity kernel (every eigenvalue is `1`, `Kernel.transitionEigenvalues_id`),
for the zero kernel (every eigenvalue is `0`, `Kernel.transitionEigenvalues_zero`), and for every
Markov kernel on two states, whose eigenvalues are `1` and `1 - κ(false, true) - κ(true, false)`
(`Kernel.transitionEigenvalues_bool`).

## References

* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, 2002,
  Chapter 3, Section 4 (the spectral representation of a reversible chain).
-/

public section

noncomputable section

open MeasureTheory Polynomial

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]

/-- The real eigenvalues of the transition matrix of `κ`: the roots in `ℝ` of its characteristic
polynomial, with multiplicity, sorted in decreasing order. Non-real roots are not listed, so the
list has fewer entries than there are states when the spectrum is not real. -/
def transitionEigenvalues (κ : Kernel S S) : List ℝ :=
  κ.transitionMatrix.charpoly.roots.sort (· ≥ ·)

/-- The eigenvalues are the decreasingly sorted real roots of the characteristic polynomial. -/
theorem transitionEigenvalues_def (κ : Kernel S S) :
    κ.transitionEigenvalues = κ.transitionMatrix.charpoly.roots.sort (· ≥ ·) := (rfl)

/-- As a multiset, the list of eigenvalues is the multiset of real roots of the characteristic
polynomial. -/
@[simp]
theorem coe_transitionEigenvalues (κ : Kernel S S) :
    (κ.transitionEigenvalues : Multiset ℝ) = κ.transitionMatrix.charpoly.roots :=
  Multiset.sort_eq _ _

/-- The eigenvalues are listed in decreasing order. -/
theorem pairwise_transitionEigenvalues (κ : Kernel S S) :
    κ.transitionEigenvalues.Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- The entries of the list are the real eigenvalues of the transition matrix. -/
@[simp]
theorem mem_transitionEigenvalues {κ : Kernel S S} {μ : ℝ} :
    μ ∈ κ.transitionEigenvalues ↔ μ ∈ spectrum ℝ κ.transitionMatrix := by
  rw [transitionEigenvalues_def, Multiset.mem_sort,
    mem_roots (Matrix.charpoly_monic _).ne_zero, Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- The list has at most one entry per state. -/
theorem length_transitionEigenvalues_le (κ : Kernel S S) :
    κ.transitionEigenvalues.length ≤ Fintype.card S := by
  rw [transitionEigenvalues_def, Multiset.length_sort,
    ← Matrix.charpoly_natDegree_eq_dim (R := ℝ) κ.transitionMatrix]
  exact card_roots' _

/-- Every eigenvalue of the zero kernel is `0`, with multiplicity the number of states. -/
@[simp]
theorem transitionEigenvalues_zero :
    (0 : Kernel S S).transitionEigenvalues = List.replicate (Fintype.card S) 0 := by
  rw [transitionEigenvalues_def, transitionMatrix_zero, Matrix.charpoly_zero, roots_X_pow,
    Multiset.nsmul_singleton, Multiset.sort_replicate]

/-- Every eigenvalue of the identity kernel is `1`, with multiplicity the number of states. -/
@[simp]
theorem transitionEigenvalues_id [MeasurableSingletonClass S] :
    (Kernel.id : Kernel S S).transitionEigenvalues = List.replicate (Fintype.card S) 1 := by
  rw [transitionEigenvalues_def, transitionMatrix_id, Matrix.charpoly_one, ← C_1, roots_pow,
    roots_X_sub_C, Multiset.nsmul_singleton, Multiset.sort_replicate]

/-- The eigenvalues of the lazy chain `(I + P) / 2` are the `(1 + λ) / 2`, for the eigenvalues
`λ` of `P` in the same order. -/
@[simp]
theorem transitionEigenvalues_lazyKernel [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsFiniteKernel κ] :
    (lazyKernel κ).transitionEigenvalues = κ.transitionEigenvalues.map fun x => (1 + x) / 2 := by
  set p := κ.transitionMatrix.charpoly
  -- The characteristic polynomial of `2⁻¹ • (1 + P)`, at `2⁻¹ X`, is `2⁻ⁿ p(X - 1)`.
  have hcomp : (lazyKernel κ).transitionMatrix.charpoly.comp (C 2⁻¹ * X + C 0) =
      C ((2⁻¹ : ℝ) ^ Fintype.card S) * p.comp (C 1 * X + C (-1)) := by
    rw [transitionMatrix_lazyKernel, C_0, add_zero, Matrix.charpoly_smul_comp_C_mul_X,
      show 1 + κ.transitionMatrix = κ.transitionMatrix - Matrix.scalar S (-1 : ℝ) by
        rw [map_neg, sub_neg_eq_add, add_comm, Matrix.scalar_apply, Matrix.diagonal_one],
      Matrix.charpoly_sub_scalar, C_1, one_mul]
  have hroots : (lazyKernel κ).transitionMatrix.charpoly.roots =
      p.roots.map fun x => (1 + x) / 2 := by
    rw [← map_roots_comp_C_mul_X_add_C _ (2⁻¹ : ℝ) 0 (by simp), hcomp,
      roots_C_mul _ (pow_ne_zero _ (by norm_num)),
      roots_comp_C_mul_X_add_C _ _ _ isUnit_one, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply, Ring.inverse_one, one_mul, sub_neg_eq_add, add_zero]
    ring
  rw [transitionEigenvalues_def, hroots, transitionEigenvalues_def,
    Multiset.map_sort (fun x : ℝ => (1 + x) / 2) p.roots (· ≥ ·) (· ≥ ·) fun x _ y _ => ?_]
  constructor <;> intro h <;> linarith

variable [MeasurableSingletonClass S] {κ : Kernel S S} {π : Measure S} [IsFiniteMeasure π]

/-- For a kernel reversible for a finite measure `π` that charges every state, the eigenvalues of
the transition matrix are those of the symmetrized transition matrix, in decreasing order. -/
theorem IsReversible.transitionEigenvalues_eq_ofFn (hrev : κ.IsReversible π)
    (hpos : ∀ x, 0 < π {x}) :
    κ.transitionEigenvalues =
      List.ofFn hrev.isHermitian_symmetrizedTransitionMatrix.eigenvalues₀ := by
  rw [← hrev.isHermitian_symmetrizedTransitionMatrix.sort_roots_charpoly_eq_eigenvalues₀,
    charpoly_symmetrizedTransitionMatrix κ fun x => (measureReal_pos_iff).2 (hpos x),
    transitionEigenvalues_def]
  simp

/-- For a kernel reversible for a finite measure `π` that charges every state, the transition
matrix has a real spectrum, so the list of its eigenvalues has one entry per state. -/
theorem IsReversible.length_transitionEigenvalues (hrev : κ.IsReversible π)
    (hpos : ∀ x, 0 < π {x}) :
    κ.transitionEigenvalues.length = Fintype.card S := by
  rw [hrev.transitionEigenvalues_eq_ofFn hpos, List.length_ofFn]

/-- The characteristic polynomial of the transition matrix of a Markov kernel on two states is
`(X - 1) (X - (1 - κ(false, true) - κ(true, false)))`. -/
theorem charpoly_transitionMatrix_bool (κ : Kernel Bool Bool) [IsMarkovKernel κ] :
    κ.transitionMatrix.charpoly =
      (X - C 1) * (X - C (1 - (κ false).real {true} - (κ true).real {false})) := by
  have hf := κ.sum_transitionMatrix_apply false
  have ht := κ.sum_transitionMatrix_apply true
  simp only [Fintype.sum_bool, transitionMatrix_apply] at hf ht
  -- The two values of `finTwoEquiv`, the only facts about it that the proof uses.
  have h0 : finTwoEquiv 0 = false := by decide
  have h1 : finTwoEquiv 1 = true := by decide
  rw [← Matrix.charpoly_reindex finTwoEquiv.symm, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, h0, h1,
    transitionMatrix_apply, map_add, map_sub, map_mul]
  rw [show (κ false).real {false} = 1 - (κ false).real {true} by linarith,
    show (κ true).real {true} = 1 - (κ true).real {false} by linarith]
  simp only [C_sub, C_1]
  ring

/-- A Markov kernel on two states has the eigenvalues `1` and
`1 - κ(false, true) - κ(true, false)`, in this order. The second lies in `[-1, 1]`; it is `1` for
the identity kernel and `-1` for the kernel that always switches. -/
theorem transitionEigenvalues_bool (κ : Kernel Bool Bool) [IsMarkovKernel κ] :
    κ.transitionEigenvalues = [1, 1 - (κ false).real {true} - (κ true).real {false}] := by
  have hle : 1 - (κ false).real {true} - (κ true).real {false} ≤ 1 := by
    linarith [measureReal_nonneg (μ := κ false) (s := {true}),
      measureReal_nonneg (μ := κ true) (s := {false})]
  rw [transitionEigenvalues_def, charpoly_transitionMatrix_bool,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C,
    Multiset.singleton_add, Multiset.sort_cons _ _ _ (by simpa using hle), Multiset.sort_singleton]

end ProbabilityTheory.Kernel
