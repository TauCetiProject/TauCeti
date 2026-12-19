/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Spectral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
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

end ProbabilityTheory.Kernel
