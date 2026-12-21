/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Probability.MarkovChain.FundamentalMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Probability.Kernel.Matrix.Spectral

/-!
# Kemeny's constant and the eigenvalues of the transition matrix

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, and let `π` be a
probability measure with stationary matrix `Π`. The trace of the fundamental matrix
`Z = (1 - P + Π)⁻¹ - Π` is *Kemeny's constant*: for an irreducible chain and its stationary law it
is the mean time `∑ y, π(y) E_x τ_y` to hit a target drawn from `π`, whatever the starting state
`x` (`ProbabilityTheory.Kernel.sum_mul_meanHittingTime_eq_trace`).

This file expresses that trace through the spectrum of `P`. Brauer's identity
`(X - 1) χ_{P - Π} = X χ_P`, proved in `TauCeti.Probability.Kernel.Matrix.Spectral`
(`ProbabilityTheory.Kernel.charpoly_transitionMatrix_sub_stationaryMatrix`), says that the
characteristic roots of `P - Π` are `0` and the characteristic roots of `P` with one copy of `1`
removed (`ProbabilityTheory.Kernel.aroots_charpoly_transitionMatrix_sub_stationaryMatrix`). Since
`1 - P + Π = 1 - (P - Π)`, the matrix `1 - P + Π` is invertible exactly when `1` is a simple root
of `χ_P`, whatever the probability `π`
(`ProbabilityTheory.Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff`); this is the
case for an irreducible chain.
The characteristic roots of `(1 - P + Π)⁻¹` are then `1` and the numbers `(1 - λ)⁻¹`, so

  `trace Z = ∑ (1 - λ)⁻¹`,

the sum running over the complex characteristic roots `λ` of `P`, counted with multiplicity, with
one copy of `1` removed. No reversibility or aperiodicity is needed, and the trace does not depend
on `π`.

## Main declarations

* `ProbabilityTheory.Kernel.rootMultiplicity_one_charpoly_transitionMatrix`: for an irreducible
  chain, `1` is a simple root of `χ_P`.
* `ProbabilityTheory.Kernel.trace_fundamentalMatrix_eq_sum_roots_of_isUnit` and
  `ProbabilityTheory.Kernel.trace_fundamentalMatrix_eq_sum_roots`: the eigenvalue formula
  `trace Z = ∑ (1 - λ)⁻¹` for Kemeny's constant.

## References

* J. J. Hunter, *The role of Kemeny's constant in properties of Markov chains*, Comm. Statist.
  Theory Methods 43 (2014), 1309–1321 (arXiv:1208.4716), equation (9), where the formula is
  written for `trace (1 - P + Π)⁻¹ = 1 + trace Z` and attributed to Levene and Loizou, to Hunter
  (2006) and to Doyle.
* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, Chapter IV.
-/

public section

noncomputable section

open MeasureTheory Polynomial

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- **The eigenvalue `1` is simple.** For an irreducible Markov kernel on a nonempty finite state
space, `1` is a root of multiplicity exactly `1` of the characteristic polynomial of the transition
matrix. The chain may be periodic. -/
theorem rootMultiplicity_one_charpoly_transitionMatrix [IsIrreducible Measure.count κ]
    [Nonempty S] :
    rootMultiplicity 1 κ.transitionMatrix.charpoly = 1 :=
  (isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff
    (π := Measure.dirac (Classical.arbitrary S))).1
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix _)

/-- **The eigenvalue formula for Kemeny's constant.** If `1 - P + Π` is invertible, the trace of
the fundamental matrix `Z = (1 - P + Π)⁻¹ - Π` is `∑ (1 - λ)⁻¹`, the sum running over the complex
characteristic roots `λ` of `P`, counted with multiplicity, with one copy of `1` removed. -/
theorem trace_fundamentalMatrix_eq_sum_roots_of_isUnit
    (h : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    ((κ.fundamentalMatrix π).trace : ℂ) =
      (((κ.transitionMatrix.charpoly.aroots ℂ).erase 1).map fun z ↦ (1 - z)⁻¹).sum := by
  set M := 1 - κ.transitionMatrix + π.stationaryMatrix with hM
  set B := κ.transitionMatrix - π.stationaryMatrix with hB
  -- Over `ℂ`, `1 - P + Π = 1 - (P - Π)`, so its characteristic roots are the `1 - μ` for the
  -- characteristic roots `μ` of `P - Π`.
  have hMroots : M.charpoly.aroots ℂ = (B.charpoly.aroots ℂ).map (1 - ·) := by
    have hMB : aeval (Matrix.toLinAlgEquiv' B) (1 - X : ℝ[X]) = Matrix.toLinAlgEquiv' M := by
      rw [map_sub, map_one, aeval_X, ← map_one Matrix.toLinAlgEquiv', ← map_sub, hM, hB, sub_add]
    have h := LinearMap.aroots_charpoly_aeval (S := ℂ) (Matrix.toLinAlgEquiv' B)
      (IsAlgClosed.splits _) (1 - X)
    have hlin (A : Matrix S S ℝ) : Matrix.toLinAlgEquiv' A = A.mulVecLin :=
      LinearMap.ext fun _ ↦ Matrix.toLinAlgEquiv'_apply A _
    rw [hMB, hlin, hlin, Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin] at h
    simpa using h
  -- The characteristic roots of `(1 - P + Π)⁻¹` are the inverses of those of `1 - P + Π`.
  have htr : (M⁻¹.trace : ℂ) = ((M.charpoly.aroots ℂ).map (·⁻¹)).sum := by
    have hinv := Matrix.GeneralLinearGroup.aroots_charpoly_inv (Ω := ℂ) h.unit
    rw [Matrix.coe_units_inv, h.unit_spec] at hinv
    rw [← hinv, ← Matrix.roots_charpoly_map_eq_aroots, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [Matrix.trace]
  have hPi : π.stationaryMatrix.trace = 1 := by
    simp [Matrix.trace, Measure.stationaryMatrix_apply]
  rw [fundamentalMatrix_def, ← hM, Matrix.trace_sub, hPi, Complex.ofReal_sub, htr, hMroots,
    aroots_charpoly_transitionMatrix_sub_stationaryMatrix]
  simp [Multiset.map_map]

/-- **The eigenvalue formula for Kemeny's constant.** For an irreducible Markov kernel and any
probability measure `π`, invariant or not, the trace of the fundamental matrix
`Z = (1 - P + Π)⁻¹ - Π` is `∑ (1 - λ)⁻¹`, the sum running over the complex characteristic roots
`λ` of `P`, counted with multiplicity, with one copy of the simple root `1` removed. The chain may
be periodic and need not be reversible. -/
theorem trace_fundamentalMatrix_eq_sum_roots [IsIrreducible Measure.count κ] :
    ((κ.fundamentalMatrix π).trace : ℂ) =
      (((κ.transitionMatrix.charpoly.aroots ℂ).erase 1).map fun z ↦ (1 - z)⁻¹).sum :=
  trace_fundamentalMatrix_eq_sum_roots_of_isUnit
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

end ProbabilityTheory.Kernel
