/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Algebra.Order.BigOperators.Group.Multiset
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.Stochastic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Probability.Kernel.Matrix.Charpoly
import TauCeti.Probability.Kernel.Matrix.Determinant

/-!
# Kemeny's constant and the spectrum of a finite Markov chain

For an irreducible Markov kernel `κ` on a finite state space `S` with transition matrix `P`, and
any probability measure `π` on `S` (not necessarily stationary) with stationary matrix `Π`, the
fundamental matrix is `Z = (1 - P + Π)⁻¹ - Π`. Its trace `Z.trace` is Kemeny's constant, which for
the stationary law equals the mean hitting time of a `π`-random target state and does not depend
on `π`.

This file establishes the spectral characterization of `Z.trace` and Hunter's lower bound:

* `ProbabilityTheory.Kernel.rootMultiplicity_one_charpoly_transitionMatrix`: for an irreducible
  Markov kernel on a nonempty finite state space, `1` is a simple root of `P.charpoly`.
* `ProbabilityTheory.Kernel.trace_fundamentalMatrix_eq_sum_roots`: for an irreducible Markov
  kernel and any probability measure `π`, `Z.trace = ∑ (1 - λ)⁻¹`, summed over the complex roots
  `λ` of `P.charpoly` with one copy of `1` removed.
* `ProbabilityTheory.Kernel.card_sub_one_div_two_le_trace_fundamentalMatrix` and
  `ProbabilityTheory.Kernel.card_sub_one_div_two_eq_trace_fundamentalMatrix_iff`: **Hunter's lower
  bound**, `((Fintype.card S : ℝ) - 1) / 2 ≤ Z.trace`, with equality if and only if `κ` moves
  deterministically by a permutation of `S`.

## References

* J. J. Hunter, *The role of Kemeny's constant in properties of Markov chains*,
  Comm. Statist. Theory Methods 43 (2014), 1309–1321 (arXiv:1208.4716): equation (9), p. 5;
  lower bound, pp. 5–6; minimal value, p. 9.
* D. Bini, J. J. Hunter, G. Latouche, B. Meini, and P. Taylor,
  *Why is Kemeny's constant a constant?*, arXiv:1711.03313v2, Remark 4.2, p. 7.
* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For an irreducible Markov kernel on a nonempty finite state space, `1` is a simple root of
the characteristic polynomial of its transition matrix. -/
theorem rootMultiplicity_one_charpoly_transitionMatrix [Nonempty S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    κ.transitionMatrix.charpoly.rootMultiplicity 1 = 1 := by
  let π : Measure S := Measure.dirac (Classical.arbitrary S)
  have hchar := charpoly_transitionMatrix_sub_stationaryMatrix κ π
  have hdet : (1 - κ.transitionMatrix + π.stationaryMatrix).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π)).ne_zero
  have heval : (κ.transitionMatrix - π.stationaryMatrix).charpoly.eval 1 ≠ 0 := by
    have heq : Matrix.scalar S (1 : ℝ) - (κ.transitionMatrix - π.stationaryMatrix) =
        1 - κ.transitionMatrix + π.stationaryMatrix := by
      simp [sub_eq_add_neg, add_comm, add_left_comm]
    rw [Matrix.eval_charpoly, heq]
    exact hdet
  have hne₁ : ((X - 1 : ℝ[X]) * (κ.transitionMatrix - π.stationaryMatrix).charpoly) ≠ 0 :=
    mul_ne_zero (monic_X_sub_C (1 : ℝ)).ne_zero (Matrix.charpoly_monic _).ne_zero
  have hne₂ : (X : ℝ[X]) * κ.transitionMatrix.charpoly ≠ 0 :=
    mul_ne_zero X_ne_zero (Matrix.charpoly_monic _).ne_zero
  have hrm := congrArg (rootMultiplicity (1 : ℝ)) hchar
  rw [rootMultiplicity_mul hne₁, rootMultiplicity_mul hne₂,
    rootMultiplicity_eq_zero heval,
    rootMultiplicity_eq_zero (by simp : (X : ℝ[X]).eval 1 ≠ 0)] at hrm
  have h1 : (X - 1 : ℝ[X]).rootMultiplicity 1 = 1 := by
    rw [← map_one C, rootMultiplicity_X_sub_C_self]
  omega

/-- For an irreducible Markov kernel on a nonempty finite state space, `1` has multiplicity `1`
in the multiset of complex roots of `χ_P`. -/
theorem count_one_roots_charpoly_transitionMatrix [Nonempty S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    ((κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots).count 1 = 1 := by
  rw [Polynomial.count_roots, ← map_one (algebraMap ℝ ℂ),
    ← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective]
  exact rootMultiplicity_one_charpoly_transitionMatrix κ

/-- **Eigenvalue formula for Kemeny's constant.** For an irreducible Markov kernel `κ` and any
probability measure `π`, the trace of the fundamental matrix `Z = (1 - P + Π)⁻¹ - Π` equals
`∑ (1 - λ)⁻¹` over the complex roots `λ` of `χ_P` with one copy of `1` removed. -/
theorem trace_fundamentalMatrix_eq_sum_roots (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (π : Measure S) [IsProbabilityMeasure π] :
    ((κ.fundamentalMatrix π).trace : ℂ) =
      (((κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
        fun z ↦ (1 - z)⁻¹).sum := by
  set P := κ.transitionMatrix
  set Q := π.stationaryMatrix
  set M := 1 - P + Q
  have hunit : IsUnit M := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  have hroots_sub :
      ((P - Q).charpoly.map (algebraMap ℝ ℂ)).roots =
        0 ::ₘ (P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1 :=
    roots_charpoly_transitionMatrix_sub_stationaryMatrix κ π
  have hroots_M :
      (M.charpoly.map (algebraMap ℝ ℂ)).roots =
        1 ::ₘ ((P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map (fun z ↦ 1 - z) := by
    have hM_eq : M.map (algebraMap ℝ ℂ) = 1 - (P - Q).map (algebraMap ℝ ℂ) := by
      have : M = 1 - (P - Q) := by simp [M, sub_eq_add_neg, add_comm, add_left_comm]
      rw [this]
      simp [Matrix.map_sub, Matrix.map_one]
    rw [← Matrix.charpoly_map, hM_eq,
      Matrix.roots_charpoly_one_sub_of_splits (IsAlgClosed.splits _),
      Matrix.charpoly_map, hroots_sub]
    simp
  have htrace_inv : ((M⁻¹).trace : ℂ) =
      1 + (((P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map fun z ↦ (1 - z)⁻¹).sum := by
    have htr : ((M⁻¹).trace : ℂ) = (M⁻¹.map (algebraMap ℝ ℂ)).trace := by
      simpa using AddMonoidHom.map_trace (algebraMap ℝ ℂ) M⁻¹
    have hroots_inv : ((M⁻¹).charpoly.map (algebraMap ℝ ℂ)).roots =
        (M.charpoly.map (algebraMap ℝ ℂ)).roots.map Inv.inv := by
      simpa only [aroots_def] using Matrix.aroots_charpoly_nonsing_inv_of_isUnit (Ω := ℂ) hunit
    rw [htr, Matrix.trace_eq_sum_roots_charpoly, Matrix.charpoly_map, hroots_inv, hroots_M]
    simp [Multiset.map_map]
  rw [fundamentalMatrix_def, Matrix.trace_sub, Complex.ofReal_sub, htrace_inv,
    π.trace_stationaryMatrix]
  simp

private lemma one_notMem_erase_roots_charpoly_transitionMatrix [Nonempty S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    (1 : ℂ) ∉ (κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1 := fun h ↦ by
  have h1 : ((κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots).count 1 = 1 :=
    count_one_roots_charpoly_transitionMatrix κ
  have hc1 := Multiset.count_erase_self (1 : ℂ)
    (κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots
  have hc2 := Multiset.count_pos.mpr h
  omega

private lemma trace_fundamentalMatrix_eq_sum_re_roots (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (π : Measure S) [IsProbabilityMeasure π] :
    (κ.fundamentalMatrix π).trace =
      (((κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
        fun z ↦ ((1 - z)⁻¹).re).sum := by
  have hre_sum (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum := by
    simpa using AddMonoidHom.map_multiset_sum Complex.reAddGroupHom s
  rw [← Complex.ofReal_re (κ.fundamentalMatrix π).trace,
    trace_fundamentalMatrix_eq_sum_roots κ π, hre_sum, Multiset.map_map]
  simp

private lemma card_sub_one_div_two_eq_sum_one_half [Nonempty S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    ((Fintype.card S : ℝ) - 1) / 2 =
      (((κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
        fun _ ↦ (1 / 2 : ℝ)).sum := by
  set R := (κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots
  have h1_mem : (1 : ℂ) ∈ R :=
    Multiset.count_pos.mp (by rw [count_one_roots_charpoly_transitionMatrix κ]; omega)
  have hcardR : R.card = Fintype.card S := by
    rw [IsAlgClosed.card_roots_eq_natDegree
        (p := κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)),
      (Matrix.charpoly_monic _).natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
    Multiset.card_erase_of_mem h1_mem, hcardR, Nat.pred_eq_sub_one,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  ring

private lemma one_half_le_re_inv_one_sub_of_mem_erase_roots [Nonempty S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {z : ℂ}
    (hz : z ∈ (κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1) :
    (1 / 2 : ℝ) ≤ ((1 - z)⁻¹).re :=
  Complex.one_half_le_re_inv_one_sub
    (Matrix.norm_le_one_of_mem_roots_charpoly_of_mem_rowStochastic
      κ.transitionMatrix_mem_rowStochastic (Multiset.mem_of_mem_erase hz))
    (ne_of_mem_of_not_mem hz (one_notMem_erase_roots_charpoly_transitionMatrix κ))

/-- **Hunter's lower bound on Kemeny's constant.** For an irreducible Markov kernel `κ` on a finite
state space `S` and any probability measure `π`, `((Fintype.card S : ℝ) - 1) / 2 ≤ Z.trace`. -/
theorem card_sub_one_div_two_le_trace_fundamentalMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (π : Measure S) [IsProbabilityMeasure π] :
    ((Fintype.card S : ℝ) - 1) / 2 ≤ (κ.fundamentalMatrix π).trace := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  rw [card_sub_one_div_two_eq_sum_one_half κ, trace_fundamentalMatrix_eq_sum_re_roots κ π]
  exact Multiset.sum_map_le_sum_map _ _ fun _ hz ↦
    one_half_le_re_inv_one_sub_of_mem_erase_roots κ hz

/-- **Equality case of Hunter's lower bound.** For an irreducible Markov kernel `κ` on a finite
state space `S` and any probability measure `π`, `((Fintype.card S : ℝ) - 1) / 2 = Z.trace` if and
only if `κ` moves deterministically by a permutation of `S`. -/
theorem card_sub_one_div_two_eq_trace_fundamentalMatrix_iff (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (π : Measure S) [IsProbabilityMeasure π] :
    ((Fintype.card S : ℝ) - 1) / 2 = (κ.fundamentalMatrix π).trace ↔
      ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1 := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  have h1_notMem := one_notMem_erase_roots_charpoly_transitionMatrix κ
  rw [card_sub_one_div_two_eq_sum_one_half κ, trace_fundamentalMatrix_eq_sum_re_roots κ π,
    ← abs_det_transitionMatrix_eq_one_iff,
    Matrix.abs_det_eq_one_iff_forall_mem_roots_charpoly_norm_eq_one_of_mem_rowStochastic
      κ.transitionMatrix_mem_rowStochastic,
    Multiset.sum_map_eq_iff_of_le fun _ hz ↦ one_half_le_re_inv_one_sub_of_mem_erase_roots κ hz]
  refine ⟨fun heq z hz ↦ ?_, fun hall z hz ↦
    ((Complex.re_inv_one_sub_eq_one_half_iff (ne_of_mem_of_not_mem hz h1_notMem)).mpr
      (hall z (Multiset.mem_of_mem_erase hz))).symm⟩
  by_cases hz1 : z = 1
  · simp [hz1]
  · exact (Complex.re_inv_one_sub_eq_one_half_iff hz1).mp
      (heq z ((Multiset.mem_erase_of_ne hz1).mpr hz)).symm

end ProbabilityTheory.Kernel
