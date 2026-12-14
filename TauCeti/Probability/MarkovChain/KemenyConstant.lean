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
  kernel and any probability measure `π`, `1` is a simple root of `P.charpoly` and
  `Z.trace = ∑ (1 - λ)⁻¹`, summed over the complex roots `λ` of `P.charpoly` with one copy of `1`
  removed.
* `ProbabilityTheory.Kernel.card_sub_one_div_two_le_trace`: **Hunter's lower bound**,
  `((Fintype.card S : ℝ) - 1) / 2 ≤ Z.trace`, with equality if and only if `κ` moves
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
  have hchar := charpoly_sub_stationaryMatrix κ π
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
probability measure `π`, `1` is a simple root of `χ_P` and the trace of the fundamental matrix
`Z = (1 - P + Π)⁻¹ - Π` equals `∑ (1 - λ)⁻¹` over the complex roots `λ` of `χ_P` with one copy
of `1` removed. -/
theorem trace_fundamentalMatrix_eq_sum_roots (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (π : Measure S) [IsProbabilityMeasure π] :
    κ.transitionMatrix.charpoly.rootMultiplicity 1 = 1 ∧
      ((κ.fundamentalMatrix π).trace : ℂ) =
        (((κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
          fun z ↦ (1 - z)⁻¹).sum := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  refine ⟨rootMultiplicity_one_charpoly_transitionMatrix κ, ?_⟩
  set P := κ.transitionMatrix
  set Q := π.stationaryMatrix
  set M := 1 - P + Q
  have hunit : IsUnit M := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  have hroots_sub :
      ((P - Q).charpoly.map (algebraMap ℝ ℂ)).roots =
        0 ::ₘ (P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1 :=
    roots_charpoly_sub_stationaryMatrix κ π
  have hroots_M :
      (M.charpoly.map (algebraMap ℝ ℂ)).roots =
        1 ::ₘ ((P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map (fun z ↦ 1 - z) := by
    have hM_eq : M = 1 - (P - Q) := by simp [M, sub_eq_add_neg, add_comm, add_left_comm]
    have hM_aeval : M.map (algebraMap ℝ ℂ) =
        aeval ((P - Q).map (algebraMap ℝ ℂ)) (1 - X : ℂ[X]) := by
      rw [hM_eq]; simp [Matrix.map_sub, Matrix.map_one]
    have hmap_eq :
        (0 ::ₘ (P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
          (fun μ : ℂ ↦ X - C (eval μ (1 - X : ℂ[X]))) =
        ((0 ::ₘ (P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
          (fun μ : ℂ ↦ 1 - μ)).map (fun a : ℂ ↦ X - C a) := by
      simp [Multiset.map_map]
    rw [← Matrix.charpoly_map, hM_aeval,
      Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
      Matrix.charpoly_map, hroots_sub, hmap_eq, Polynomial.roots_multiset_prod_X_sub_C]
    simp
  let g : Matrix.GeneralLinearGroup S ℝ := hunit.unit
  have hg : (g : Matrix S S ℝ) = M := hunit.unit_spec
  have hginv : (↑g⁻¹ : Matrix S S ℝ) = M⁻¹ :=
    (Matrix.inv_eq_left_inv (by rw [← hg]; exact Units.inv_mul g)).symm
  have htrace_inv : ((M⁻¹).trace : ℂ) =
      1 + (((P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map fun z ↦ (1 - z)⁻¹).sum := by
    have htr : ((M⁻¹).trace : ℂ) = (M⁻¹.map (algebraMap ℝ ℂ)).trace := by
      simpa using AddMonoidHom.map_trace (algebraMap ℝ ℂ) M⁻¹
    have hroots_inv : ((M⁻¹).charpoly.map (algebraMap ℝ ℂ)).roots =
        (M.charpoly.map (algebraMap ℝ ℂ)).roots.map Inv.inv := by
      rw [← hginv, ← aroots_def, Matrix.GeneralLinearGroup.aroots_charpoly_inv, aroots_def, hg]
    rw [htr, Matrix.trace_eq_sum_roots_charpoly, Matrix.charpoly_map, hroots_inv, hroots_M]
    simp [Multiset.map_map]
  rw [fundamentalMatrix_def, Matrix.trace_sub, Complex.ofReal_sub, htrace_inv,
    π.trace_stationaryMatrix]
  simp

/-- **Hunter's lower bound on Kemeny's constant.** For an irreducible Markov kernel `κ` on a finite
state space `S` and any probability measure `π`, `((Fintype.card S : ℝ) - 1) / 2 ≤ Z.trace`, with
equality if and only if `κ` moves deterministically by a permutation of `S`. -/
theorem card_sub_one_div_two_le_trace (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (π : Measure S) [IsProbabilityMeasure π] :
    ((Fintype.card S : ℝ) - 1) / 2 ≤ (κ.fundamentalMatrix π).trace ∧
      (((Fintype.card S : ℝ) - 1) / 2 = (κ.fundamentalMatrix π).trace ↔
        ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  obtain ⟨_, htrace⟩ := trace_fundamentalMatrix_eq_sum_roots κ π
  set P := κ.transitionMatrix
  set R := (P.charpoly.map (algebraMap ℝ ℂ)).roots
  set R' := R.erase 1
  have h1_count : R.count 1 = 1 := count_one_roots_charpoly_transitionMatrix κ
  have h1_mem : (1 : ℂ) ∈ R := Multiset.count_pos.mp (by omega)
  have h1_notMem : (1 : ℂ) ∉ R' := fun h ↦ by
    have hc1 : R'.count 1 = R.count 1 - 1 := Multiset.count_erase_self 1 R
    have hc2 := Multiset.count_pos.mpr h; omega
  have hre (z : ℂ) (hz : z ∈ R') := Complex.one_half_le_re_inv_one_sub
    (Matrix.norm_le_one_of_mem_roots_charpoly_of_mem_rowStochastic
      κ.transitionMatrix_mem_rowStochastic (Multiset.mem_of_mem_erase hz))
    (fun h ↦ h1_notMem (h ▸ hz))
  have htrace_re : (κ.fundamentalMatrix π).trace = (R'.map fun z ↦ ((1 - z)⁻¹).re).sum := by
    have hre_sum (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum := by
      simpa using AddMonoidHom.map_multiset_sum Complex.reAddGroupHom s
    rw [← Complex.ofReal_re (κ.fundamentalMatrix π).trace, htrace, hre_sum, Multiset.map_map]
    simp
  have hcard_cast : ((Fintype.card S : ℝ) - 1) / 2 = (R'.map fun _ ↦ (1 / 2 : ℝ)).sum := by
    have hcardR : R.card = Fintype.card S := by
      rw [IsAlgClosed.card_roots_eq_natDegree (p := P.charpoly.map (algebraMap ℝ ℂ)),
        (Matrix.charpoly_monic P).natDegree_map, Matrix.charpoly_natDegree_eq_dim]
    simp [R', Multiset.card_erase_of_mem h1_mem, hcardR, Nat.cast_sub Fintype.card_pos]
    ring
  refine ⟨by rw [hcard_cast, htrace_re]; exact Multiset.sum_map_le_sum_map _ _ (hre · · |>.1), ?_⟩
  rw [hcard_cast, htrace_re, ← abs_det_transitionMatrix_eq_one_iff,
    Matrix.abs_det_eq_one_iff_forall_norm_eq_one κ.transitionMatrix_mem_rowStochastic,
    Multiset.sum_map_eq_iff_of_le (fun z hz ↦ (hre z hz).1)]
  refine ⟨fun heq z hz ↦ ?_, fun hall z hz ↦
    (hre z hz).2.mpr (hall z (Multiset.mem_of_mem_erase hz))⟩
  by_cases hz1 : z = 1
  · simp [hz1]
  · exact (hre z ((Multiset.mem_erase_of_ne hz1).mpr hz)).2.mp
      (heq z ((Multiset.mem_erase_of_ne hz1).mpr hz))

end ProbabilityTheory.Kernel
