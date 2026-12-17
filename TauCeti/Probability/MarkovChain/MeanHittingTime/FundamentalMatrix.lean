/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# Mean hitting times through the fundamental matrix

Let `κ` be an irreducible Markov kernel on a finite state space with stationary law `π`, transition
matrix `P`, and fundamental matrix `Z = (1 - P + Π)⁻¹ - Π`
(`ProbabilityTheory.Kernel.fundamentalMatrix`). This file expresses the mean hitting times
`E_x τ_y` of single states through `Z`, and derives the classical identities for hitting times from
stationarity, the target time, and reversible chains.

*The mean hitting time formula.* For all states `x` and `y`,
`π(y) E_x τ_y = Z(y, y) - Z(x, y)`. The chain may be periodic. Indeed, the column `y` of the
identity `(1 - P) Z = 1 - Π` says that `g(x) = (Z(y, y) - Z(x, y)) / π(y)` satisfies
`g(x) = 1 + Σ_z P(x, z) g(z)` for every `x ≠ y`, and `g(y) = 0`. Since `y` is reachable from every
state, the mean hitting times are the unique real solution of these first-step equations
(`ProbabilityTheory.Kernel.eq_toReal_meanHittingTime_iff`), so `g(x) = E_x τ_y`.

*Consequences.* Averaging over a stationary start and using `π Z = 0` gives
`π(x) E_π τ_x = Z(x, x)`. Averaging over a stationary target and using that the rows of `Z` sum to
`0` gives the *random target lemma*: the target time `Σ_y π(y) E_x τ_y` equals `trace Z` for every
starting state `x`, hence also from a stationary start. For a reversible chain,
`π(x) Z(x, y) = π(y) Z(y, x)`
(`ProbabilityTheory.Kernel.IsReversible.measureReal_mul_fundamentalMatrix`) makes the
off-diagonal terms of the mean hitting times cancel around every triangle of states, which is
the *cycle identity* of Coppersmith, Tetali and Winkler.

## Main results

* `ProbabilityTheory.Kernel.meanHittingTime_dirac_eq`: `E_x τ_y = (Z(y, y) - Z(x, y)) / π(y)`, a
  finite number; `ProbabilityTheory.Kernel.toReal_meanHittingTime_dirac_eq` is its real form.
* `ProbabilityTheory.Kernel.meanHittingTime_stationary_eq`: `E_π τ_x = Z(x, x) / π(x)`;
  `ProbabilityTheory.Kernel.toReal_meanHittingTime_stationary_eq` is its real form.
* `ProbabilityTheory.Kernel.sum_mul_meanHittingTime_eq_trace`: the random target lemma
  `Σ_y π(y) E_x τ_y = trace Z`, and
  `ProbabilityTheory.Kernel.sum_mul_meanHittingTime_stationary_eq_trace`: the same target time from
  a stationary start.
* `ProbabilityTheory.Kernel.meanHittingTime_cycle`: for a reversible chain,
  `E_a τ_b + E_b τ_c + E_c τ_a = E_a τ_c + E_c τ_b + E_b τ_a`.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  Section 2.2.2, Lemmas 2.11 and 2.12 and Corollaries 2.13 and 2.14.
* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Lemma 10.1 and (10.5) (the random target lemma) and Lemma 10.12
  (the cycle identity, due to Coppersmith, Tetali and Winkler).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
  {π : Measure S} [IsProbabilityMeasure π]

/-- On an irreducible finite chain every mean hitting time of a single state is finite. -/
theorem meanHittingTime_dirac_singleton_ne_top [Finite S] (x y : S) :
    κ.meanHittingTime (Measure.dirac x) {y} ≠ ⊤ :=
  meanHittingTime_dirac_ne_top (fun z => exists_pos_pow_apply_singleton z y) x

section Fintype

variable [Fintype S] [DecidableEq S]

/-- **The mean hitting time formula**, real form. For an irreducible chain on a finite state space
with stationary law `π`, `E_x τ_y = (Z(y, y) - Z(x, y)) / π(y)`, read in `ℝ`, where `Z` is the
fundamental matrix. The chain may be periodic. -/
theorem toReal_meanHittingTime_dirac_eq (hπ : κ.Invariant π) (x y : S) :
    (κ.meanHittingTime (Measure.dirac x) {y}).toReal =
      (κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y) / π.real {y} := by
  have hy : π.real {y} ≠ 0 := (hπ.measureReal_singleton_pos y).ne'
  have hA := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  -- Off `y`, the column `y` of `(1 - P) Z = 1 - Π` reads `Z(z, y) - (P Z)(z, y) = -π(y)`.
  have hcol (z : S) (hz : z ≠ y) : ∑ w, (κ z).real {w} * κ.fundamentalMatrix π w y =
      κ.fundamentalMatrix π z y + π.real {y} := by
    have h := congrFun (congrFun (one_sub_transitionMatrix_mul_fundamentalMatrix hπ hA) z) y
    simp only [Matrix.sub_apply, Matrix.mul_apply, transitionMatrix_apply, sub_mul,
      Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, hz, ↓reduceIte, Measure.stationaryMatrix_apply] at h
    linarith
  have key := (eq_toReal_meanHittingTime_iff (κ := κ) (A := {y})
    (fun z => exists_pos_pow_apply_singleton z y)
    (h := fun z => (κ.fundamentalMatrix π y y - κ.fundamentalMatrix π z y) / π.real {y})).2
      ⟨fun a ha => ?_, fun z hz => ?_⟩
  · exact (congrFun key x).symm
  · rw [Set.mem_singleton_iff.1 ha, sub_self, zero_div]
  · have hone : ∑ w, (κ z).real {w} = 1 := by simp
    simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hone, one_mul, hcol z hz]
    field_simp
    ring

/-- **The mean hitting time formula.** For an irreducible chain on a finite state space with
stationary law `π`, `π(y) E_x τ_y = Z(y, y) - Z(x, y)` for all states `x` and `y`, where `Z` is the
fundamental matrix; in particular every mean hitting time of a state is finite. The chain may be
periodic. -/
theorem meanHittingTime_dirac_eq (hπ : κ.Invariant π) (x y : S) :
    κ.meanHittingTime (Measure.dirac x) {y} =
      ENNReal.ofReal
        ((κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y) / π.real {y}) := by
  rw [← toReal_meanHittingTime_dirac_eq hπ, ENNReal.ofReal_toReal
    (meanHittingTime_dirac_singleton_ne_top x y)]

/-- **Hitting from stationarity**, real form. For an irreducible chain on a finite state space
with stationary law `π`, `E_π τ_x = Z(x, x) / π(x)`, read in `ℝ`. -/
theorem toReal_meanHittingTime_stationary_eq (hπ : κ.Invariant π) (x : S) :
    (κ.meanHittingTime π {x}).toReal = κ.fundamentalMatrix π x x / π.real {x} := by
  have hA := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  -- `π Z = 0`, read in the column `x`.
  have hcol : ∑ y, π.real {y} * κ.fundamentalMatrix π y x = 0 := by
    simpa [Matrix.vecMul, dotProduct] using congrFun (vecMul_fundamentalMatrix hπ hA) x
  rw [meanHittingTime_eq_sum, ENNReal.toReal_sum fun y _ =>
    ENNReal.mul_ne_top (measure_ne_top π _) (meanHittingTime_dirac_singleton_ne_top y x)]
  simp only [ENNReal.toReal_mul, ← measureReal_def, toReal_meanHittingTime_dirac_eq hπ,
    mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hcol,
    sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul, sub_zero]

/-- **Hitting from stationarity.** For an irreducible chain on a finite state space with
stationary law `π`, `π(x) E_π τ_x = Z(x, x)` for every state `x`, where `Z` is the fundamental
matrix. -/
theorem meanHittingTime_stationary_eq (hπ : κ.Invariant π) (x : S) :
    κ.meanHittingTime π {x} = ENNReal.ofReal (κ.fundamentalMatrix π x x / π.real {x}) := by
  rw [← toReal_meanHittingTime_stationary_eq hπ, ENNReal.ofReal_toReal]
  rw [meanHittingTime_eq_sum]
  exact ENNReal.sum_ne_top.2 fun y _ =>
    ENNReal.mul_ne_top (measure_ne_top π _) (meanHittingTime_dirac_singleton_ne_top y x)

/-- **The random target lemma.** For an irreducible chain on a finite state space with stationary
law `π`, the target time `Σ_y π(y) E_x τ_y` is the trace of the fundamental matrix, whatever the
starting state `x`. -/
theorem sum_mul_meanHittingTime_eq_trace (hπ : κ.Invariant π) (x : S) :
    ∑ y, π {y} * κ.meanHittingTime (Measure.dirac x) {y} =
      ENNReal.ofReal (κ.fundamentalMatrix π).trace := by
  have hA := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  -- The rows of `Z` sum to `0`.
  have hrow : ∑ y, κ.fundamentalMatrix π x y = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (fundamentalMatrix_mulVec_const hA 1) x
  have hterm (y : S) : π {y} * κ.meanHittingTime (Measure.dirac x) {y} =
      ENNReal.ofReal (κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y) := by
    have hy : π.real {y} ≠ 0 := (hπ.measureReal_singleton_pos y).ne'
    rw [meanHittingTime_dirac_eq hπ, ← ofReal_measureReal, ← ENNReal.ofReal_mul
      measureReal_nonneg, mul_div_cancel₀ _ hy]
  have hnonneg (y : S) : 0 ≤ κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y := by
    have h := toReal_meanHittingTime_dirac_eq hπ x y
    have hy := hπ.measureReal_singleton_pos y
    rw [eq_div_iff hy.ne'] at h
    rw [← h]
    exact mul_nonneg ENNReal.toReal_nonneg hy.le
  simp only [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hnonneg y, Finset.sum_sub_distrib, hrow, sub_zero]
  simp only [Matrix.trace, Matrix.diag_apply]

/-- **The target time from a stationary start.** For an irreducible chain on a finite state space
with stationary law `π`, `E_π τ_π = Σ_y π(y) E_π τ_y`, the mean hitting time of an independent
target drawn from `π` by the chain started from `π`, is the trace of the fundamental matrix. -/
theorem sum_mul_meanHittingTime_stationary_eq_trace (hπ : κ.Invariant π) :
    ∑ y, π {y} * κ.meanHittingTime π {y} = ENNReal.ofReal (κ.fundamentalMatrix π).trace := by
  calc ∑ y, π {y} * κ.meanHittingTime π {y}
      = ∑ x, π {x} * ∑ y, π {y} * κ.meanHittingTime (Measure.dirac x) {y} := by
        simp_rw [meanHittingTime_eq_sum π, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ = ∑ x, π {x} * ENNReal.ofReal (κ.fundamentalMatrix π).trace := by
        simp_rw [sum_mul_meanHittingTime_eq_trace hπ]
    _ = ENNReal.ofReal (κ.fundamentalMatrix π).trace := by
        rw [← Finset.sum_mul, sum_measure_singleton, Finset.coe_univ, measure_univ, one_mul]

end Fintype

/-- **The cycle identity.** For an irreducible chain on a finite state space, reversible with
respect to a probability `π`, the mean hitting times around every triangle of states `a`, `b`,
`c` have the same sum in both directions:
`E_a τ_b + E_b τ_c + E_c τ_a = E_a τ_c + E_c τ_b + E_b τ_a`. -/
theorem meanHittingTime_cycle [Finite S] (hπ : κ.IsReversible π) (a b c : S) :
    κ.meanHittingTime (Measure.dirac a) {b} + κ.meanHittingTime (Measure.dirac b) {c} +
        κ.meanHittingTime (Measure.dirac c) {a} =
      κ.meanHittingTime (Measure.dirac a) {c} + κ.meanHittingTime (Measure.dirac c) {b} +
        κ.meanHittingTime (Measure.dirac b) {a} := by
  classical
  have := Fintype.ofFinite S
  have hfin := meanHittingTime_dirac_singleton_ne_top (κ := κ)
  have hinv := hπ.invariant
  refine (ENNReal.toReal_eq_toReal_iff' (by simp [hfin]) (by simp [hfin])).1 ?_
  simp only [ENNReal.toReal_add (hfin _ _) (hfin _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩) (hfin _ _),
    toReal_meanHittingTime_dirac_eq hinv]
  -- The diagonal terms appear on both sides, and the off-diagonal terms cancel in pairs since
  -- `Z(x, y) / π(y) = Z(y, x) / π(x)`.
  have hsymm (x y : S) : κ.fundamentalMatrix π x y / π.real {y} =
      κ.fundamentalMatrix π y x / π.real {x} := by
    rw [div_eq_div_iff (hinv.measureReal_singleton_pos y).ne'
      (hinv.measureReal_singleton_pos x).ne', mul_comm, hπ.measureReal_mul_fundamentalMatrix,
      mul_comm]
  simp only [sub_div, hsymm a b, hsymm b c, hsymm c a]
  ring

end ProbabilityTheory.Kernel
