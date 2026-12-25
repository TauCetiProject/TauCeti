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
matrix `P`, stationary matrix `Π` and fundamental matrix `Z = (1 - P + Π)⁻¹ - Π`. This file
expresses the mean hitting times `E_x τ_y` of single states through `Z`:

* `π(y) E_x τ_y = Z y y - Z x y` for all states `x`, `y`; the chain may be periodic;
* `π(x) E_π τ_x = Z x x`, the mean hitting time from stationarity;
* the *random target lemma*: `∑ y, π(y) E_x τ_y = trace Z`, the same for every starting state `x`;
* the *cycle identity* for a reversible chain:
  `E_a τ_b + E_b τ_c + E_c τ_a = E_a τ_c + E_c τ_b + E_b τ_a`.

The first formula follows from the real linear system for mean hitting times
(`ProbabilityTheory.Kernel.eq_toReal_meanHittingTime_iff`): the function
`g x = (Z y y - Z x y) / π(y)` vanishes at `y`, and the identity `(1 - P) Z = 1 - Π`
(`ProbabilityTheory.Kernel.one_sub_transitionMatrix_mul_fundamentalMatrix`), read in the column
of `y` at a state `x ≠ y`, is the first-step equation `g x = 1 + ∑ z, P x z * g z`. Since the
real system has a unique solution, `g x` is the real number `E_x τ_y`. The other statements follow
from the first: from stationarity because `π Z = 0`, the random target lemma because the rows of
`Z` sum to `0`, and the cycle identity because reversibility makes `π(x) Z x y` symmetric in `x`
and `y`.

## Main statements

* `ProbabilityTheory.Kernel.meanHittingTime_dirac_eq`: `E_x τ_y = (Z y y - Z x y) / π(y)`.
* `ProbabilityTheory.Kernel.meanHittingTime_stationary_eq`: `E_π τ_x = Z x x / π(x)`.
* `ProbabilityTheory.Kernel.Invariant.forall_meanHittingTime_ne_top_iff`: every `E_π τ_x` is finite
  exactly when the chain is irreducible.
* `ProbabilityTheory.Kernel.sum_mul_meanHittingTime_eq_trace`: `∑ y, π(y) E_x τ_y = trace Z`.
* `ProbabilityTheory.Kernel.meanHittingTime_cycle`: the cycle identity of a reversible chain.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  §2.2.2, Lemmas 2.11 and 2.12 and Corollaries 2.13 and 2.14.
* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Lemma 10.1 (the random target lemma) and Lemma 10.12 (the cycle
  identity, due to Coppersmith, Tetali and Winkler).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
  {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
  {π : Measure S} [IsProbabilityMeasure π]

/-- **The mean hitting time formula, in `ℝ`.** For an irreducible chain on a finite state space
with stationary law `π` and fundamental matrix `Z`, the real number `E_x τ_y` is
`(Z y y - Z x y) / π(y)`. -/
theorem toReal_meanHittingTime_dirac_eq (hπ : κ.Invariant π) (x y : S) :
    (κ.meanHittingTime (Measure.dirac x) {y}).toReal =
      (κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y) / π.real {y} := by
  set Z := κ.fundamentalMatrix π
  have hπy : π.real {y} ≠ 0 := (hπ.measureReal_singleton_pos y).ne'
  have hA := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  -- The column of `y` of `(1 - P) Z = 1 - Π` at a state `z ≠ y`.
  have hcol (z : S) (hz : z ≠ y) :
      ∑ w, (κ z).real {w} * Z w y = Z z y + π.real {y} := by
    have h := one_sub_transitionMatrix_mul_fundamentalMatrix hπ hA
    rw [Matrix.sub_mul, Matrix.one_mul] at h
    have hzy := congrFun (congrFun h z) y
    simp only [Matrix.sub_apply, Matrix.mul_apply, transitionMatrix_apply, Matrix.one_apply_ne hz,
      Measure.stationaryMatrix_apply] at hzy
    linarith
  have hone (z : S) : ∑ w, (κ z).real {w} = 1 := by simp
  refine (congrFun ((eq_toReal_meanHittingTime_iff (h := fun z => (Z y y - Z z y) / π.real {y})
    fun z => exists_pos_pow_apply_singleton z y).2 ⟨fun a ha => ?_, fun z hz => ?_⟩) x).symm
  · rw [Set.mem_singleton_iff.1 ha, sub_self, zero_div]
  · have hz' : z ≠ y := Set.mem_singleton_iff.not.1 hz
    simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hone, one_mul, hcol z hz']
    field_simp
    ring

/-- For an irreducible chain on a finite state space with stationary law `π` and fundamental
matrix `Z`, `(Z y y - Z x y) / π(y)` is nonnegative, since it is the real number `E_x τ_y`. -/
theorem fundamentalMatrix_sub_fundamentalMatrix_div_nonneg (hπ : κ.Invariant π) (x y : S) :
    0 ≤ (κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y) / π.real {y} := by
  rw [← toReal_meanHittingTime_dirac_eq hπ]
  exact ENNReal.toReal_nonneg

/-- **The mean hitting time formula** (Aldous–Fill, Lemma 2.12). For an irreducible chain on a
finite state space with stationary law `π` and fundamental matrix `Z`, and all states `x`, `y`,
`E_x τ_y = (Z y y - Z x y) / π(y)`; in particular every mean hitting time is finite. The chain may
be periodic. -/
theorem meanHittingTime_dirac_eq (hπ : κ.Invariant π) (x y : S) :
    κ.meanHittingTime (Measure.dirac x) {y} =
      ENNReal.ofReal ((κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y) / π.real {y}) := by
  rw [← toReal_meanHittingTime_dirac_eq hπ, ENNReal.ofReal_toReal
    (meanHittingTime_dirac_ne_top (fun z => exists_pos_pow_apply_singleton z y) x)]

/-- **Hitting from stationarity** (Aldous–Fill, Lemma 2.11). For an irreducible chain on a finite
state space with stationary law `π` and fundamental matrix `Z`, `E_π τ_x = Z x x / π(x)`. -/
theorem meanHittingTime_stationary_eq (hπ : κ.Invariant π) (x : S) :
    κ.meanHittingTime π {x} = ENNReal.ofReal (κ.fundamentalMatrix π x x / π.real {x}) := by
  have hA := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  -- `π Z = 0`, read in the column of `x`.
  have hvec : ∑ y, π.real {y} * κ.fundamentalMatrix π y x = 0 := by
    simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply] using
      congrFun (vecMul_fundamentalMatrix hπ hA) x
  have hmass : ∑ y, π.real {y} = 1 := by simp
  rw [meanHittingTime_eq_lintegral (measurableSet_singleton x)]
  simp_rw [meanHittingTime_dirac_eq hπ _ x]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ fun y =>
    fundamentalMatrix_sub_fundamentalMatrix_div_nonneg hπ y x),
    integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hmass, one_mul, hvec, sub_zero]

/-- The diagonal entries of the fundamental matrix of an irreducible chain on a finite state space
are nonnegative: `Z x x = π(x) E_π τ_x`. -/
theorem fundamentalMatrix_apply_self_nonneg (hπ : κ.Invariant π) (x : S) :
    0 ≤ κ.fundamentalMatrix π x x := by
  have hA := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  have hvec : ∑ y, π.real {y} * κ.fundamentalMatrix π y x = 0 := by
    simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply] using
      congrFun (vecMul_fundamentalMatrix hπ hA) x
  have hmass : ∑ y, π.real {y} = 1 := by simp
  have hle (y : S) : κ.fundamentalMatrix π y x ≤ κ.fundamentalMatrix π x x :=
    sub_nonneg.1 <| by
      simpa [div_mul_cancel₀ _ (hπ.measureReal_singleton_pos x).ne'] using mul_nonneg
        (fundamentalMatrix_sub_fundamentalMatrix_div_nonneg hπ y x)
        (measureReal_nonneg (μ := π) (s := {x}))
  rw [← hvec, ← one_mul (κ.fundamentalMatrix π x x), ← hmass, Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hle y) measureReal_nonneg

/-- **The random target lemma** (Levin–Peres, Lemma 10.1; Aldous–Fill, Corollary 2.14). For an
irreducible chain on a finite state space with stationary law `π` and fundamental matrix `Z`, the
target time `∑ y, π(y) E_x τ_y` is the trace of `Z`, whatever the starting state `x`. -/
theorem sum_mul_meanHittingTime_eq_trace (hπ : κ.Invariant π) (x : S) :
    ∑ y, π {y} * κ.meanHittingTime (Measure.dirac x) {y} =
      ENNReal.ofReal (κ.fundamentalMatrix π).trace := by
  have hA := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  -- The rows of `Z` sum to `0`.
  have hrow : ∑ y, κ.fundamentalMatrix π x y = 0 := by
    simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using
      congrFun (fundamentalMatrix_mulVec_const hA 1) x
  simp_rw [mul_comm (π _), ← lintegral_fintype, meanHittingTime_dirac_eq hπ x]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ fun y =>
    fundamentalMatrix_sub_fundamentalMatrix_div_nonneg hπ x y),
    integral_fintype Integrable.of_finite]
  congr 1
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl fun y _ => mul_div_cancel₀ _ (hπ.measureReal_singleton_pos y).ne',
    Finset.sum_sub_distrib, hrow, sub_zero]
  simp only [Matrix.trace, Matrix.diag_apply]

omit [Fintype S] [DecidableEq S] in
/-- **The cycle identity** (Levin–Peres, Lemma 10.12, due to Coppersmith, Tetali and Winkler). For
an irreducible chain on a finite state space, reversible with respect to a probability `π`, and
all states `a`, `b`, `c`, `E_a τ_b + E_b τ_c + E_c τ_a = E_a τ_c + E_c τ_b + E_b τ_a`. -/
theorem meanHittingTime_cycle [Finite S] (hπ : κ.IsReversible π) (a b c : S) :
    κ.meanHittingTime (Measure.dirac a) {b} + κ.meanHittingTime (Measure.dirac b) {c} +
        κ.meanHittingTime (Measure.dirac c) {a} =
      κ.meanHittingTime (Measure.dirac a) {c} + κ.meanHittingTime (Measure.dirac c) {b} +
        κ.meanHittingTime (Measure.dirac b) {a} := by
  classical
  have := Fintype.ofFinite S
  have hinv := hπ.invariant
  set Z := κ.fundamentalMatrix π
  have hnn (x y : S) : 0 ≤ (Z y y - Z x y) / π.real {y} :=
    fundamentalMatrix_sub_fundamentalMatrix_div_nonneg hinv x y
  have hpos (x : S) : π.real {x} ≠ 0 := (hinv.measureReal_singleton_pos x).ne'
  simp only [meanHittingTime_dirac_eq hinv]
  rw [← ENNReal.ofReal_add (hnn a b) (hnn b c),
    ← ENNReal.ofReal_add (add_nonneg (hnn a b) (hnn b c)) (hnn c a),
    ← ENNReal.ofReal_add (hnn a c) (hnn c b),
    ← ENNReal.ofReal_add (add_nonneg (hnn a c) (hnn c b)) (hnn b a)]
  congr 1
  -- Detailed balance of `Z` gives `Z x y / π(y) = Z y x / π(x)`, and the diagonal terms cancel.
  have hsymm (x y : S) : Z x y / π.real {y} = Z y x / π.real {x} := by
    rw [div_eq_div_iff (hpos y) (hpos x)]
    linear_combination hπ.measureReal_mul_fundamentalMatrix x y
  simp only [sub_div, hsymm a b, hsymm b c, hsymm c a]
  ring

omit [Fintype S] [DecidableEq S] [IsIrreducible Measure.count κ] in
/-- A Markov chain on a finite state space with stationary law `π` is irreducible exactly when every
mean hitting time `E_π τ_x` from stationarity is finite. -/
theorem Invariant.forall_meanHittingTime_ne_top_iff [Finite S] (hπ : κ.Invariant π) :
    (∀ x, κ.meanHittingTime π {x} ≠ ⊤) ↔ IsIrreducible Measure.count κ := by
  classical
  have := Fintype.ofFinite S
  refine ⟨fun h => ?_, fun _ x => by
    rw [meanHittingTime_stationary_eq hπ]; exact ENNReal.ofReal_ne_top⟩
  rw [isIrreducible_count_iff_forall_reaches]
  by_contra! hred
  obtain ⟨x, y, hxy⟩ := hred
  by_cases hx : π {x} = 0
  · exact h x (meanHittingTime_eq_top_of_forall_pow_comp_eq_zero (IsProbabilityMeasure.ne_zero π)
      (measurableSet_singleton x) fun n => by rw [hπ.pow_comp, hx])
  · refine h y (top_le_iff.1 ?_)
    rw [meanHittingTime_eq_sum]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ x))
    rw [meanHittingTime_dirac_eq_top_of_not_reaches hxy, ENNReal.mul_top hx]

end ProbabilityTheory.Kernel
