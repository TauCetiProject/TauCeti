/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.LinearAlgebra.Matrix.Hankel.Bernstein
import TauCeti.LinearAlgebra.Matrix.Hankel.CompactInterval
import TauCeti.LinearAlgebra.Matrix.Hankel.Hausdorff
import TauCeti.LinearAlgebra.Matrix.Hankel.Stieltjes
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Exponential.Support
import TauCeti.Probability.Distributions.LogNormal.MomentIndeterminacy

/-!
# Examples for moment problems on the half-line and on compact intervals

These examples run the moment theorems on the half-line and on compact intervals against concrete
measures, and show what each hypothesis rules out.

* Lebesgue measure on `[0, 1]`, with moments `1 / (k + 1)`, passes all three theorems:
  Stieltjes's (`TauCeti.posSemidef_hankel_and_shift_iff_exists_represents`), the compact-interval
  theorem (`TauCeti.posSemidef_hankel_and_localized_iff_exists_unique_represents_Icc`) and
  Hausdorff's (`TauCeti.isCompletelyMonotoneSeq_iff_exists_represents`). Its localized sequence for
  `[0, 1]` is `1 / ((k + 2) (k + 3))`, the moment sequence of `x (1 - x) dx`. The sums that define
  complete monotonicity are the Beta values `∫₀¹ xᵏ (1 - x)ⁿ dx = k! n! / (n + k + 1)!`. These
  sums equal `(-1) ^ n Δⁿ m k`; the plain differences `Δⁿ m k` are not all nonnegative, since
  `Δ m 0 = -1/2`.
* `δ₂` fails the localized condition for `[0, 1]`. For `a = b = 3`, `δ₃` passes both conditions
  and is the only measure with its moments, while `δ₂` fails the localized one.
* The exponential law represents `k!`, is carried by `[0, ∞)` and has infinite support. So all
  Hankel determinants of `k!` and of `(k + 1)!` are positive, by the determinant form of
  Stieltjes's theorem. Those of sizes `2, 3, 4` are `1, 4, 144` and `2, 24, 3456`.
* `δ₀ + δ₁` satisfies the semidefinite form of Stieltjes's theorem, but one of its Hankel
  determinants vanishes, so the determinant form fails.
* Stieltjes's theorem gives no uniqueness: infinitely many measures carried by `(0, ∞)` share the
  moments `e^{k² / 2}` of the log-normal law.

The checks that `δ₋₁` fails the shift condition of Stieltjes's theorem and that the hypothesis
`a ≤ b` is needed are in `TauCeti.LinearAlgebra.Matrix.Hankel.Stieltjes` and
`TauCeti.LinearAlgebra.Matrix.Hankel.CompactInterval`. The checks that `δ₂` and `δ₋₁` are not
completely monotone are in `TauCeti.LinearAlgebra.Matrix.Hankel.CompletelyMonotone`.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Theorems 1.15, 1.16 and
  1.18, pp. 15–16.
-/

open MeasureTheory Matrix ProbabilityTheory Polynomial
open scoped Nat

namespace TauCeti

/-! ### Lebesgue measure on `[0, 1]` -/

/-- Lebesgue measure `λ` on `[0, 1]` represents `m k = 1 / (k + 1)` and passes the three
theorems. It is carried by `[0, ∞)`, so the Hankel matrices of `m` and of its shift are positive
semidefinite. It is carried by `[0, 1]`, so the localized sequence
`(0 + 1) m (k + 1) - m (k + 2) - 0 * 1 * m k = 1 / ((k + 2) (k + 3))` also has a positive
semidefinite Hankel matrix, and `λ` is the only measure on `ℝ` representing `m`. And `m` is
completely monotone. -/
example :
    let m : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    ((Matrix.of fun i j : ℕ => m (i + j)).PosSemidef ∧
      (Matrix.of fun i j : ℕ => m (i + j + 1)).PosSemidef) ∧
    (Matrix.of fun i j : ℕ => 1 / ((((i + j : ℕ) : ℝ) + 2) * (((i + j : ℕ) : ℝ) + 3))).PosSemidef ∧
    (∀ ν : Measure ℝ, Represents ν m → ν = volume.restrict (Set.Icc 0 1)) ∧
    Represents (volume.restrict (Set.Icc 0 1)) m ∧
    IsCompletelyMonotoneSeq m := by
  intro m
  set leb : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hL : Represents leb m := represents_iff.mpr fun k =>
    ⟨(continuous_pow k).integrableOn_Icc, by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      simp [m]⟩
  have hI : ∀ᵐ x ∂leb, x ∈ Set.Icc 0 1 := ae_restrict_mem measurableSet_Icc
  have hunique (ν : Measure ℝ) (hν : Represents ν m) : ν = leb :=
    hL.eq_of_isCompact hν isCompact_Icc hI
  obtain ⟨h₀, h₁⟩ := (posSemidef_hankel_and_localized_iff_exists_unique_represents_Icc
    zero_le_one m).mpr ⟨leb, hL, hI, hunique⟩
  refine ⟨⟨h₀, ?_⟩, ?_, hunique, hL, hL.isCompletelyMonotoneSeq hI⟩
  · exact (posSemidef_hankel_and_shift_iff_exists_represents m).mpr
      ⟨leb, hL, hI.mono fun x hx => hx.1⟩ |>.2
  · convert h₁ using 1
    ext i j
    simp only [of_apply, m]
    push_cast
    field_simp
    ring

/-- The localized sequence `1 / ((k + 2) (k + 3))` of the Lebesgue moments for `[0, 1]` is the
moment sequence of the measure `x (1 - x) dx` on `[0, 1]`. -/
example : Represents ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun x =>
    ENNReal.ofReal (x * (1 - x))) fun k => 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  set leb : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hI : ∀ᵐ x ∂leb, x ∈ Set.Icc 0 1 := ae_restrict_mem measurableSet_Icc
  have : IsFiniteMeasure (leb.withDensity fun x => ENNReal.ofReal (x * (1 - x))) :=
    isFiniteMeasure_withDensity_ofReal (Continuous.integrableOn_Icc (by fun_prop)).2
  refine represents_iff.mpr fun k => ⟨?_, ?_⟩
  · refine integrable_pow_of_ae_abs_le (R := 1) ?_ k
    refine (withDensity_absolutelyContinuous _ _).ae_le (hI.mono fun x hx => ?_)
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · rw [TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
        (hI.mono fun x hx => mul_nonneg hx.1 (sub_nonneg.mpr hx.2)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [smul_eq_mul, show ∀ x : ℝ, x * (1 - x) * x ^ k = x ^ (k + 1) * (1 - x) ^ 1 from
      fun x => by ring]
    rw [integral_pow_mul_one_sub_pow, show k + 1 + 1 + 1 = k + 3 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- For the Lebesgue moments `1 / (k + 1)` the sums `∑_{j ≤ n} (-1) ^ j C(n, j) m (k + j)` that
define complete monotonicity are the Beta values `∫₀¹ x ^ k (1 - x) ^ n dx = k! n! / (n + k + 1)!`,
which are positive. -/
example (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * (1 / (((k + j : ℕ) : ℝ) + 1)) =
      ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ n ∧
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * (1 / (((k + j : ℕ) : ℝ) + 1)) =
      (k ! * n ! : ℝ) / (n + k + 1)! ∧
    0 < ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) *
      (1 / (((k + j : ℕ) : ℝ) + 1)) := by
  -- Lebesgue measure on `[0, 1]` represents `1 / (k + 1)`, as in the first example
  have hL : Represents (volume.restrict (Set.Icc 0 1)) fun i => 1 / ((i : ℝ) + 1) :=
    represents_iff.mpr fun i =>
      ⟨(continuous_pow i).integrableOn_Icc, by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          integral_pow]
        simp⟩
  have hint : ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) *
      (1 / (((k + j : ℕ) : ℝ) + 1)) = ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ n := by
    rw [← rieszFunctional_X_pow_mul_one_sub_X_pow (fun i => 1 / ((i : ℝ) + 1)),
      ← (hL.representsUpTo _).integral_eval le_rfl,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp
  have hbeta : ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ n = (k ! * n ! : ℝ) / (n + k + 1)! := by
    rw [integral_pow_mul_one_sub_pow, add_comm k n]
  exact ⟨hint, hint.trans hbeta, hint.trans hbeta ▸ by positivity⟩

/-- The sign `(-1) ^ n` in complete monotonicity is essential: the plain forward difference
`m 1 - m 0` of the Lebesgue moments `1 / (k + 1)` is `-1/2`. -/
example : fwdDiff 1 (fun k : ℕ => 1 / ((k : ℝ) + 1)) 0 = -1 / 2 := by
  norm_num [fwdDiff]

/-! ### Point masses and compact intervals -/

/-- The moments `2 ^ k` of `δ₂` fail the localized condition for `[0, 1]`: the localized sequence
is `-2 ^ (k + 1)`. So no measure carried by `[0, 1]` represents them. -/
example :
    ¬ (Matrix.of fun i j : ℕ =>
      ((0 : ℝ) + 1) * 2 ^ (i + j + 1) - 2 ^ (i + j + 2) - 0 * 1 * 2 ^ (i + j)).PosSemidef ∧
    ¬ ∃ μ : Measure ℝ, Represents μ (fun k => (2 : ℝ) ^ k) ∧ ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
  have hneg : ¬ (Matrix.of fun i j : ℕ =>
      ((0 : ℝ) + 1) * 2 ^ (i + j + 1) - 2 ^ (i + j + 2) - 0 * 1 * 2 ^ (i + j)).PosSemidef :=
    fun h => by
      have := h.diag_nonneg (i := 0)
      norm_num at this
  refine ⟨hneg, fun ⟨μ, hμ, hI⟩ => hneg ?_⟩
  exact ((posSemidef_hankel_and_localized_iff_exists_unique_represents_Icc zero_le_one _).mpr
    ⟨μ, hμ, hI, fun ν hν => hμ.eq_of_isCompact hν isCompact_Icc hI⟩).2

/-- The degenerate interval `[3, 3]`: the localized sequence of the moments `3 ^ k` of `δ₃` is
`0`, so `δ₃` passes both conditions and is the only measure with these moments. The localized
sequence `-(2 - 3) ^ 2 2 ^ k` of the moments of `δ₂` is negative. -/
example :
    (Matrix.of fun i j : ℕ => (3 : ℝ) ^ (i + j)).PosSemidef ∧
    (Matrix.of fun i j : ℕ =>
      ((3 : ℝ) + 3) * 3 ^ (i + j + 1) - 3 ^ (i + j + 2) - 3 * 3 * 3 ^ (i + j)) = 0 ∧
    (∀ ν : Measure ℝ, Represents ν (fun k => (3 : ℝ) ^ k) → ν = Measure.dirac 3) ∧
    ¬ (Matrix.of fun i j : ℕ =>
      ((3 : ℝ) + 3) * 2 ^ (i + j + 1) - 2 ^ (i + j + 2) - 3 * 3 * 2 ^ (i + j)).PosSemidef := by
  have hzero : (Matrix.of fun i j : ℕ =>
      ((3 : ℝ) + 3) * 3 ^ (i + j + 1) - 3 ^ (i + j + 2) - 3 * 3 * 3 ^ (i + j)) = 0 := by
    ext i j
    simp only [of_apply, Matrix.zero_apply]
    ring
  obtain ⟨μ, -, -, hμ⟩ := (posSemidef_hankel_and_localized_iff_exists_unique_represents_Icc
    le_rfl _).mp ⟨(represents_dirac 3).posSemidef_hankel, hzero ▸ PosSemidef.zero⟩
  refine ⟨(represents_dirac 3).posSemidef_hankel, hzero,
    fun ν hν => (hμ ν hν).trans (hμ _ (represents_dirac 3)).symm, fun h => ?_⟩
  have := h.diag_nonneg (i := 0)
  norm_num at this

/-! ### The half-line -/

/-- The exponential law represents `k ↦ k!`, is carried by `[0, ∞)` and has infinite support, so
every Hankel determinant of `k!` and of `(k + 1)!` is positive. Those of sizes `2, 3, 4` are
`1, 4, 144` and `2, 24, 3456`. -/
example :
    (Represents (expMeasure 1) fun k => (k ! : ℝ)) ∧ (∀ᵐ x ∂expMeasure 1, 0 ≤ x) ∧
    (expMeasure 1).support.Infinite ∧
    (∀ n, 0 < hankelDet (fun k => (k ! : ℝ)) n) ∧
    (∀ n, 0 < hankelDet (fun k => ((k + 1)! : ℝ)) n) ∧
    (hankelDet (fun k => (k ! : ℝ)) 2 = 1 ∧ hankelDet (fun k => (k ! : ℝ)) 3 = 4 ∧
      hankelDet (fun k => (k ! : ℝ)) 4 = 144) ∧
    (hankelDet (fun k => ((k + 1)! : ℝ)) 2 = 2 ∧ hankelDet (fun k => ((k + 1)! : ℝ)) 3 = 24 ∧
      hankelDet (fun k => ((k + 1)! : ℝ)) 4 = 3456) := by
  have hrep : Represents (expMeasure 1) fun k => (k ! : ℝ) := represents_iff.mpr fun k =>
    ⟨Probability.integrable_pow_expMeasure k, by
      rw [Probability.integral_pow_expMeasure one_pos, one_pow, div_one]⟩
  have hnn : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := (Probability.ae_pos_expMeasure 1).mono fun _ hx => hx.le
  have hinf : (expMeasure 1).support.Infinite := by
    rw [Probability.support_expMeasure one_pos]
    exact Set.Ici_infinite 0
  obtain ⟨h₀, h₁⟩ := (hankelDet_pos_and_shift_iff_exists_represents _).mpr
    ⟨expMeasure 1, hrep, hnn, hinf⟩
  refine ⟨hrep, hnn, hinf, h₀, h₁, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
  · simp [← det_hankelMatrix, det_succ_row_zero, Fin.sum_univ_succ, hankelMatrix_apply,
      Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_le_castSucc, Nat.factorial]
    norm_num

/-- The moments of `δ₀ + δ₁` satisfy the semidefinite form of Stieltjes's theorem, but the Hankel
determinant of size `3` vanishes, so the determinant form fails: the support is finite. -/
example :
    let m := (fun k : ℕ => (0 : ℝ) ^ k) + fun k => (1 : ℝ) ^ k
    ((Matrix.of fun i j : ℕ => m (i + j)).PosSemidef ∧
      (Matrix.of fun i j : ℕ => m (i + j + 1)).PosSemidef) ∧ hankelDet m 3 = 0 := by
  intro m
  refine ⟨(posSemidef_hankel_and_shift_iff_exists_represents m).mpr
    ⟨_, (represents_dirac 0).add (represents_dirac 1), ae_add_measure_iff.mpr
      ⟨(ae_dirac_iff measurableSet_Ici).mpr le_rfl,
        (ae_dirac_iff measurableSet_Ici).mpr zero_le_one⟩⟩, ?_⟩
  rw [← det_hankelMatrix]
  apply Matrix.det_zero_of_row_eq (by decide : (1 : Fin 3) ≠ 2)
  ext j
  simp [m, hankelMatrix_apply, pow_add]

open Probability in
/-- Stieltjes's theorem gives no uniqueness: the log-normal moments `e^{k² / 2}` are represented
by infinitely many measures carried by `(0, ∞)`. -/
example : {μ : Measure ℝ | Represents μ (fun k : ℕ => Real.exp ((k : ℝ) ^ 2 / 2)) ∧
    ∀ᵐ x ∂μ, 0 < x}.Infinite := by
  refine Set.infinite_of_injOn_mapsTo injOn_logNormalMomentPerturbation (fun ε hε => ⟨?_, ?_⟩)
    (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
  · exact represents_iff.mpr fun k =>
      ⟨integrable_pow_logNormalMomentPerturbation (abs_le.mpr hε) k,
        integral_pow_logNormalMomentPerturbation (abs_le.mpr hε) k⟩
  · rw [logNormalMomentPerturbation_eq_withDensity_logNormal]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_pos_logNormalMeasure 0 1)

end TauCeti
