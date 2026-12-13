/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.NumericalAnalysis.InformationComplexity.MinimalError
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Optimal algorithms for compact operators

Let `S : H → K` be a compact operator from a Hilbert space to a real inner product space, `F` the
closed unit ball of `H`, and allow all continuous linear functionals as information. The minimal
error `e(n)` is the approximation number `aₙ(S)` for every bounded `S`
(`ContinuousLinearMap.minimalError_closedBall_eq_singularValue`). For compact `S` it is attained
by a linear algorithm (`ContinuousLinearMap.exists_linear_algorithmError_eq_singularValue`), and
the information complexity is `n(ε) = min {n | aₙ(S) ≤ ε}`
(`ContinuousLinearMap.informationComplexity_closedBall_eq`), with the zero-based approximation
numbers of `ContinuousLinearMap.singularValue`.

The optimal algorithm is a truncated Schmidt series: a compact `S` has an operator `R` of rank at
most `n` with `‖S - R‖ = aₙ(S)` (`IsCompactOperator.exists_rank_le_nnnorm_sub_eq_singularValue`),
and an operator of rank at most `n` gives an algorithm with `n` functionals and a continuous
linear decoder whose error is at most `‖S - R‖`
(`ContinuousLinearMap.exists_algorithmError_closedBall_le_nnnorm_sub`). Its error is also at least
`e(n) = aₙ(S)`, so it equals `aₙ(S)`.

## Main results

* `ContinuousLinearMap.exists_linear_algorithmError_eq_singularValue`: a linear algorithm with
  `n` functionals attains the error `aₙ(S)` on the unit ball.
* `ContinuousLinearMap.informationComplexity_closedBall_eq`: `n(ε) = min {n | aₙ(S) ≤ ε}`.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008,
  Corollary 4.12, p. 119, and p. 157.
-/

public section

noncomputable section

open Metric TauCeti
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- **The truncated Schmidt series is optimal.** For a compact operator `S` from a Hilbert space
to an inner product space, some algorithm with `n` continuous linear functionals and a
continuous linear decoder has worst-case error `aₙ(S)` on the unit ball, the minimal error. -/
theorem exists_linear_algorithmError_eq_singularValue (S : H →L[ℝ] K)
    (hS : IsCompactOperator S) (n : ℕ) :
    ∃ (L : Fin n → StrongDual ℝ H) (Φ : (Fin n → ℝ) →L[ℝ] K),
      algorithmError S (closedBall 0 1) L Φ = S.singularValue n := by
  obtain ⟨R, hR, hRS⟩ := hS.exists_rank_le_nnnorm_sub_eq_singularValue n
  obtain ⟨L, Φ, h⟩ := S.exists_algorithmError_closedBall_le_nnnorm_sub hR
  refine ⟨L, Φ, (hRS ▸ h).antisymm ?_⟩
  rw [← minimalError_closedBall_eq_singularValue]
  exact minimalError_le_algorithmError (fun _ ↦ Set.mem_univ _) Φ

/-- **Information complexity of a compact operator.** For a compact operator `S` from a Hilbert
space to an inner product space, on the unit ball and with all continuous linear functionals,
`n(ε)` is the least `n` with `aₙ(S) ≤ ε`, and `⊤` if there is none. -/
theorem informationComplexity_closedBall_eq (S : H →L[ℝ] K) (hS : IsCompactOperator S)
    (ε : ℝ≥0∞) :
    informationComplexity S (closedBall 0 1) Set.univ ε =
      ⨅ (n : ℕ) (_ : (S.singularValue n : ℝ≥0∞) ≤ ε), (n : ℕ∞) := by
  rw [informationComplexity_def]
  refine iInf_congr fun n ↦ iInf_congr_Prop ⟨fun ⟨L, _, φ, h⟩ ↦ ?_, fun h ↦ ?_⟩ fun _ ↦ rfl
  · rw [← minimalError_closedBall_eq_singularValue]
    exact (minimalError_le_algorithmError (fun _ ↦ Set.mem_univ _) φ).trans h
  · obtain ⟨L, Φ, hΦ⟩ := S.exists_linear_algorithmError_eq_singularValue hS n
    exact ⟨L, fun _ ↦ Set.mem_univ _, Φ, hΦ.trans_le h⟩

end ContinuousLinearMap
