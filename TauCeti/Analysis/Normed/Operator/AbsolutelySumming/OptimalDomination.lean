/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.RadonProbability.Basic

/-!
# The optimal mixed domination of an operator on `C(K)`

Let `T : C(K, 𝕜) →L[𝕜] E`, where `K` is compact Hausdorff, and fix an exponent `q`. A probability
measure `μ` on `K` and a constant `C` give a *mixed domination* of `T` if
`‖T g‖ ≤ C (∫ ‖g‖ dμ) ^ (1 / q) ‖g‖ ^ (1 - 1 / q)` for every continuous `g`.

Each such inequality involves `μ` only through the integral of a continuous function, so the
probability measures satisfying it form a closed set for the topology of weak convergence. The
probability measures on a compact space form a compact space, by Prokhorov's theorem. If mixed
dominations exist with constants arbitrarily close to `C` from above, the corresponding closed
sets are nested and nonempty, so they have a common point, which dominates `T` with the constant
`C` itself. Replacing that measure by the regular measure with the same integrals of continuous
functions, given by the Riesz–Markov–Kakutani theorem, makes it regular.

Consequently, once some probability measure gives a mixed domination of `T`, the least constant
over all Borel probability measures exists and is attained by a regular one. For `1 ≤ q < ∞`,
`ContinuousLinearMap.norm_toLp_le_mul_weakLpNorm_one_of_mixed_bound` shows that this nonnegative
least constant is bounded below by the `(q, 1)`-summing constant of `T`. Regularity of the optimal
measure is what the factorization of `T` through the Lorentz space `L^{q,1}(μ)` uses, since
continuous functions are dense there.

The attainment results of this file need no restriction on `q : ℝ≥0∞`:
`q = ∞` gives the exponents `0` and `1`.

## Main results

* `ContinuousLinearMap.exists_isProbabilityMeasure_mixed_bound_of_forall_gt`: if mixed
  dominations of `T` hold with every constant above `C`, a regular probability measure dominates
  `T` with the constant `C`.
* `ContinuousLinearMap.exists_isLeast_mixed_bound`: if some probability measure gives a mixed
  domination of `T`, the set of constants of mixed dominations has a least element, attained by a
  regular probability measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 74–79.
* G. Pisier, *Factorization of operators through `L_{p∞}` or `L_{p1}` and non-commutative
  generalizations*, Math. Ann. 276 (1986), 105–136.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace ContinuousLinearMap

variable {K 𝕜 E : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [T2Space K] in
/-- The probability measures giving a mixed domination of `T` with a fixed constant form a closed
set for the topology of weak convergence. -/
private theorem isClosed_setOf_mixed_bound (T : C(K, 𝕜) →L[𝕜] E) (q : ℝ≥0∞) (C : ℝ) :
    IsClosed {μ : ProbabilityMeasure K | ∀ g : C(K, 𝕜),
      ‖T g‖ ≤ C * (∫ t, ‖g t‖ ∂(μ : Measure K)) ^ (1 / q.toReal) * ‖g‖ ^ (1 - 1 / q.toReal)} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun g ↦ isClosed_le continuous_const ?_
  refine (continuous_const.mul ?_).mul continuous_const
  exact (ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace
    (by fun_prop)).rpow_const fun _ ↦ Or.inr (by positivity)

/-- **Attainment of the infimal mixed domination constant.** If for every `C' > C` some Borel
probability measure `μ` on `K` satisfies
`‖T g‖ ≤ C' (∫ ‖g‖ dμ) ^ (1 / q) ‖g‖ ^ (1 - 1 / q)` for every continuous `g`, then a regular
probability measure satisfies the same estimate with the constant `C`. -/
theorem exists_isProbabilityMeasure_mixed_bound_of_forall_gt (T : C(K, 𝕜) →L[𝕜] E)
    (q : ℝ≥0∞) {C : ℝ}
    (h : ∀ C' > C, ∃ μ : Measure K, IsProbabilityMeasure μ ∧ ∀ g : C(K, 𝕜),
      ‖T g‖ ≤ C' * (∫ t, ‖g t‖ ∂μ) ^ (1 / q.toReal) * ‖g‖ ^ (1 - 1 / q.toReal)) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ g : C(K, 𝕜),
      ‖T g‖ ≤ C * (∫ t, ‖g t‖ ∂μ) ^ (1 / q.toReal) * ‖g‖ ^ (1 - 1 / q.toReal) := by
  -- The probability measures dominating `T` with the constant `C + 1 / (n + 1)`.
  set S : ℕ → Set (ProbabilityMeasure K) := fun n ↦ {μ | ∀ g : C(K, 𝕜),
    ‖T g‖ ≤ (C + 1 / ((n : ℝ) + 1)) * (∫ t, ‖g t‖ ∂(μ : Measure K)) ^ (1 / q.toReal) *
      ‖g‖ ^ (1 - 1 / q.toReal)}
  have hS : (⋂ n, S n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      (fun n μ hμ g ↦ (hμ g).trans ?_) (fun n ↦ ?_) (isClosed_setOf_mixed_bound T q _).isCompact
      fun n ↦ isClosed_setOf_mixed_bound T q _
    · gcongr
      exact_mod_cast n.le_succ
    · obtain ⟨μ, hμ, hμT⟩ := h _ (lt_add_of_pos_right C Nat.one_div_pos_of_nat)
      exact ⟨⟨μ, hμ⟩, hμT⟩
  obtain ⟨μ, hμ⟩ := hS
  rw [Set.mem_iInter] at hμ
  -- Replace `μ` by the regular measure with the same integrals of continuous functions.
  let ν := TauCeti.RadonProbability.regularize μ
  refine ⟨ν.toMeasure, inferInstance, inferInstance, fun g ↦ ?_⟩
  have hg : ∫ t, ‖g t‖ ∂ν.toMeasure = ∫ t, ‖g t‖ ∂(μ : Measure K) :=
    TauCeti.RadonProbability.integral_regularize μ ⟨fun t ↦ ‖g t‖, by fun_prop⟩
  rw [hg]
  have hlim := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add C).mul_const
    ((∫ t, ‖g t‖ ∂(μ : Measure K)) ^ (1 / q.toReal))).mul_const (‖g‖ ^ (1 - 1 / q.toReal))
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun n ↦ hμ n g

/-- **Optimal mixed domination.** If some Borel probability measure gives a mixed domination
`‖T g‖ ≤ C (∫ ‖g‖ dμ) ^ (1 / q) ‖g‖ ^ (1 - 1 / q)` of `T`, then among all such constants `C`,
over all Borel probability measures `μ` on `K`, there is a least one, and it is attained by a
regular probability measure. -/
theorem exists_isLeast_mixed_bound (T : C(K, 𝕜) →L[𝕜] E) (q : ℝ≥0∞) {μ₀ : Measure K}
    [IsProbabilityMeasure μ₀] {C₀ : ℝ}
    (h₀ : ∀ g : C(K, 𝕜),
      ‖T g‖ ≤ C₀ * (∫ t, ‖g t‖ ∂μ₀) ^ (1 / q.toReal) * ‖g‖ ^ (1 - 1 / q.toReal)) :
    ∃ C, IsLeast {C : ℝ | ∃ μ : Measure K, IsProbabilityMeasure μ ∧ ∀ g : C(K, 𝕜),
        ‖T g‖ ≤ C * (∫ t, ‖g t‖ ∂μ) ^ (1 / q.toReal) * ‖g‖ ^ (1 - 1 / q.toReal)} C ∧
      ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ g : C(K, 𝕜),
        ‖T g‖ ≤ C * (∫ t, ‖g t‖ ∂μ) ^ (1 / q.toReal) * ‖g‖ ^ (1 - 1 / q.toReal) := by
  set A := {C : ℝ | ∃ μ : Measure K, IsProbabilityMeasure μ ∧ ∀ g : C(K, 𝕜),
    ‖T g‖ ≤ C * (∫ t, ‖g t‖ ∂μ) ^ (1 / q.toReal) * ‖g‖ ^ (1 - 1 / q.toReal)}
  have : Nonempty K := nonempty_of_isProbabilityMeasure μ₀
  -- Testing on the constant function `1` shows that every admissible constant is nonnegative.
  have hA : BddBelow A := ⟨0, fun C ⟨μ, hμ, hμT⟩ ↦ by
    simpa using (norm_nonneg _).trans (hμT 1)⟩
  obtain ⟨μ, hμ, hreg, hμT⟩ := exists_isProbabilityMeasure_mixed_bound_of_forall_gt T q
    (C := sInf A) fun C' hC' ↦ by
      obtain ⟨c, ⟨μ, hμ, hμT⟩, hc⟩ := (csInf_lt_iff hA ⟨C₀, μ₀, inferInstance, h₀⟩).1 hC'
      exact ⟨μ, hμ, fun g ↦ (hμT g).trans (by gcongr)⟩
  exact ⟨sInf A, ⟨⟨μ, hμ, hμT⟩, fun _ hC ↦ csInf_le hA hC⟩, μ, hμ, hreg, hμT⟩

end ContinuousLinearMap
