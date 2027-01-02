/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Exchangeability.Arrays.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Action
import TauCeti.Probability.Exchangeability.Arrays.Ergodic
import TauCeti.Probability.Process.Array.Tight

/-!
# Weak convergence of laws of exchangeable arrays

Joint exchangeability is the invariance of the law under an action by continuous maps, so it passes
to weak limits. If the arrays are moreover almost surely positive semidefinite, then all diagonal
entries have the same law, and they bound the other entries. So tightness of the laws of one
diagonal entry is enough for a convergent subsequence.

## Main results

* `TauCeti.Probability.isClosed_setOf_jointlyExchangeable`: the jointly exchangeable probability
  laws form a closed set for weak convergence.
* `TauCeti.Probability.exists_strictMono_tendsto_of_ae_posSemidef`: jointly exchangeable laws of
  almost surely positive semidefinite arrays, real or complex, have a convergent subsequence if the
  laws of one diagonal entry are tight, and the limit has the same two properties.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Sections 1.3 and 2.4.

Adapted from LML (<https://github.com/anhhuyalex/LML> at commit
e53b891fbbcdc4b0a217e18a3deafb513f0358eb, Apache 2.0), file
`LeanMachineLearning/ForMathlib/Probability/Exchangeable/GramArrayLaw.lean`, which treats real
arrays with diagonal entries in a compact set.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder Topology

namespace TauCeti.Probability

/-- **Joint exchangeability passes to weak limits**: the jointly exchangeable probability laws on
`ℕ × ℕ → E` form a closed set, if the σ-algebra of this space is its Borel σ-algebra and its closed
sets have continuous outer approximations. Both hold for a second countable pseudometrizable space
`E` with its Borel σ-algebra. -/
theorem isClosed_setOf_jointlyExchangeable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace (ℕ × ℕ → E)] [HasOuterApproxClosed (ℕ × ℕ → E)] :
    IsClosed {ρ : ProbabilityMeasure (ℕ × ℕ → E) |
      JointlyExchangeable (ρ : Measure (ℕ × ℕ → E)) fun p r ↦ r p} := by
  simp only [jointlyExchangeable_iff_smulInvariantMeasure]
  exact ProbabilityMeasure.isClosed_setOf_smulInvariantMeasure

/-- **Subsequential limits of exchangeable positive semidefinite arrays.** Let `ρ n` be jointly
exchangeable laws of almost surely positive semidefinite arrays, real or complex. If the laws of the
entry at `(0, 0)` are tight, then a subsequence of `ρ` converges weakly, and its limit is jointly
exchangeable and almost surely positive semidefinite. -/
theorem exists_strictMono_tendsto_of_ae_posSemidef {𝕜 : Type*} [RCLike 𝕜]
    {ρ : ℕ → ProbabilityMeasure (ℕ × ℕ → 𝕜)}
    (hexch : ∀ n, JointlyExchangeable (ρ n : Measure (ℕ × ℕ → 𝕜)) fun p r ↦ r p)
    (hpsd : ∀ n, ∀ᵐ r ∂(ρ n : Measure (ℕ × ℕ → 𝕜)), (Matrix.of fun i j ↦ r (i, j)).PosSemidef)
    (htight : IsTightMeasureSet
      (range fun n ↦ (ρ n : Measure (ℕ × ℕ → 𝕜)).map fun r ↦ r (0, 0))) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (ℕ × ℕ → 𝕜)), StrictMono φ ∧
      Tendsto (ρ ∘ φ) atTop (𝓝 ν) ∧
      JointlyExchangeable (ν : Measure (ℕ × ℕ → 𝕜)) (fun p r ↦ r p) ∧
      ∀ᵐ r ∂(ν : Measure (ℕ × ℕ → 𝕜)), (Matrix.of fun i j ↦ r (i, j)).PosSemidef := by
  have hdiag (n i : ℕ) : (ρ n : Measure (ℕ × ℕ → 𝕜)).map (fun r ↦ r (i, i)) =
      (ρ n : Measure (ℕ × ℕ → 𝕜)).map fun r ↦ r (0, 0) := by
    simpa using (hexch n).map_comp (fun p ↦ (measurable_pi_apply p).aemeasurable) (Equiv.swap 0 i)
      (F := fun r ↦ r (0, 0)) (by fun_prop)
  have hS : IsTightMeasureSet {(μ : Measure (ℕ × ℕ → 𝕜)) | μ ∈ range ρ} := by
    refine isTightMeasureSet_of_ae_posSemidef ?_ fun i ↦ htight.subset ?_
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact hpsd n
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (hdiag n i).symm⟩
  obtain ⟨ν, -, φ, hφ, hν⟩ := (isCompact_closure_of_isTightMeasureSet hS).tendsto_subseq
    fun n ↦ subset_closure (mem_range_self n)
  have hA : IsClosed {r : ℕ × ℕ → 𝕜 | (Matrix.of fun i j ↦ r (i, j)).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage (by fun_prop)
  exact ⟨φ, ν, hφ, hν, isClosed_setOf_jointlyExchangeable.mem_of_tendsto hν <|
      .of_forall fun n ↦ hexch (φ n),
    ae_iff.2 <| ProbabilityMeasure.measure_compl_eq_zero_of_tendsto hA
      (.of_forall fun n ↦ ae_iff.1 (hpsd (φ n))) hν⟩

end TauCeti.Probability
