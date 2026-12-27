/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.WeakStar
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.SecondCountable
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Sequential weak-* limits of bounded scalar measures

On a second-countable locally compact Hausdorff space, a variation-bounded sequence of scalar
measures admits a common subsequence converging against every `C₀` function. The limiting
measure has regular variation bounded by the same constant. This sequential form allows
weak-* measure limits to be compared with almost-everywhere subsequences of strong `L¹` limits.

The proof uses Mathlib's sequential Banach–Alaoglu theorem and the scalar Riesz representation
`StrongDual.exists_unique_vectorMeasure_zeroAtInfty`.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ZeroAtInfty

namespace MeasureTheory.VectorMeasure

variable {X 𝕜 : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜]

/-- A variation-bounded sequence of scalar measures has a common subsequence converging
against all functions vanishing at infinity, with the same bound on the limit's variation. -/
theorem exists_subseq_tendsto_integralZeroAtInfty_of_variation_le
    (μ : ℕ → VectorMeasure X 𝕜) {C : ℝ} (hC : ∀ n, (μ n).variation.real univ ≤ C) :
    ∃ (ν : VectorMeasure X 𝕜) (s : ℕ → ℕ),
      ν.variation.Regular ∧ ν.variation.real univ ≤ C ∧ StrictMono s ∧
      ∀ f : C₀(X, 𝕜), Tendsto (fun n ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ (s n)])
        atTop (𝓝 (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν])) := by
  have hb (n : ℕ) : StrongDual.toWeakDual ((μ n).integralZeroAtInfty) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) C := by
    rw [mem_preimage, StrongDual.toStrongDual_toWeakDual]
    exact (mem_closedBall_zero_iff (E := StrongDual 𝕜 C₀(X, 𝕜))).mpr
      ((μ n).norm_integralZeroAtInfty_le.trans (hC n))
  obtain ⟨φ, hφ, s, hs, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall 𝕜 C₀(X, 𝕜) (0 : StrongDual 𝕜 C₀(X, 𝕜)) C) hb
  obtain ⟨ν, ⟨hν, hnorm, htest⟩, -⟩ :=
    (WeakDual.toStrongDual φ).exists_unique_vectorMeasure_zeroAtInfty
  refine ⟨ν, s, hν, hnorm.trans_le ?_, hs, fun f ↦ ?_⟩
  · exact mem_closedBall_zero_iff.mp hφ
  · simpa only [Function.comp_apply, StrongDual.toWeakDual_apply,
      WeakDual.toStrongDual_apply, integralZeroAtInfty_apply, htest f] using
      WeakDual.tendsto_iff_forall_eval_tendsto.mp hlim f

/-- An `L¹`-bounded sequence of scalar densities admits a common subsequence converging on
all `C₀` tests to a finite scalar measure of regular variation bounded by the same constant. -/
theorem exists_subseq_tendsto_integral_mul_of_integral_norm_le
    {ρ : Measure X} (k : ℕ → X → 𝕜) (hk : ∀ n, Integrable (k n) ρ) {C : ℝ}
    (hC : ∀ n, ∫ x, ‖k n x‖ ∂ρ ≤ C) :
    ∃ (ν : VectorMeasure X 𝕜) (s : ℕ → ℕ),
      ν.variation.Regular ∧ ν.variation.real univ ≤ C ∧ StrictMono s ∧
      ∀ f : C₀(X, 𝕜), Tendsto (fun n ↦ ∫ x, f x * k (s n) x ∂ρ)
        atTop (𝓝 (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν])) := by
  obtain ⟨ν, s, hν, hnorm, hs, hlim⟩ :=
    exists_subseq_tendsto_integralZeroAtInfty_of_variation_le
      (fun n ↦ ρ.withDensityᵥ (k n)) (fun n ↦ by
        simpa only [Measure.variation_real_univ_withDensityᵥ (hk n)] using hC n)
  refine ⟨ν, s, hν, hnorm, hs, fun f ↦ ?_⟩
  exact (hlim f).congr fun n ↦ integral_mul_withDensityᵥ (hk (s n))

end MeasureTheory.VectorMeasure
