/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Basic
public import TauCeti.Probability.Martingale.OnCover
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Predictable scalar transforms of martingales on a cover

The scalar transform is again a martingale on a cover when the coefficient at each
positive time is predictable and essentially bounded. The bound can vary with time.
The initial coefficient need only be strongly measurable at the initial level.
For a finite horizon, almost everywhere predictable coefficients can first be replaced
by predictable representatives that vanish after the horizon.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §3.6 and §4.2, pp. 256–259, 300–301.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E 𝕜 : Type*}

/-- Coefficients that are almost everywhere strongly measurable at the preceding level
through time `n` have predictable representatives that vanish after `n`. The coefficient
at zero is represented at the initial level. -/
theorem exists_predictable_coefficients_ae_eq [TopologicalSpace 𝕜] [Zero 𝕜]
    {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m} {n : ℕ}
    {v : ℕ → Ω → 𝕜} (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ) :
    ∃ w : ℕ → Ω → 𝕜, (∀ j, StronglyMeasurable[F (j - 1)] (w j)) ∧
      (∀ j ≤ n, v j =ᵐ[μ] w j) ∧ ∀ j > n, w j = 0 := by
  let w (j : ℕ) := if hj : j ≤ n then (hv j hj).mk (v j) else 0
  refine ⟨w, fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · unfold w
    split_ifs with hj
    · exact (hv j hj).stronglyMeasurable_mk
    · exact stronglyMeasurable_zero
  · simpa only [w, dite_eq_left hj] using (hv j hj).ae_eq_mk
  · simp [w, hj.not_ge]

/-- A predictable scalar transform preserves the martingale property on a cover.
Only the positive-time coefficients need to be essentially bounded. Neither a uniform
bound in time nor global integrability of the path is required. -/
theorem MartingaleOnCover.scalarTransform [NormedRing 𝕜] [NormedSpace ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]
    [CompleteSpace E] {m : MeasurableSpace Ω} {μ : Measure Ω}
    {F : Filtration ℕ m} {f : ℕ → Ω → E} (hf : MartingaleOnCover f F μ)
    {v : ℕ → Ω → 𝕜} (hv : ∀ j, StronglyMeasurable[F (j - 1)] (v j))
    (hB : ∀ j, MemLp (v (j + 1)) ∞ μ) :
    MartingaleOnCover (scalarTransform v f) F μ := by
  have hw (j : ℕ) : StronglyMeasurable[F j] (v (j + 1)) := by simpa using hv (j + 1)
  let B := ContinuousLinearMap.lsmulReal 𝕜 E
  have h₀ := (hf.sigmaIntegrable (le_refl 0)).bilin_of_aestronglyMeasurable_left
    (F.le 0) B (hv 0).aestronglyMeasurable
  simp only [B, ContinuousLinearMap.lsmulReal_apply] at h₀
  rw [funext fun n ↦ funext (scalarTransform_apply v f n)]
  refine martingaleOnCover_sum_range (u := v 0 • f 0)
    (d := fun j ↦ v (j + 1) • (f (j + 1) - f j)) ((hv 0).smul (hf.stronglyAdapted 0)) h₀
    (fun j ↦ ((hw j).mono (F.mono j.le_succ)).smul
      ((hf.stronglyAdapted _).sub ((hf.stronglyAdapted j).mono (F.mono j.le_succ)))) ?_ ?_
  · intro j
    obtain ⟨A, hA, hU, hI⟩ := sigmaIntegrable_def.mp
      ((hf.sigmaIntegrable (Nat.zero_le (j + 1))).sub (hf.sigmaIntegrable (Nat.zero_le j)))
    rw [sigmaIntegrable_def]
    refine ⟨A, hA, hU, fun k ↦ ?_⟩
    simpa only [IntegrableOn, B, ContinuousLinearMap.lsmulReal_apply, Pi.smul_def'] using
      memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 ((hB j).restrict (A k))
        (memLp_one_iff_integrable.mpr (hI k)))
  · intro j
    have hσ := (hf.sigmaIntegrable j.le_succ).sub (hf.sigmaIntegrable (le_refl j))
    simpa only [B, ContinuousLinearMap.lsmulReal_apply, Pi.sub_apply, Pi.zero_apply,
      smul_zero, ← Pi.zero_def, Pi.smul_def'] using (hf.isRelativeCondExp_sub j.le_succ)
        |>.bilin_of_aestronglyMeasurable_left B (hw j).aestronglyMeasurable hσ

end TauCeti
