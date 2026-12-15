/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.ZeroAtInfty
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ClusterPt

/-!
# Weak-* limits of uniformly bounded scalar measures

A family of real or complex measures with eventually bounded total variation has a limit
against all `C₀` tests along one nontrivial refinement of the original filter. The limit has
regular variation and retains the same bound. No tightness assumption is needed: mass may
escape to infinity, since the tests vanish there.

In particular, uniformly `L¹`-bounded integrable kernels have such a limiting scalar measure.
This is the compactness step in representing translation-invariant `L¹` operators by measures:
one applies the operator to a contractive approximate identity and extracts a common limit
for all continuous tests vanishing at infinity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.

The proof combines Mathlib's `WeakDual.isCompact_closedBall` with
`StrongDual.exists_unique_vectorMeasure_zeroAtInfty`.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ZeroAtInfty

namespace MeasureTheory.VectorMeasure

variable {X 𝕜 ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜]

/-- An eventually variation-bounded family of scalar measures has a common `C₀` limit
along a nontrivial finer filter, with regular variation bounded by the same constant.
The input measures need not be regular. -/
theorem exists_tendsto_integralZeroAtInfty_of_variation_le
    (μ : ι → VectorMeasure X 𝕜) (l : Filter ι) [NeBot l] {C : ℝ}
    (hC : ∀ᶠ i in l, (μ i).variation.real univ ≤ C) :
    ∃ (ν : VectorMeasure X 𝕜) (l' : Filter ι),
      ν.variation.Regular ∧ ν.variation.real univ ≤ C ∧ l' ≤ l ∧ NeBot l' ∧
      ∀ f : C₀(X, 𝕜), Tendsto (fun i ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ i])
        l' (𝓝 (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν])) := by
  let u : ι → WeakDual 𝕜 C₀(X, 𝕜) := fun i ↦ (μ i).integralZeroAtInfty.toWeakDual
  have hball : ∀ᶠ i in l,
      u i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) C := by
    filter_upwards [hC] with i hi
    simpa only [Set.mem_preimage, u, StrongDual.toStrongDual_toWeakDual] using
      (mem_closedBall_zero_iff (a := (μ i).integralZeroAtInfty)).mpr
        ((μ i).norm_integralZeroAtInfty_le.trans hi)
  obtain ⟨φ, hφ, hcluster⟩ := (WeakDual.isCompact_closedBall
    (0 : StrongDual 𝕜 C₀(X, 𝕜)) C).exists_mapClusterPt_of_frequently hball.frequently
  let l' := comap u (𝓝 φ) ⊓ l
  have hl' : NeBot l' := neBot_inf_comap_iff_map'.mpr hcluster
  have hlim : Tendsto u l' (𝓝 φ) := tendsto_comap.mono_left inf_le_left
  obtain ⟨ν, ⟨hν, hnorm, htest⟩, -⟩ :=
    φ.toStrongDual.exists_unique_vectorMeasure_zeroAtInfty
  refine ⟨ν, l', hν, ?_, inf_le_right, hl', fun f ↦ ?_⟩
  · rw [hnorm]
    exact mem_closedBall_zero_iff.mp hφ
  · simpa only [u, StrongDual.toWeakDual_apply, WeakDual.toStrongDual_apply,
      integralZeroAtInfty_apply, htest f] using
      (WeakDual.tendsto_iff_forall_eval_tendsto.mp hlim f)

/-- Uniformly `L¹`-bounded integrable scalar kernels have a common limiting finite measure on
all `C₀` tests. The same nontrivial refinement works for every test function, and the total
variation of the limiting measure is at most the eventual `L¹` bound. -/
theorem exists_tendsto_integral_mul_of_integral_norm_le
    {ρ : Measure X} (k : ι → X → 𝕜) (hk : ∀ i, Integrable (k i) ρ)
    (l : Filter ι) [NeBot l] {C : ℝ}
    (hC : ∀ᶠ i in l, ∫ x, ‖k i x‖ ∂ρ ≤ C) :
    ∃ (ν : VectorMeasure X 𝕜) (l' : Filter ι),
      ν.variation.Regular ∧ ν.variation.real univ ≤ C ∧ l' ≤ l ∧ NeBot l' ∧
      ∀ f : C₀(X, 𝕜), Tendsto (fun i ↦ ∫ x, f x * k i x ∂ρ)
        l' (𝓝 (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν])) := by
  have hv : ∀ i, (ρ.withDensityᵥ (k i)).variation.real univ = ∫ x, ‖k i x‖ ∂ρ := by
    intro i
    rw [Measure.variation_withDensityᵥ (hk i), measureReal_def,
      MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_norm_eq_lintegral_eNorm (hk i).aestronglyMeasurable]
  obtain ⟨ν, l', hν, hnorm, hle, hne, hlim⟩ :=
    exists_tendsto_integralZeroAtInfty_of_variation_le (fun i ↦ ρ.withDensityᵥ (k i)) l
      (by simpa only [hv] using hC)
  refine ⟨ν, l', hν, hnorm, hle, hne, fun f ↦ ?_⟩
  simpa only [integral_mul_withDensityᵥ (hk _)] using hlim f

end MeasureTheory.VectorMeasure
