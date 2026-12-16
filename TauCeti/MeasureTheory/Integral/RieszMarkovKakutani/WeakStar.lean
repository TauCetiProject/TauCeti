/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.ZeroAtInfty
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
public import TauCeti.Analysis.Normed.Module.Dual.ClusterPt

/-!
# Weak-* limits of uniformly bounded scalar measures

A family of real or complex measures with eventually bounded total variation has a limit
against all `C₀` tests along one nontrivial refinement of the original filter. The limit has
regular variation and retains the same bound. No tightness assumption is needed: mass may
escape to infinity, since the tests vanish there.

In particular, eventually integrable, uniformly `L¹`-bounded kernels have such a limiting scalar
measure. This is the compactness step in representing translation-invariant `L¹` operators by
measures:
one applies the operator to a contractive approximate identity and extracts a common limit
for all continuous tests vanishing at infinity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.

The proof combines `Ultrafilter.exists_tendsto_toWeakDual` with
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
  obtain ⟨φ, hφ, hlim⟩ := (Ultrafilter.of l).exists_tendsto_toWeakDual
    (fun i ↦ (μ i).integralZeroAtInfty)
    ((hC.mono fun i hi ↦ (μ i).norm_integralZeroAtInfty_le.trans hi).filter_mono
      (Ultrafilter.of_le l))
  obtain ⟨ν, ⟨hν, hnorm, htest⟩, -⟩ := φ.exists_unique_vectorMeasure_zeroAtInfty
  refine ⟨ν, Ultrafilter.of l, hν, ?_, Ultrafilter.of_le l, inferInstance, fun f ↦ ?_⟩
  · exact hnorm.trans_le hφ
  · simpa only [StrongDual.toWeakDual_apply, integralZeroAtInfty_apply, htest f] using
      (WeakDual.tendsto_iff_forall_eval_tendsto.mp hlim f)

/-- Eventually integrable, uniformly `L¹`-bounded scalar kernels have a common limiting finite
measure on all `C₀` tests. The same nontrivial refinement works for every test function, and the
total variation of the limiting measure is at most the eventual `L¹` bound. -/
theorem exists_tendsto_integral_mul_of_integral_norm_le
    {ρ : Measure X} (k : ι → X → 𝕜) (l : Filter ι) [NeBot l]
    (hk : ∀ᶠ i in l, Integrable (k i) ρ) {C : ℝ}
    (hC : ∀ᶠ i in l, ∫ x, ‖k i x‖ ∂ρ ≤ C) :
    ∃ (ν : VectorMeasure X 𝕜) (l' : Filter ι),
      ν.variation.Regular ∧ ν.variation.real univ ≤ C ∧ l' ≤ l ∧ NeBot l' ∧
      ∀ f : C₀(X, 𝕜), Tendsto (fun i ↦ ∫ x, f x * k i x ∂ρ)
        l' (𝓝 (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν])) := by
  obtain ⟨ν, l', hν, hnorm, hle, hne, hlim⟩ :=
    exists_tendsto_integralZeroAtInfty_of_variation_le (fun i ↦ ρ.withDensityᵥ (k i)) l
      (by
        filter_upwards [hk, hC] with i hi hCi
        simpa only [Measure.variation_real_univ_withDensityᵥ hi] using hCi)
  refine ⟨ν, l', hν, hnorm, hle, hne, fun f ↦ ?_⟩
  apply (hlim f).congr'
  filter_upwards [hk.filter_mono hle] with i hi
  exact integral_mul_withDensityᵥ hi

end MeasureTheory.VectorMeasure
