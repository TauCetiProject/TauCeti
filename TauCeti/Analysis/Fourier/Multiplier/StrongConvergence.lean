/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Normed.Operator.Dense
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Strong convergence from agreement on compact frequency sets

Inverse Fourier transforms of compactly supported Schwartz frequency data are dense in
Bochner `Lᵖ` for finite `p ≥ 1`. Consequently a uniformly bounded family of Fourier
multiplier realizations converges strongly if its symbols eventually agree with the limit
symbol on each compact frequency set. This applies to expanding sharp frequency cutoffs,
where the agreement is exact once the cutoff contains the frequency support.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace SchwartzMap

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Inverse transforms of compactly supported Schwartz frequency data form a dense subset
of Bochner `Lᵖ` at every finite exponent at least one. -/
theorem dense_image_fourierInv_toLp_hasCompactSupport (hp : p ≠ ∞) :
    Dense ((fun φ : 𝓢(V, X) ↦ (𝓕⁻ φ).toLp p volume) ''
      {φ : 𝓢(V, X) | HasCompactSupport (φ : V → X)}) := by
  have hd : DenseRange (fun φ : 𝓢(V, X) ↦ (𝓕⁻ φ).toLp p volume) :=
    (denseRange_toLpCLM (F := X) hp).comp
      (fourierCLE ℂ 𝓢(V, X)).symm.surjective.denseRange (toLpCLM ℝ X p volume).continuous
  exact hd.dense_image (by fun_prop) dense_hasCompactSupport

end SchwartzMap

namespace ContinuousLinearMap

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Uniformly bounded full-core Fourier multiplier realizations converge strongly when
their symbols eventually agree with the limit symbol on every compact frequency set.
The parameter may tend along any filter. -/
theorem tendsto_apply_of_fourier_eventuallyEq_on_isCompact {ι : Type*} {l : Filter ι}
    {m : ι → V → X →L[ℂ] Y} {m₀ : V → X →L[ℂ] Y}
    {T : ι → Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)}
    {T₀ : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)}
    (hp : p ≠ ∞) {C : ℝ} (hbound : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (hT : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T i (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m i ξ (a ξ)))
    (hT₀ : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T₀ (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m₀ ξ (a ξ)))
    (hm : ∀ K : Set V, IsCompact K → ∀ᶠ i in l, Set.EqOn (m i) m₀ K)
    (f : Lp X p (volume : Measure V)) :
    Tendsto (fun i ↦ T i f) l (𝓝 (T₀ f)) := by
  refine tendsto_apply_of_dense
    (SchwartzMap.dense_image_fourierInv_toLp_hasCompactSupport hp) hbound ?_ f
  rintro _ ⟨φ, hφ, rfl⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hφp : MemLp (𝓕⁻ (φ : V → X)) p volume := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ φ).memLp p hp0 volume
  have hinput : hφp.toLp (𝓕⁻ (φ : V → X)) = (𝓕⁻ φ).toLp p volume := by
    apply Lp.ext
    exact hφp.coeFn_toLp.trans (by
      rw [← SchwartzMap.fourierInv_coe]
      exact ((𝓕⁻ φ).coeFn_toLp hp0 volume).symm)
  apply tendsto_const_nhds.congr'
  filter_upwards [hm (tsupport (φ : V → X)) hφ] with i hi
  have heq : (fun ξ ↦ m i ξ (φ ξ)) = fun ξ ↦ m₀ ξ (φ ξ) := by
    funext ξ
    by_cases hξ : ξ ∈ tsupport (φ : V → X)
    · rw [hi hξ]
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  apply Eq.symm
  apply Lp.ext
  rw [← hinput]
  exact (hT i φ φ.integrable hφp).trans (heq ▸ (hT₀ φ φ.integrable hφp).symm)

end ContinuousLinearMap
