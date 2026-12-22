/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.SpectralMeasure
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.SpecificLimits.Cesaro.Density
import TauCeti.MeasureTheory.Group.Circle.Wiener

/-!
# Decay of the correlations of a linear isometry

Let `K` be a subspace of a complex inner product space `H` and `U` a linear isometry of `H`.
`LinearIsometry.tendsto_cesaro_norm_inner_pow_of_forall_mem` shows that if the spectral measures
of the vectors of `K` have no atoms, then `N⁻¹ ∑_{n < N} ‖⟪g, Uⁿ f⟫‖ → 0` for any `f, g ∈ K`.

This follows by polarization (`LinearMap.norm_inner_le_add`), which bounds `‖⟪g, A f⟫‖` by a
quarter of the sum of the correlations of `f ± g` and `f ± i g` with themselves; the same argument
along a filter rather than in Cesàro mean is `LinearMap.tendsto_inner_of_forall_mem`. Here
Wiener's lemma (`MeasureTheory.Measure.tendsto_average_norm_integral_pow_sq_zero_iff`) gives the
Cesàro decay of `‖⟪v, Uⁿ v⟫‖²` for an atomless spectral measure, and the square is removed by the
Cauchy-Schwarz inequality.

## References

* O. Sarig, *Lecture notes on ergodic theory*, 2023, Theorem 3.2, p. 91.
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If the correlations `⟪v, A i v⟫` of every `v ∈ K` tend to `0` along a family of averages, or
along a filter, so do the correlations of any two vectors of `K`. Here `L j a` is the average. -/
private theorem tendsto_norm_inner_of_forall_mem {ι κ : Type*} {l : Filter κ}
    (A : ι → H →ₗ[ℂ] H) {K : Submodule ℂ H} {L : κ → (ι → ℝ) → ℝ}
    (hL0 : ∀ j a, (∀ i, 0 ≤ a i) → 0 ≤ L j a) (hLmono : ∀ j a b, (∀ i, a i ≤ b i) → L j a ≤ L j b)
    (hLadd : ∀ j a b, L j (fun i ↦ a i + b i) = L j a + L j b)
    (hLdiv : ∀ j a, L j (fun i ↦ a i / 4) = L j a / 4)
    (h : ∀ v ∈ K, Tendsto (fun j ↦ L j fun i ↦ ‖⟪v, A i v⟫_ℂ‖) l (𝓝 0))
    {f g : H} (hf : f ∈ K) (hg : g ∈ K) :
    Tendsto (fun j ↦ L j fun i ↦ ‖⟪g, A i f⟫_ℂ‖) l (𝓝 0) := by
  have hIg := K.smul_mem Complex.I hg
  have hlim := ((((h _ (K.add_mem hf hg)).add (h _ (K.sub_mem hf hg))).add
    (h _ (K.add_mem hf hIg))).add (h _ (K.sub_mem hf hIg))).div_const 4
  simp only [add_zero, zero_div] at hlim
  refine squeeze_zero (fun j ↦ hL0 j _ fun i ↦ norm_nonneg _) (fun j ↦ ?_) hlim
  exact (hLmono j _ _ fun i ↦ (A i).norm_inner_le_add g f).trans_eq
    (by simp only [hLdiv, hLadd])

namespace LinearIsometry

variable (U : H →ₗᵢ[ℂ] H)

/-- If the spectral measures of the vectors of a subspace have no atoms, the correlations of any two
of its vectors tend to `0` in Cesàro mean. -/
theorem tendsto_cesaro_norm_inner_pow_of_forall_mem {K : Submodule ℂ H}
    (h : ∀ v ∈ K, ∀ z, U.spectralMeasure v {z} = 0) {f g : H} (hf : f ∈ K) (hg : g ∈ K) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖⟪g, (U ^ n) f⟫_ℂ‖) atTop (𝓝 0) := by
  refine tendsto_norm_inner_of_forall_mem (fun n ↦ (U ^ n).toLinearMap)
    (l := atTop) (L := fun (N : ℕ) a ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n)
    (fun N a ha ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ ha n))
    (fun N a b hab ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hab n) (by positivity))
    (fun N a b ↦ by rw [Finset.sum_add_distrib, mul_add])
    (fun N a ↦ by rw [← Finset.sum_div, mul_div_assoc]) (fun v hv ↦ ?_) hf hg
  have hW := (Measure.tendsto_average_norm_integral_pow_sq_zero_iff (U.spectralMeasure v)).2
    (h v hv)
  simp only [integral_pow_spectralMeasure] at hW
  simpa only [abs_norm, coe_toLinearMap] using TauCeti.tendsto_cesaro_abs_of_tendsto_cesaro_sq hW

end LinearIsometry
