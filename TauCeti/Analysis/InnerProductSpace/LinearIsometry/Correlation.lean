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

Let `K` be a subspace of a complex inner product space `H`. This file passes from the decay of the
correlations `⟪v, A v⟫` of the vectors `v ∈ K` with themselves to the decay of the correlations
`⟪g, A f⟫` of any two vectors `f, g ∈ K`:

* `LinearIsometry.tendsto_cesaro_norm_inner_pow_of_forall_mem`: for a linear isometry `U` of `H`,
  if the spectral measures of the vectors of `K` have no atoms, `N⁻¹ ∑_{n < N} ‖⟪g, Uⁿ f⟫‖ → 0`;
* `LinearMap.tendsto_inner_of_forall_mem`: for any family `A i` of linear maps of `H` and any
  filter on the indices, if `⟪v, A i v⟫ → 0` for every `v ∈ K`, then `⟪g, A i f⟫ → 0`.

Both follow by polarization (`LinearMap.norm_inner_le_add`), which bounds `‖⟪g, A f⟫‖` by a
quarter of the sum of the correlations of `f ± g` and `f ± i g` with themselves. For the first,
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

/-- If the correlations of the vectors of a subspace with themselves under a family of linear maps
tend to `0` along a filter, so do the correlations of any two of its vectors. -/
theorem LinearMap.tendsto_inner_of_forall_mem {ι : Type*} {l : Filter ι} (A : ι → H →ₗ[ℂ] H)
    {K : Submodule ℂ H} (h : ∀ v ∈ K, Tendsto (fun i ↦ ⟪v, A i v⟫_ℂ) l (𝓝 0)) {f g : H}
    (hf : f ∈ K) (hg : g ∈ K) : Tendsto (fun i ↦ ⟪g, A i f⟫_ℂ) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| tendsto_norm_inner_of_forall_mem A
    (L := fun i a ↦ a i) (fun i _ ha ↦ ha i) (fun i _ _ hab ↦ hab i) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun v hv ↦ tendsto_zero_iff_norm_tendsto_zero.1 (h v hv)) hf hg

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
