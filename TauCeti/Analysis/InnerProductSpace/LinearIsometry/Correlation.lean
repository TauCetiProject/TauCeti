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

Let `U` be a linear isometry of a complex inner product space `H` and `K` a subspace of `H`. This
file passes from the decay of the correlations `⟪v, Uⁿ v⟫` of the vectors `v ∈ K` with themselves
to the decay of the correlations `⟪g, Uⁿ f⟫` of any two vectors `f, g ∈ K`:

* `LinearIsometry.tendsto_cesaro_norm_inner_pow_of_forall_mem`: if the spectral measures of the
  vectors of `K` have no atoms, `N⁻¹ ∑_{n < N} ‖⟪g, Uⁿ f⟫‖ → 0`;
* `LinearIsometry.tendsto_inner_pow_of_forall_mem`: if `⟪v, Uⁿ v⟫ → 0` for every `v ∈ K`, then
  `⟪g, Uⁿ f⟫ → 0`.

Both follow by polarization (`LinearMap.norm_inner_le_add`), which bounds `‖⟪g, Uⁿ f⟫‖` by a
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

namespace LinearIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H)

/-- If the correlations `⟪v, Uⁿ v⟫` of every `v ∈ K` tend to `0` along a sequence of averages, or
along `n → ∞`, so do the correlations of any two vectors of `K`. Here `L N a` is the average. -/
private theorem tendsto_norm_inner_pow_of_forall_mem {K : Submodule ℂ H} {L : ℕ → (ℕ → ℝ) → ℝ}
    (hL0 : ∀ N a, (∀ n, 0 ≤ a n) → 0 ≤ L N a) (hLmono : ∀ N a b, (∀ n, a n ≤ b n) → L N a ≤ L N b)
    (hLadd : ∀ N a b, L N (fun n ↦ a n + b n) = L N a + L N b)
    (hLdiv : ∀ N a, L N (fun n ↦ a n / 4) = L N a / 4)
    (h : ∀ v ∈ K, Tendsto (fun N ↦ L N fun n ↦ ‖⟪v, (U ^ n) v⟫_ℂ‖) atTop (𝓝 0))
    {f g : H} (hf : f ∈ K) (hg : g ∈ K) :
    Tendsto (fun N ↦ L N fun n ↦ ‖⟪g, (U ^ n) f⟫_ℂ‖) atTop (𝓝 0) := by
  have hIg := K.smul_mem Complex.I hg
  have hlim := ((((h _ (K.add_mem hf hg)).add (h _ (K.sub_mem hf hg))).add
    (h _ (K.add_mem hf hIg))).add (h _ (K.sub_mem hf hIg))).div_const 4
  simp only [add_zero, zero_div] at hlim
  refine squeeze_zero (fun N ↦ hL0 N _ fun n ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  exact (hLmono N _ _ fun n ↦ (U ^ n).toLinearMap.norm_inner_le_add g f).trans_eq
    (by simp only [hLdiv, hLadd, coe_toLinearMap])

/-- If the spectral measures of the vectors of a subspace have no atoms, the correlations of any two
of its vectors tend to `0` in Cesàro mean. -/
theorem tendsto_cesaro_norm_inner_pow_of_forall_mem {K : Submodule ℂ H}
    (h : ∀ v ∈ K, ∀ z, U.spectralMeasure v {z} = 0) {f g : H} (hf : f ∈ K) (hg : g ∈ K) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖⟪g, (U ^ n) f⟫_ℂ‖) atTop (𝓝 0) := by
  refine tendsto_norm_inner_pow_of_forall_mem U
    (L := fun N a ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n)
    (fun N a ha ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ ha n))
    (fun N a b hab ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hab n) (by positivity))
    (fun N a b ↦ by rw [Finset.sum_add_distrib, mul_add])
    (fun N a ↦ by rw [← Finset.sum_div, mul_div_assoc]) (fun v hv ↦ ?_) hf hg
  have hW := (Measure.tendsto_average_norm_integral_pow_sq_zero_iff (U.spectralMeasure v)).2
    (h v hv)
  simp only [integral_pow_spectralMeasure] at hW
  simpa only [abs_norm] using TauCeti.tendsto_cesaro_abs_of_tendsto_cesaro_sq hW

/-- If the correlations of the vectors of a subspace with themselves tend to `0`, so do the
correlations of any two of its vectors. -/
theorem tendsto_inner_pow_of_forall_mem {K : Submodule ℂ H}
    (h : ∀ v ∈ K, Tendsto (fun n : ℕ ↦ ⟪v, (U ^ n) v⟫_ℂ) atTop (𝓝 0)) {f g : H} (hf : f ∈ K)
    (hg : g ∈ K) : Tendsto (fun n : ℕ ↦ ⟪g, (U ^ n) f⟫_ℂ) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| tendsto_norm_inner_pow_of_forall_mem U
    (L := fun n a ↦ a n) (fun n _ ha ↦ ha n) (fun n _ _ hab ↦ hab n) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun v hv ↦ tendsto_zero_iff_norm_tendsto_zero.1 (h v hv)) hf hg

end LinearIsometry
