/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Zygmund.Little
public import TauCeti.Analysis.PDE.HeatKernel.Besov
import TauCeti.Topology.Order.Squeeze

/-!
# The heat flow of the cusp in Hölder–Zygmund spaces

Let `0 < α < 1` and let `u ∈ 𝒞^α = B^α_{∞,∞}` be represented by a bounded continuous function `f`
with `‖f x‖ = ‖x‖ ^ α` near `0`, such as the cusp truncated at height `1`. Its weighted blocks
`2^{jα} ‖Δⱼ u‖_∞` do not vanish at high frequency
(`TauCeti.BesovSpace.not_tendsto_rpow_mul_norm_block_of_eqOn_norm_rpow`), so the heat flow of `u`
stays a fixed distance away from it at all positive times, and so does every element of the little
Hölder–Zygmund space `c^α`.

## Main declarations

* `TauCeti.BesovSpace.exists_pos_forall_le_norm_heatSemigroup_sub_of_eqOn_norm_rpow`: there is
  `c > 0` with `‖e^{tΔ} u - u‖_{𝒞^α} ≥ c` for every `t > 0`, and with `‖u - v‖_{𝒞^α} ≥ c` for every
  `v ∈ 𝒞^α` whose weighted blocks vanish at high frequency, for instance every `v ∈ c^α`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.7.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped BoundedContinuousFunction ENNReal NNReal SchwartzMap Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

namespace BesovSpace

variable {φ : ContDiffBump (0 : E)}

/-- **The heat flow of the cusp stays a fixed distance away from it.** Let `0 < α < 1` and let
`u ∈ 𝒞^α` be represented by a bounded continuous function `f` with `‖f x‖ = ‖x‖ ^ α` near `0`,
such as the cusp truncated at height `1`. There is `c > 0` such that:

* `‖e^{tΔ} u - u‖_{𝒞^α} ≥ c` for every `t > 0`, although `e^{tΔ} u` lies in every `𝒞^{s'}`
  (`TemperedDistribution.MemBesov.heatSemigroup_of_ne_zero`);
* `‖u - v‖_{𝒞^α} ≥ c` for every `v ∈ 𝒞^α` whose weighted blocks `2^{jα} ‖Δⱼ v‖_∞` vanish at high
  frequency, for instance every `v` in the little Hölder–Zygmund space `c^α`
  (`TauCeti.BesovSpace.tendsto_rpow_mul_norm_block_of_mem_littleBesov`). -/
theorem exists_pos_forall_le_norm_heatSemigroup_sub_of_eqOn_norm_rpow [Nontrivial E] {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {u : BesovSpace F φ α ∞ ∞} {f : E →ᵇ F}
    (hf : (BoundedContinuousFunction.toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) {r : ℝ}
    (hr : 0 < r) (hfr : EqOn (fun x ↦ ‖f x‖) (fun x ↦ ‖x‖ ^ (α : ℝ)) (ball 0 r)) :
    ∃ c > 0, (∀ t : ℝ≥0, t ≠ 0 → c ≤ ‖heatSemigroup F φ α ∞ ∞ t u - u‖) ∧
      ∀ v : BesovSpace F φ α ∞ ∞,
        Tendsto (fun j : ℕ ↦ 2 ^ ((α : ℝ) * j) * ‖v.block j‖) atTop (𝓝 0) → c ≤ ‖u - v‖ := by
  obtain ⟨c, hc, hcu⟩ := exists_gt_frequently_le_of_not_tendsto
    (.of_forall fun j ↦ by positivity)
    (not_tendsto_rpow_mul_norm_block_of_eqOn_norm_rpow φ hα0 hα1 hf hr hfr)
  exact ⟨c, hc, fun t ht ↦ le_norm_heatSemigroup_sub_of_frequently_le hcu ht,
    fun v hv ↦ le_norm_sub_of_frequently_le hcu hv⟩

end BesovSpace

end TauCeti
