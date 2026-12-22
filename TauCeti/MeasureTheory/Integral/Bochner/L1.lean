/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence in `L¹` through representatives

The distance of two elements of `L¹(μ)` is the integral of the pointwise distance of their
representatives (`MeasureTheory.L1.dist_eq_integral_dist`). So if `F i → G` in `L¹(μ)`, and
functions `f i` and `g` represent `F i`, for `i` large, and `G`, then `∫ ‖f i - g‖ dμ → 0`
(`TauCeti.tendsto_integral_norm_sub_of_tendsto_L1`). This is how convergence of `L¹`-valued
integrals, computed in `L¹`, is read off for concrete integrands, such as the Green potentials of
mollified Riesz measures. Almost everywhere convergence of the representatives along a subsequence
follows likewise from `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`,
`MeasureTheory.TendstoInMeasure.congr'` and `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`.

## Main declarations

* `TauCeti.tendsto_integral_norm_sub_of_tendsto_L1`: convergence in `L¹` gives
  `∫ ‖f i - g‖ dμ → 0` for representatives `f i` and `g`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti

/-- **Convergence in `L¹` through representatives.** If `F i → G` in `L¹(μ)`, `F i = f i` almost
everywhere for `i` large and `G = g` almost everywhere, then `∫ ‖f i - g‖ dμ → 0`. -/
theorem tendsto_integral_norm_sub_of_tendsto_L1 {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {F : ι → α →₁[μ] E} {G : α →₁[μ] E}
    {f : ι → α → E} {g : α → E} (hFG : Tendsto F l (𝓝 G)) (hf : ∀ᶠ i in l, F i =ᵐ[μ] f i)
    (hg : G =ᵐ[μ] g) :
    Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0) := by
  refine (tendsto_iff_dist_tendsto_zero.1 hFG).congr' ?_
  filter_upwards [hf] with i hi
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [hi, hg] with x h₁ h₂
  rw [h₁, h₂, dist_eq_norm]

end TauCeti
