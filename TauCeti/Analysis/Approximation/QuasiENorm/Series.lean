/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Analysis.Approximation.QuasiENorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Approximation.QuasiENorm.AokiRolewicz

/-!
# Series in a quasi-normed group

Let `N` be a quasi-norm on `X` and let the partial sums of `g : ℕ → X` converge to `f`, in the
sense that `N (f - ∑ k < n, g k) → 0`. If `N` is a `ρ`-norm, the `ρ`-triangle inequality extends to
the series: `N f ^ ρ ≤ ∑ k, N (g k) ^ ρ`
(`TauCeti.QuasiENorm.IsRhoNorm.rpow_le_tsum_of_tendsto`). By the Aoki–Rolewicz theorem, every
quasi-norm with quasi-triangle constant at most `2 ^ (ρ⁻¹ - 1)` satisfies the same inequality up to
the factor `4 ^ ρ⁻¹` on `N f` (`TauCeti.QuasiENorm.le_mul_rpow_tsum_of_tendsto`). Iterating the
quasi-triangle inequality itself gives no such bound, since its constant grows with the number of
summands.

As elsewhere for `ℝ≥0∞`-valued quasi-norms, `X` carries no topology determined by `N`, and
convergence is stated through `N`.

## References

* N. J. Kalton, N. T. Peck and J. W. Roberts, *An F-space sampler*, London Math. Soc. Lecture
  Note Ser. 89, Cambridge University Press, 1984, Chapter 1.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TauCeti.QuasiENorm

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}
  {ρ : ℝ} {f : X} {g : ℕ → X}

/-- **The `ρ`-triangle inequality for series**: if the partial sums of `g` converge to `f` for a
`ρ`-norm `N`, then `N f ^ ρ ≤ ∑ k, N (g k) ^ ρ`. -/
theorem IsRhoNorm.rpow_le_tsum_of_tendsto (h : N.IsRhoNorm ρ) (hρ : 0 < ρ)
    (hf : Tendsto (fun n ↦ N (f - ∑ k ∈ Finset.range n, g k)) atTop (𝓝 0)) :
    N f ^ ρ ≤ ∑' k, N (g k) ^ ρ := by
  have hlim : Tendsto (fun n ↦ N (f - ∑ k ∈ Finset.range n, g k) ^ ρ + ∑' k, N (g k) ^ ρ) atTop
      (𝓝 (∑' k, N (g k) ^ ρ)) := by
    simpa [ENNReal.zero_rpow_of_pos hρ] using (hf.ennrpow_const ρ).add_const _
  refine ge_of_tendsto' hlim fun n ↦ ?_
  calc N f ^ ρ = N (f - ∑ k ∈ Finset.range n, g k + ∑ k ∈ Finset.range n, g k) ^ ρ := by
        rw [sub_add_cancel]
    _ ≤ N (f - ∑ k ∈ Finset.range n, g k) ^ ρ + N (∑ k ∈ Finset.range n, g k) ^ ρ :=
        h.rpow_add_le _ _
    _ ≤ _ := by
        gcongr
        exact (h.rpow_sum_le hρ _ g).trans (sum_le_tsum _)

/-- **The quasi-triangle inequality for series**: if the quasi-triangle constant of `N` is at most
`2 ^ (ρ⁻¹ - 1)` and the partial sums of `g` converge to `f` for `N`, then
`N f ≤ 4 ^ ρ⁻¹ (∑ k, N (g k) ^ ρ) ^ (1 / ρ)`. -/
theorem le_mul_rpow_tsum_of_tendsto (hK : (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1))
    (hf : Tendsto (fun n ↦ N (f - ∑ k ∈ Finset.range n, g k)) atTop (𝓝 0)) :
    N f ≤ 4 ^ ρ⁻¹ * (∑' k, N (g k) ^ ρ) ^ (1 / ρ) := by
  have hρ : 0 < ρ := inv_pos.1 (zero_lt_one.trans_le (N.one_le_inv_of_K_le hK))
  obtain ⟨N', hN', hle, hge⟩ := N.exists_isRhoNorm_le_le hK
  have hf' : Tendsto (fun n ↦ N' (f - ∑ k ∈ Finset.range n, g k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ ↦ zero_le)
      fun _ ↦ hle _
  refine (hge f).trans ?_
  gcongr
  rw [one_div, ENNReal.le_rpow_inv_iff hρ]
  refine (hN'.rpow_le_tsum_of_tendsto hρ hf').trans ?_
  gcongr with k
  exact hle (g k)

end TauCeti.QuasiENorm
