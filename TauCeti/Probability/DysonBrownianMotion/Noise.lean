/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Directional
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Mutual variation of directional Brownian noise

Polarizing `IsPreBrownian.tendstoInMeasure_quadraticSum_inner` gives
`IsPreBrownian.tendstoInMeasure_sum_mul_inner_sub`, the mutual bracket as a limit in probability
of cross-increment sums.
-/

public section

open Filter MeasureTheory
open scoped NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability.IsPreBrownian

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω} {W : ℝ≥0 → Ω → E}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {δ : ι → ℝ}

/-- For vector pre-Brownian motion `W`, the cross-increment sums of `⟪u, W⟫` and `⟪v, W⟫`
converge in probability to `⟪u, v⟫ * (b - a)` along any vanishing-mesh family of nondecreasing
grids from `a` to `b`. In particular the mutual variation on `[0, t]` is `⟪u, v⟫ * t`;
neither direction needs to be normalized. -/
theorem tendstoInMeasure_sum_mul_inner_sub (hW : IsPreBrownian W P) (u v : E)
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ i : Fin (N k),
      ⟪u, W (grid k i.succ) ω - W (grid k i.castSucc) ω⟫ *
      ⟪v, W (grid k i.succ) ω - W (grid k i.castSucc) ω⟫) l
      (fun _ ↦ ⟪u, v⟫ * ((b : ℝ) - a)) := by
  have hadd := hW.tendstoInMeasure_quadraticSum_inner (u + v) ht ha hb hmesh hδ
  have hsub := hW.tendstoInMeasure_quadraticSum_inner (u - v) ht ha hb hmesh hδ
  have hpolar :
      (fun k ω ↦ (1 / 4 : ℝ) •
        (quadraticSum (fun t ω ↦ ⟪u + v, W t ω⟫) (grid k) ω -
          quadraticSum (fun t ω ↦ ⟪u - v, W t ω⟫) (grid k) ω)) =
        (fun k ω ↦ ∑ i : Fin (N k),
          ⟪u, W (grid k i.succ) ω - W (grid k i.castSucc) ω⟫ *
          ⟪v, W (grid k i.succ) ω - W (grid k i.castSucc) ω⟫) := by
    funext k ω
    simp only [quadraticSum_def, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
      inner_add_left, inner_sub_left, inner_sub_right]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlimit : (1 / 4 : ℝ) •
      (‖u + v‖ ^ 2 * ((b : ℝ) - a) - ‖u - v‖ ^ 2 * ((b : ℝ) - a)) =
        ⟪u, v⟫ * ((b : ℝ) - a) := by
    rw [smul_eq_mul, norm_add_sq_real, norm_sub_sq_real]
    ring
  simpa only [hpolar, hlimit] using (hadd.sub hsub).const_smul (1 / 4 : ℝ)

end TauCeti.Probability.IsPreBrownian
