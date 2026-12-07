/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Quadratic and cross-increment sums of Brownian projections

`IsPreBrownian.tendstoInMeasure_quadraticSum_inner` scales the scalar Brownian quadratic-sum
limit to a projection onto an arbitrary vector using
`IsPreBrownian.isPreBrownianReal_norm_inv_mul_inner`.
`IsPreBrownian.tendstoInMeasure_covariationSum_inner` gives the cross-increment limit for two
projections by `tendstoInMeasure_covariationSum`.
-/

public section

open Filter MeasureTheory
open scoped NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability.IsPreBrownian

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω} {W : ℝ≥0 → Ω → E}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {δ : ι → ℝ}

/-- The quadratic sums of `⟪u, W⟫` converge in probability to `‖u‖ ^ 2 * (b - a)`
along any vanishing-mesh family of nondecreasing grids from `a` to `b`. -/
theorem tendstoInMeasure_quadraticSum_inner (hW : IsPreBrownian W P) (u : E)
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ quadraticSum (fun t ω ↦ ⟪u, W t ω⟫) (grid k)) l
      (fun _ ↦ ‖u‖ ^ 2 * ((b : ℝ) - a)) := by
  by_cases hu : u = 0
  · subst u
    simpa only [inner_zero_left, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, quadraticSum_def, norm_zero, zero_mul] using
      (tendstoInMeasure_const (μ := P) (l := l) (fun _ : Ω ↦ (0 : ℝ)))
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hB := hW.isPreBrownianReal_norm_inv_mul_inner hu
  have hscaled :
      (fun k ω ↦ ‖u‖ ^ 2 • quadraticSum (fun t ω ↦ ‖u‖⁻¹ * ⟪u, W t ω⟫) (grid k) ω) =
        (fun k ↦ quadraticSum (fun t ω ↦ ⟪u, W t ω⟫) (grid k)) := by
    funext k ω
    simp only [quadraticSum_def, smul_eq_mul, Finset.mul_sum, ← mul_sub, mul_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  have h := (hB.tendstoInMeasure_quadraticSum ht ha hb hmesh hδ).const_smul (‖u‖ ^ 2)
  rw [hscaled] at h
  exact h

/-- The cross-increment sums of `⟪u, W⟫` and `⟪v, W⟫` converge in probability to
`⟪u, v⟫ * (b - a)` along nondecreasing grids from `a` to `b` with vanishing mesh. -/
theorem tendstoInMeasure_covariationSum_inner (hW : IsPreBrownian W P) (u v : E)
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ covariationSum (fun t ω ↦ ⟪u, W t ω⟫)
      (fun t ω ↦ ⟪v, W t ω⟫) (grid k)) l (fun _ ↦ ⟪u, v⟫ * ((b : ℝ) - a)) := by
  have hadd := hW.tendstoInMeasure_quadraticSum_inner (u + v) ht ha hb hmesh hδ
  have hsub := hW.tendstoInMeasure_quadraticSum_inner (u - v) ht ha hb hmesh hδ
  simp only [inner_add_left, inner_sub_left] at hadd hsub
  have hlimit : (1 / 4 : ℝ) *
      (‖u + v‖ ^ 2 * ((b : ℝ) - a) - ‖u - v‖ ^ 2 * ((b : ℝ) - a)) =
        ⟪u, v⟫ * ((b : ℝ) - a) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  simpa only [hlimit] using tendstoInMeasure_covariationSum hadd hsub

end TauCeti.Probability.IsPreBrownian
