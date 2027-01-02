/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.Statistic
public import TauCeti.Statistics.Asymptotic.UStatistics.InnerKernel
import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.Bounds

/-!
# The limit law of the unbiased MMD statistic

Let `k` be a positive-definite kernel on `X` with canonical feature map `Φ`, and let `m_P`, `m_Q`
be the mean embeddings of two probability measures `P` and `Q`. The unbiased statistic `mmdU k n`
of `n` independent pairs `(xᵢ, yᵢ)` with law `P ⊗ Q` is the U-statistic of the inner products of the
feature differences `Φ xᵢ - Φ yᵢ`. If `Φ` is integrable under `P` and `Q`, these differences have
mean `Δ = m_P - m_Q`, and the statistic has mean `MMD(P, Q) ^ 2 = ‖Δ‖ ^ 2` for `n ≥ 2`. If `Φ` is
square integrable under `P` and `Q`, that is, if `Φ` is almost everywhere strongly measurable and
`x ↦ k x x` is integrable (see `Matrix.PosSemidef.memLp_two_kolmogorovFeature_iff`), then

`√n (mmdU - MMD(P, Q) ^ 2) → N(0, 4 Var_P ⟪Φ, Δ⟫ + 4 Var_Q ⟪Φ, Δ⟫)`

in distribution. For `m_P = m_Q`, in particular for `P = Q`, the limit is the point mass at `0`; the
statistic is then of order `1 / n`, and its limit law on that scale is not treated here.

## Main results

* `Matrix.PosSemidef.tendstoInDistribution_mmdU_alternative`: the limit law for square integrable
  `Φ`, in particular for a continuous kernel with bounded diagonal on a second-countable
  space with measurable open sets.

## References

* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf and A. Smola, *A kernel two-sample test*,
  J. Mach. Learn. Res. 13 (2012), 723–773.
-/

public section

noncomputable section

open TauCeti MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace

namespace Matrix.PosSemidef

variable {X : Type*} {k : X → X → ℝ}

variable [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **The limit law of the unbiased MMD statistic.** Let the feature map `Φ` be square integrable
under `P` and `Q`, and let `Δ = m_P - m_Q`. For `n` independent pairs with law `P ⊗ Q`,
`√n (MMDᵤ² - MMD(P, Q) ^ 2) → N(0, 4 Var_P ⟪Φ, Δ⟫ + 4 Var_Q ⟪Φ, Δ⟫)` in distribution. If the
variance is `0`, in particular if `m_P = m_Q`, the limit is the point mass at `0`.

On a second-countable space with measurable open sets, a continuous kernel with `k x x ≤ C`
satisfies both hypotheses by `Matrix.PosSemidef.memLp_kolmogorovFeature_of_le`. -/
theorem tendstoInDistribution_mmdU_alternative (hk : Matrix.PosSemidef k)
    (hP : MemLp hk.kolmogorovFeature 2 P) (hQ : MemLp hk.kolmogorovFeature 2 Q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (4 * (Var[fun x ↦ ⟪hk.kolmogorovFeature x,
          hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q⟫_ℝ; P] +
        Var[fun x ↦ ⟪hk.kolmogorovFeature x,
          hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q⟫_ℝ; Q])).toNNReal) μ) :
    TendstoInDistribution (fun (n : ℕ) z ↦ √n * (mmdU k n z - hk.mmd P Q ^ 2)) atTop Z
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P.prod Q) μ := by
  have hmean := (hk.kernelMeanEmbedding_sub_eq_integral (isCoupling_prod P Q)
    (hP.integrable one_le_two) (hQ.integrable one_le_two)).symm
  have hψ : MemLp (fun z : X × X ↦ hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2) 2
      (P.prod Q) := (hP.comp_fst Q).sub (hQ.comp_snd P)
  have hvar (f : hk.KolmogorovSpace) :
      Var[fun z ↦ ⟪hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2, f⟫_ℝ; P.prod Q] =
        Var[fun x ↦ ⟪hk.kolmogorovFeature x, f⟫_ℝ; P] +
          Var[fun x ↦ ⟪hk.kolmogorovFeature x, f⟫_ℝ; Q] := by
    have h := variance_add_prod (hP.inner_const f) (hQ.inner_const f).neg
    simp only [Pi.neg_apply, ← sub_eq_add_neg, ← inner_sub_left, variance_neg] at h
    exact h
  have h := hψ.tendstoInDistribution_uStatistic_inner (μ := μ) (Z := Z) (by rwa [hmean, hvar])
  simpa only [hk.mmdU_eq_uStatistic_inner, mmd_def, hmean] using h

end Matrix.PosSemidef
