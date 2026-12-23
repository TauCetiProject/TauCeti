/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Young

/-!
# Young's inequality for the derivative of a convolution

Convolution with a fixed compactly supported `C¹` kernel `f` gains one derivative on `Lᵖ`: since
the derivative falls on the kernel, `D(f ⋆[L] g) = Df ⋆ g`
(`HasCompactSupport.fderiv_convolution_left`), and `‖D(f ⋆[L] g)‖_p ≤ ‖L‖ ‖Df‖₁ ‖g‖_p`
(`HasCompactSupport.eLpNorm_fderiv_convolution_left_le`). So mollification with a fixed kernel
turns convergence in `Lᵖ` into convergence in `W^{1,p}`. The constant is finite, so
`g ↦ D(f ⋆[L] g)` is bounded on `Lᵖ`
(`HasCompactSupport.exists_eLpNorm_fderiv_convolution_left_le`). For a smooth kernel the same
argument applies to derivatives of every order: each derivative of `f ⋆[L] g` lies in `Lᵖ`
(`HasCompactSupport.memLp_iteratedFDeriv_convolution_left`).

Without compact support, the derivative can instead fall on a bounded `C¹` factor `g` with bounded
derivative when the other factor `f` is integrable: `D(f ⋆[L] g) = f ⋆ Dg`
(`hasFDerivAt_convolution_right_of_integrable_of_bounded`), by the argument of Mathlib's
`HasCompactSupport.hasFDerivAt_convolution_right` with the integrable factor dominating the
difference quotients. This applies to Gaussian-smoothed densities, which are bounded with bounded
gradient but not compactly supported.
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution ENNReal NNReal

variable {G E E' F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E →L[ℝ] E' →L[ℝ] F) {f : G → E} {p : ℝ≥0∞}

/-- **The derivative of a convolution falls on the kernel.** If `f` is `C¹` with compact support
and `g` is locally integrable, then `D(f ⋆[L] g) = Df ⋆[L'] g`, where `L' a b v = L (a v) b`. -/
theorem HasCompactSupport.fderiv_convolution_left {g : G → E'} (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) (hg : LocallyIntegrable g μ) :
    fderiv ℝ (f ⋆[L, μ] g) = fderiv ℝ f ⋆[L.precompL G, μ] g :=
  funext fun x ↦ (hfc.hasFDerivAt_convolution_left L hf hg x).fderiv

/-- **Young's inequality for the derivative of a convolution.** If `f` is `C¹` with compact support
and `g ∈ Lᵖ`, `1 ≤ p ≤ ∞`, then `‖D(f ⋆[L] g)‖_p ≤ ‖L‖ ‖Df‖₁ ‖g‖_p`. -/
theorem HasCompactSupport.eLpNorm_fderiv_convolution_left_le {g : G → E'}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hp : 1 ≤ p) (hg : MemLp g p μ) :
    eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ ≤
      ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ * eLpNorm g p μ := by
  -- The derivative falls on `f`, so this is Young's inequality for the kernel `Df`.
  rw [hfc.fderiv_convolution_left L hf (hg.locallyIntegrable hp)]
  refine (eLpNorm_convolution_le (L.precompL G)
    (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable hg.aestronglyMeasurable hp).trans ?_
  gcongr
  exact eNorm_le_iff_norm_le.2 (norm_precompL_le G L)

/-- **Convolution with a compactly supported `C¹` kernel is bounded from `Lᵖ` to functions with
derivative in `Lᵖ`.** For `1 ≤ p ≤ ∞` there is a finite constant `K`, depending only on `L`, `f`
and the measure, with `‖D(f ⋆[L] g)‖_p ≤ K ‖g‖_p` for all `g ∈ Lᵖ`. The explicit constant is in
`HasCompactSupport.eLpNorm_fderiv_convolution_left_le`. -/
theorem HasCompactSupport.exists_eLpNorm_fderiv_convolution_left_le
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ g : G → E', MemLp g p μ →
      eLpNorm (fderiv ℝ (f ⋆[L, μ] g)) p μ ≤ K * eLpNorm g p μ := by
  lift ‖L‖ₑ * eLpNorm (fderiv ℝ f) 1 μ to ℝ≥0 using ENNReal.mul_ne_top eNorm_ne_top
    ((hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hfc.fderiv ℝ)).eLpNorm_ne_top with K hK
  exact ⟨K, fun g hg ↦ hK ▸ hfc.eLpNorm_fderiv_convolution_left_le L hf hp hg⟩

/-- **Derivatives of a convolution with a compactly supported smooth kernel lie in `Lᵖ`.** If `f`
is `C^N` with compact support and `g ∈ Lᵖ` for `1 ≤ p ≤ ∞`, then for `n ≤ N` the `n`-th derivative
of `f ⋆[L] g` lies in `Lᵖ`. -/
theorem HasCompactSupport.memLp_iteratedFDeriv_convolution_left {N : ℕ∞} {g : G → E'}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ N f) {n : ℕ} (hn : n ≤ N) (hp : 1 ≤ p)
    (hg : MemLp g p μ) : MemLp (iteratedFDeriv ℝ n (f ⋆[L, μ] g)) p μ := by
  have hint : Integrable (iteratedFDeriv ℝ n f) μ :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (hfc.iteratedFDeriv n)
  -- The derivatives fall on `f`, so this is Young's inequality for the kernel `Dⁿ f`.
  rw [hfc.iteratedFDeriv_convolution_left L hf (hg.locallyIntegrable hp) hn]
  exact hint.memLp_convolution _ hg hp

omit [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- **The derivative of a convolution falls on a bounded `C¹` factor.** If `f` is integrable and
`g` is `C¹` with `g` and `Dg` bounded, then `D(f ⋆[L] g) = f ⋆[L'] Dg`, where `L' a B = L a ∘ B`.
Neither factor needs compact support, and the measure need not be invariant. -/
theorem hasFDerivAt_convolution_right_of_integrable_of_bounded [SecondCountableTopology G]
    {g : G → E'} {M C : ℝ} (hf : Integrable f μ) (hg : ContDiff ℝ 1 g) (hgM : ∀ x, ‖g x‖ ≤ M)
    (hgC : ∀ x, ‖fderiv ℝ g x‖ ≤ C) (x₀ : G) :
    HasFDerivAt (f ⋆[L, μ] g) ((f ⋆[L.precompR G, μ] fderiv ℝ g) x₀) x₀ := by
  have hdiff (x t : G) : HasFDerivAt (fun x ↦ g (x - t)) (fderiv ℝ g (x - t)) x :=
    ((hg.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
  have hmeas (x : G) : AEStronglyMeasurable (fun t ↦ L (f t) (g (x - t))) μ :=
    L.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    (.of_forall hmeas)
    (((hf.norm.const_mul ‖L‖).mul_const M).mono' (hmeas x₀) (.of_forall fun t ↦ ?_))
    ((L.precompR G).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable
      ((hg.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (.of_forall fun t x _ ↦ ?_) ((hf.norm.const_mul ‖L‖).mul_const C)
    (.of_forall fun t x _ ↦ (L (f t)).hasFDerivAt.comp x (hdiff x t))
  · exact (L.le_opNorm₂ _ _).trans (by gcongr; exact hgM _)
  · refine ((L.precompR G).le_opNorm₂ _ _).trans ?_
    gcongr
    exacts [norm_precompR_le G L, hgC _]
