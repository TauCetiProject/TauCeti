/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.ScoreBasedDiffusion.Denoiser

/-!
# Joint continuity of the smoothed density and the denoiser

Let `μ₀` be a finite measure on `EuclideanSpace ℝ ι`. The smoothed density
`p(c, s, y) = ∫ φ_{s²}(y - c • x) dμ₀(x)`, the density of `c • X + s • Z` for `X ~ μ₀` and an
independent standard Gaussian `Z`, is jointly continuous in the signal level `c`, the noise level
`s` and the point `y` wherever `s ≠ 0`. If moreover `μ₀` has a finite first moment,
the denoiser `m(c, s, y) = p(c, s, y)⁻¹ ∫ φ_{s²}(y - c • x) x dμ₀(x)` is jointly continuous there
too, including at the signal level `c = 0`.

Both integrals are continuous by dominated convergence: near a point with `s₀ ≠ 0` the noise level
satisfies `|s| > |s₀| / 2`, so the Gaussian density `φ_{s²}` is bounded by its value at the origin
for the variance `s₀² / 4`, and the two integrands are bounded by that constant and by that
constant times `‖x‖`. The smoothed density is positive, so its inverse is continuous.

## Main results

* `TauCeti.continuousAt_heatKernel`: the heat kernel is jointly continuous in `(t, x)` for `t > 0`.
* `TauCeti.Probability.continuousOn_smoothedDensity`: joint continuity of the smoothed density on
  `{s ≠ 0}`.
* `TauCeti.Probability.continuousOn_integral_multivariateGaussianPDFReal_smul`: joint continuity
  of the unnormalized posterior mean `∫ φ_{s²}(y - c • x) x dμ₀(x)` on `{s ≠ 0}`, for a finite first
  moment (no finiteness of `μ₀` is needed).
* `TauCeti.Probability.continuousOn_denoiser`: joint continuity of the denoiser on `{s ≠ 0}`.
* `ContinuousOn.denoiser`: the denoiser along continuous signal and noise schedules
  `(t, y) ↦ m(α t, β t, y)` is continuous where `β t ≠ 0`.

## References

* S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. Zhang,
  *Sampling is as easy as learning the score: theory for diffusion models with minimal data
  assumptions*, ICLR (2023), Appendix B.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The heat kernel is jointly continuous in time and space at every positive time. -/
theorem continuousAt_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    ContinuousAt (fun p : ℝ × E ↦ heatKernel p.1 p.2) (t, x) := by
  simp only [heatKernel_apply]
  have h4t : 4 * Real.pi * t ≠ 0 := by positivity
  refine ((continuousAt_const.mul continuousAt_fst).rpow_const (Or.inl h4t)).mul
    (((continuous_norm.comp continuous_snd).pow 2).neg.continuousAt.div
      (continuousAt_const.mul continuousAt_fst) (by simp [ht.ne'])).rexp

/-- At times `t ≥ t₀ > 0` the heat kernel is bounded by `(4π t₀)^(-n/2)`, its value at the origin
at time `t₀`, with `n = dim E`. -/
theorem heatKernel_le_of_le {t₀ t : ℝ} (ht₀ : 0 < t₀) (h : t₀ ≤ t) (x : E) :
    heatKernel t x ≤ (4 * Real.pi * t₀) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
  (heatKernel_le (ht₀.trans_le h) x).trans (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by gcongr) (by
      have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
      linarith))

end TauCeti

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)}

/-- The Gaussian weight `(c, s, y) ↦ φ_{s²}(y - c • x)` of the data point `x`, as the heat kernel at
time `s² / 2` where `s ≠ 0`. -/
private theorem multivariateGaussianPDFReal_eq_heatKernel {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (y x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) = heatKernel (s ^ 2 / 2) (y - c • x) := by
  rw [multivariateGaussianPDFReal_zero_smul_one (by positivity)]

/-- Near a point `p₀` with `s₀ ≠ 0`, the Gaussian weights `φ_{s²}(y - c • x)` are continuous in
`(c, s, y)` for each `x`, and bounded uniformly in `x` by a constant. -/
private theorem gaussianWeight_local {p₀ : ℝ × ℝ × EuclideanSpace ℝ ι} (hp₀ : p₀.2.1 ≠ 0) :
    ∃ C : ℝ, (∀ᶠ p : ℝ × ℝ × EuclideanSpace ℝ ι in 𝓝 p₀, ∀ x,
        ‖multivariateGaussianPDFReal 0 (p.2.1 ^ 2 • 1) (p.2.2 - p.1 • x)‖ ≤ C) ∧
      ∀ x, ContinuousAt (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦
        multivariateGaussianPDFReal 0 (p.2.1 ^ 2 • 1) (p.2.2 - p.1 • x)) p₀ := by
  have hs₀ : 0 < |p₀.2.1| := abs_pos.2 hp₀
  have hnear : ∀ᶠ p : ℝ × ℝ × EuclideanSpace ℝ ι in 𝓝 p₀, |p₀.2.1| / 2 < |p.2.1| :=
    (continuous_abs.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually
      (lt_mem_nhds (half_lt_self hs₀))
  have hne : ∀ᶠ p : ℝ × ℝ × EuclideanSpace ℝ ι in 𝓝 p₀, p.2.1 ≠ 0 :=
    hnear.mono fun p hp ↦ abs_pos.1 ((half_pos hs₀).trans hp)
  refine ⟨(4 * Real.pi * ((|p₀.2.1| / 2) ^ 2 / 2)) ^
      (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2), hnear.mono fun p hp x ↦ ?_,
    fun x ↦ ?_⟩
  · have hp0 : p.2.1 ≠ 0 := abs_pos.1 ((half_pos hs₀).trans hp)
    rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _),
      multivariateGaussianPDFReal_eq_heatKernel hp0]
    refine heatKernel_le_of_le (by positivity) ?_ _
    have : (|p₀.2.1| / 2) ^ 2 ≤ p.2.1 ^ 2 := by
      rw [← sq_abs p.2.1]
      exact pow_le_pow_left₀ (by positivity) hp.le 2
    linarith
  · have hcont : ContinuousAt (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦
        heatKernel (p.2.1 ^ 2 / 2) (p.2.2 - p.1 • x)) p₀ :=
      (continuousAt_heatKernel (by positivity : 0 < p₀.2.1 ^ 2 / 2) (p₀.2.2 - p₀.1 • x)).comp
        (f := fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ (p.2.1 ^ 2 / 2, p.2.2 - p.1 • x))
        (by fun_prop)
    exact hcont.congr
      (hne.mono fun p hp ↦ (multivariateGaussianPDFReal_eq_heatKernel hp _ _ _).symm)

/-- **Joint continuity of the smoothed density.** For a finite data measure, the smoothed density
`p(c, s, y) = ∫ φ_{s²}(y - c • x) dμ₀(x)` is jointly continuous in `(c, s, y)` on `{s ≠ 0}`. -/
theorem continuousOn_smoothedDensity [IsFiniteMeasure μ₀] :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ smoothedDensity μ₀ p.1 p.2.1 p.2.2)
      {p | p.2.1 ≠ 0} := by
  refine fun p₀ hp₀ ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC, hcont⟩ := gaussianWeight_local hp₀
  simp only [smoothedDensity_apply]
  exact continuousAt_of_dominated
    (.of_forall fun p ↦ ((continuous_multivariateGaussianPDFReal _ _).comp
      (by fun_prop)).aestronglyMeasurable)
    (hC.mono fun p hp ↦ .of_forall (hp ·)) (integrable_const C) (.of_forall hcont)

/-- **Joint continuity of the unnormalized posterior mean.** For a data measure with a finite
first moment, `(c, s, y) ↦ ∫ φ_{s²}(y - c • x) x dμ₀(x)` is jointly continuous on
`{s ≠ 0}`. -/
theorem continuousOn_integral_multivariateGaussianPDFReal_smul (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞) :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦
      ∫ x, multivariateGaussianPDFReal 0 (p.2.1 ^ 2 • 1) (p.2.2 - p.1 • x) • x ∂μ₀)
      {p | p.2.1 ≠ 0} := by
  refine fun p₀ hp₀ ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC, hcont⟩ := gaussianWeight_local hp₀
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) μ₀ :=
    (integrable_norm_iff aestronglyMeasurable_id).2
      ⟨aestronglyMeasurable_id, by simpa [HasFiniteIntegral] using hμ₀⟩
  exact continuousAt_of_dominated
    (.of_forall fun p ↦ (((continuous_multivariateGaussianPDFReal _ _).comp
      (by fun_prop)).smul continuous_id).aestronglyMeasurable)
    (hC.mono fun p hp ↦ .of_forall fun x ↦ by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hp x) (norm_nonneg x)).trans_eq (mul_comm _ _))
    (hint.const_mul C |>.congr (.of_forall fun x ↦ mul_comm _ _))
    (.of_forall fun x ↦ (hcont x).smul continuousAt_const)

/-- **Joint continuity of the denoiser.** For a finite data measure with a finite first moment,
the denoiser `m(c, s, y)` is jointly continuous in `(c, s, y)` on `{s ≠ 0}`; this includes the
signal level `c = 0`, where it is the mean of the data. For the zero measure the denoiser is the
constant `0`. -/
theorem continuousOn_denoiser [IsFiniteMeasure μ₀] (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞) :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ denoiser μ₀ p.1 p.2.1 p.2.2)
      {p | p.2.1 ≠ 0} := by
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · simpa [denoiser_def] using continuousOn_const
  simp only [denoiser_def]
  exact (continuousOn_smoothedDensity.inv₀ fun p hp ↦ (smoothedDensity_pos hp _).ne').smul
    (continuousOn_integral_multivariateGaussianPDFReal_smul hμ₀)

end TauCeti.Probability

open TauCeti.Probability in
/-- **The denoiser along noise schedules.** For a finite data measure with a finite first
moment and signal and noise schedules `α`, `β` continuous on `S` with `β t ≠ 0` there,
`(t, y) ↦ m(α t, β t, y)` is continuous on `S ×ˢ univ`. -/
theorem ContinuousOn.denoiser {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀] (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞)
    {α β : ℝ → ℝ} {S : Set ℝ} (hα : ContinuousOn α S)
    (hβ : ContinuousOn β S) (hβS : ∀ t ∈ S, β t ≠ 0) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ denoiser μ₀ (α p.1) (β p.1) p.2)
      (S ×ˢ univ) :=
  (continuousOn_denoiser hμ₀).comp
    ((hα.comp continuousOn_fst fun p (hp : p ∈ S ×ˢ univ) ↦ hp.1).prodMk
      ((hβ.comp continuousOn_fst fun p (hp : p ∈ S ×ˢ univ) ↦ hp.1).prodMk continuousOn_snd))
    fun p (hp : p ∈ S ×ˢ univ) ↦ hβS p.1 hp.1
