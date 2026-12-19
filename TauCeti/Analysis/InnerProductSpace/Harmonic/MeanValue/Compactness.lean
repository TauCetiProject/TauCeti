/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.Topology.MetricSpace.ThickenedIndicator
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Subsequence

/-!
# Compactness of functions with the sub-mean-value property

Let `μ` be an additive Haar measure on a proper normed additive group `E`, such as Lebesgue measure
on `ℝⁿ`, and let `U ⊆ E` be open. Consider functions `u`, locally integrable on `U`, with the
**sub-mean-value property** at almost every point of `U`:

`u x ≤ ⨍ z in ball x r, u z ∂μ` whenever `closedBall x r ⊆ U`.

Subharmonic functions have it, after replacing them by their real parts once they are known to be
locally integrable, and superharmonic functions have it after a change of sign. This file proves
that such functions, if bounded in `L¹_loc(U)`, form a relatively compact family in `L¹_loc(U)`:
their restrictions to each compact `K ⊆ U` are totally bounded in `L¹(K)`, and a sequence of them
has a subsequence converging in `L¹_loc(U)`. This is the compactness step of Hartogs' lemma on
sequences of subharmonic functions (Hörmander, Theorem 4.1.9): a sequence that is locally
uniformly bounded above and does not tend to `-∞` locally uniformly has a subsequence bounded in
`L¹_loc(U)` (`TauCeti.forall_eventually_lt_or_exists_strictMono_ballMean_le`, in the superharmonic
sign), and the results here extract from it a subsequence converging in `L¹_loc(U)`.

## Main declarations

* `TauCeti.setLIntegral_enorm_ballAverage_sub_le_of_ae_le_ballAverage`: the one-sided estimate
  `∫_W |A_r f - f| ≤ (r / δ) ‖f‖₁` when `f ≤ A_r f` on the `δ`-neighbourhood of `W`.
* `TauCeti.totallyBounded_of_ae_le_setAverage_ball`: a family with the sub-mean-value property,
  bounded in `L¹_loc(U)`, is totally bounded in `L¹(K)` for every compact `K ⊆ U`.
* `TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball`: a sequence with
  the sub-mean-value property, bounded in `L¹_loc(U)`, has a subsequence converging in
  `L¹_loc(U)`.

## The argument

Unlike the classical proof through the Riesz representation of subharmonic functions, this one
needs neither second derivatives nor Riesz measures: the sub-mean-value property controls the
distance from `u` to its ball averages `A_r u` (`TauCeti.ballAverage`), and the
Fréchet–Kolmogorov criterion does the rest.

* **The one-sided estimate.** If `f ≤ A_r f` almost everywhere on the `δ`-neighbourhood of `W`,
  then `∫_W |A_r f - f| ≤ (r / δ) ‖f‖₁`
  (`TauCeti.setLIntegral_enorm_ballAverage_sub_le_of_ae_le_ballAverage`). Since `A_r f - f` has a
  sign there, its integral against a Lipschitz cutoff `ψ` equal to one on `W` bounds the left
  side; by the symmetry of ball averages (`TauCeti.integral_mul_ballAverage_comm`) that integral
  is `∫ f (A_r ψ - ψ)`, and `|A_r ψ - ψ| ≤ r / δ`.
* **Translation increments.** Splitting `f (x + h) - f x` through `A_r f (x + h)` and `A_r f x`,
  the one-sided estimate bounds the outer two terms, and the translation estimate for ball
  averages (`TauCeti.lintegral_enorm_ballAverage_add_sub_le`) bounds the middle one by
  `μ (ball (-h) r ∆ ball 0 r) / μ (ball 0 r)` times `‖f‖₁`. Choosing `r` small and then `h`
  small makes the translation increments uniformly small.

After multiplying by a Lipschitz cutoff equal to one on `K`, the Fréchet–Kolmogorov criterion
(`TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`) applies, and the
diagonal argument `TauCeti.exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure` turns total
boundedness on each compact set into a subsequence converging in `L¹_loc(U)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
* H. Hanche-Olsen, H. Holden, *The Kolmogorov--Riesz compactness theorem*, Expo. Math. 28
  (2010).
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Filter Metric Set Topology
open scoped ENNReal NNReal symmDiff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The one-sided estimate.** Let `f` be integrable with `f ≤ A_r f` almost everywhere on the
`δ`-neighbourhood of a bounded measurable set `W`, where `A_r f` is the ball average of `f` at
scale `r`. Then `f` is close to its ball average on `W`:
`∫_W |A_r f - f| ≤ (r / δ) ‖f‖₁`. -/
theorem setLIntegral_enorm_ballAverage_sub_le_of_ae_le_ballAverage {f : E → ℝ}
    (hf : Integrable f μ) {W : Set E} (hW : Bornology.IsBounded W) (hWm : MeasurableSet W)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hsub : ∀ᵐ x ∂μ, x ∈ thickening δ W → f x ≤ ballAverage μ r f x) :
    ∫⁻ x in W, ‖ballAverage μ r f x - f x‖ₑ ∂μ ≤
      ENNReal.ofReal (r / δ) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set A := ballAverage μ r f
  -- A Lipschitz cutoff `ψ`, equal to one on `W` and vanishing off `thickening δ W`.
  set ψ : E → ℝ := fun x ↦ (thickenedIndicator hδ W x : ℝ)
  have hψlip := lipschitzWith_coe_thickenedIndicator hδ W
  have hψout {x : E} (hx : x ∉ thickening δ W) : ψ x = 0 := by
    simp only [ψ, thickenedIndicator_zero hδ W hx, NNReal.coe_zero]
  have hψint : Integrable ψ μ := by
    refine Integrable.mono' ((integrableOn_const (C := (1 : ℝ))
      (hW.thickening (δ := δ)).measure_lt_top.ne).integrable_indicator
      (isOpen_thickening (δ := δ) (E := W)).measurableSet)
      hψlip.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ thickening δ W
    · rw [indicator_of_mem hx]
      exact norm_coe_thickenedIndicator_le hδ W x
    · simp [indicator_of_notMem hx, hψout hx]
  -- The integrand `ψ (A f - f)` is integrable and almost everywhere nonnegative.
  have hint : Integrable (fun x ↦ ψ x * (A x - f x)) μ :=
    ((memLp_one_iff_integrable.1 (memLp_ballAverage (memLp_one_iff_integrable.2 hf) le_rfl
      ENNReal.one_ne_top)).sub hf).bdd_mul hψlip.continuous.aestronglyMeasurable
      (Eventually.of_forall (norm_coe_thickenedIndicator_le hδ W))
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ ψ x * (A x - f x) := by
    filter_upwards [hsub] with x hx
    by_cases hxW : x ∈ thickening δ W
    · exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (hx hxW))
    · simp [hψout hxW]
  -- On `W`, where `ψ = 1`, the integrand is `|A f - f|`.
  have hW_le : ∫⁻ x in W, ‖A x - f x‖ₑ ∂μ ≤ ∫⁻ x, ENNReal.ofReal (ψ x * (A x - f x)) ∂μ := by
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral W _)
    filter_upwards [ae_restrict_mem hWm, ae_restrict_of_ae hsub] with x hxW hx
    have hψx : ψ x = 1 := by simp only [ψ, thickenedIndicator_one hδ W hxW, NNReal.coe_one]
    rw [hψx, one_mul, Real.eNorm_eq_ofReal (sub_nonneg.2 (hx (self_subset_thickening hδ W hxW)))]
  have hK : ((δ.toNNReal⁻¹ : ℝ≥0) : ℝ) * r = r / δ := by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hδ.le, div_eq_inv_mul]
  calc ∫⁻ x in W, ‖A x - f x‖ₑ ∂μ
      ≤ ENNReal.ofReal (∫ x, ψ x * (A x - f x) ∂μ) := by
        rwa [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    _ ≤ ENNReal.ofReal (r / δ * ∫ x, ‖f x‖ ∂μ) := by
        rw [← hK]
        exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans
          (norm_integral_mul_ballAverage_sub_le hf hψint hψlip
            (norm_coe_thickenedIndicator_le hδ W) hr))
    _ = ENNReal.ofReal (r / δ) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_norm_eq_lintegral_eNorm hf]

/-- **Translation increments.** If `f ≤ A_r f` almost everywhere on the `δ`-neighbourhood of a
bounded measurable `W'`, and `W ⊆ W'` is measurable with `W + h ⊆ W'`, then the translation
increment of `f` by `h` on `W` is controlled by the one-sided estimate and by the translation
estimate for ball averages. -/
private theorem setLIntegral_enorm_comp_add_sub_le {f : E → ℝ} (hf : Integrable f μ)
    {W W' : Set E} (hWm : MeasurableSet W) (hW' : Bornology.IsBounded W')
    (hW'm : MeasurableSet W') (hWW' : W ⊆ W') {h : E} (hWh : ∀ x ∈ W, x + h ∈ W') {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hsub : ∀ᵐ x ∂μ, x ∈ thickening δ W' → f x ≤ ballAverage μ r f x) :
    ∫⁻ x in W, ‖f (x + h) - f x‖ₑ ∂μ ≤
      (2 * ENNReal.ofReal (r / δ) + (μ (ball (0 : E) r))⁻¹ * μ (ball (-h) r ∆ ball 0 r)) *
        ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set A := ballAverage μ r f
  set I := ∫⁻ x, ‖f x‖ₑ ∂μ
  have hS := setLIntegral_enorm_ballAverage_sub_le_of_ae_le_ballAverage hf hW' hW'm hr hδ hsub
  have hAc : Continuous A :=
    continuous_ballAverage le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hf)
  have m₂ : AEMeasurable (fun x ↦ ‖A (x + h) - A x‖ₑ) (μ.restrict W) :=
    ((hAc.comp (continuous_id.add continuous_const)).sub hAc).measurable.eNorm.aemeasurable
  have m₃ : AEMeasurable (fun x ↦ ‖A x - f x‖ₑ) (μ.restrict W) :=
    (hAc.aemeasurable.sub hf.aestronglyMeasurable.aemeasurable).eNorm.restrict
  -- Split the increment through the ball averages at `x + h` and at `x`.
  have hpt (x : E) : ‖f (x + h) - f x‖ₑ ≤
      ‖A (x + h) - f (x + h)‖ₑ + ‖A (x + h) - A x‖ₑ + ‖A x - f x‖ₑ := by
    calc ‖f (x + h) - f x‖ₑ = ‖-(A (x + h) - f (x + h)) + (A (x + h) - A x) + (A x - f x)‖ₑ := by
          congr 1
          ring
      _ ≤ ‖-(A (x + h) - f (x + h))‖ₑ + ‖A (x + h) - A x‖ₑ + ‖A x - f x‖ₑ :=
          (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
      _ = _ := by rw [eNorm_neg]
  -- The first term is the one-sided estimate on `W'`, read at `x + h`.
  have h₁ : ∫⁻ x in W, ‖A (x + h) - f (x + h)‖ₑ ∂μ ≤ ∫⁻ x in W', ‖A x - f x‖ₑ ∂μ :=
    calc ∫⁻ x in W, ‖A (x + h) - f (x + h)‖ₑ ∂μ
        = ∫⁻ x in W, W'.indicator (fun y ↦ ‖A y - f y‖ₑ) (x + h) ∂μ :=
          setLIntegral_congr_fun hWm fun x hx ↦
            (indicator_of_mem (hWh x hx) (fun y ↦ ‖A y - f y‖ₑ)).symm
      _ ≤ ∫⁻ x, W'.indicator (fun y ↦ ‖A y - f y‖ₑ) (x + h) ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, W'.indicator (fun y ↦ ‖A y - f y‖ₑ) x ∂μ := lintegral_add_right_eq_self _ h
      _ = ∫⁻ x in W', ‖A x - f x‖ₑ ∂μ := lintegral_indicator hW'm _
  have h₂ : ∫⁻ x in W, ‖A (x + h) - A x‖ₑ ∂μ ≤
      (μ (ball (0 : E) r))⁻¹ * μ (ball (-h) r ∆ ball 0 r) * I :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_enorm_ballAverage_add_sub_le hf h)
  have h₃ : ∫⁻ x in W, ‖A x - f x‖ₑ ∂μ ≤ ∫⁻ x in W', ‖A x - f x‖ₑ ∂μ :=
    lintegral_mono_set hWW'
  calc ∫⁻ x in W, ‖f (x + h) - f x‖ₑ ∂μ
      ≤ ∫⁻ x in W, (‖A (x + h) - f (x + h)‖ₑ + ‖A (x + h) - A x‖ₑ + ‖A x - f x‖ₑ) ∂μ :=
        lintegral_mono hpt
    _ = ∫⁻ x in W, ‖A (x + h) - f (x + h)‖ₑ ∂μ + ∫⁻ x in W, ‖A (x + h) - A x‖ₑ ∂μ +
          ∫⁻ x in W, ‖A x - f x‖ₑ ∂μ := by
        rw [lintegral_add_right' _ m₃, lintegral_add_right' _ m₂]
    _ ≤ ENNReal.ofReal (r / δ) * I + (μ (ball (0 : E) r))⁻¹ * μ (ball (-h) r ∆ ball 0 r) * I +
          ENNReal.ofReal (r / δ) * I :=
        add_le_add (add_le_add (h₁.trans hS) h₂) (h₃.trans hS)
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
/-- The pointwise bound behind `lintegral_enorm_mul_comp_add_sub_le`: the increment of `χ f`, for
the cutoff `χ` of radius `δ` about `K`, is at most the increment of `f` on `thickening (2 δ) K`
plus `‖h‖ / δ` times `|f|`. -/
private theorem enorm_mul_comp_add_sub_le {K : Set E} {δ : ℝ} (hδ : 0 < δ) (f : E → ℝ) {h : E}
    (hh : ‖h‖ < δ) (x : E) :
    ‖(thickenedIndicator hδ K (x + h) : ℝ) * f (x + h) -
        (thickenedIndicator hδ K x : ℝ) * f x‖ₑ ≤
      (thickening (2 * δ) K).indicator (fun x ↦ ‖f (x + h) - f x‖ₑ) x +
        ENNReal.ofReal (‖h‖ / δ) * ‖f x‖ₑ := by
  set χ : E → ℝ := fun x ↦ (thickenedIndicator hδ K x : ℝ)
  have hsplit : χ (x + h) * f (x + h) - χ x * f x =
      χ (x + h) * (f (x + h) - f x) + (χ (x + h) - χ x) * f x := by ring
  rw [hsplit]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hx : x ∈ thickening (2 * δ) K
    · rw [indicator_of_mem hx, eNorm_mul]
      calc ‖χ (x + h)‖ₑ * ‖f (x + h) - f x‖ₑ ≤ 1 * ‖f (x + h) - f x‖ₑ := by
            gcongr
            rw [← ofReal_norm, ENNReal.ofReal_le_one]
            exact norm_coe_thickenedIndicator_le hδ K _
        _ = ‖f (x + h) - f x‖ₑ := one_mul _
    · -- `χ (x + h) ≠ 0` would put `x + h` in `thickening δ K`, hence `x` in `W`.
      have hxh : x + h ∉ thickening δ K := fun hxh ↦ hx <| two_mul δ ▸
        thickening_thickening_subset δ δ K (ball_subset_thickening hxh δ (by
          rwa [mem_ball, dist_eq_norm, sub_add_cancel_left, norm_neg]))
      have hχ : χ (x + h) = 0 := by
        simp only [χ, thickenedIndicator_zero hδ K hxh, NNReal.coe_zero]
      simp [hχ]
  · rw [eNorm_mul, ← ofReal_norm]
    gcongr
    have := (lipschitzWith_coe_thickenedIndicator hδ K).dist_le_mul (x + h) x
    rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, NNReal.coe_inv,
      Real.coe_toNNReal _ hδ.le, ← div_eq_inv_mul] at this

/-- The cut-off function `χ f`, for the Lipschitz cutoff `χ` of radius `δ` about a bounded `K`, has
small translation increments when `f` has the sub-mean-value property at a scale `r` on the
`4 δ`-neighbourhood of `K`. -/
private theorem lintegral_enorm_mul_comp_add_sub_le {K : Set E} (hK : Bornology.IsBounded K)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) {f : E → ℝ} (hf : Integrable f μ)
    (hsub : ∀ᵐ x ∂μ, x ∈ thickening (4 * δ) K → f x ≤ ballAverage μ r f x)
    {h : E} (hh : ‖h‖ < δ) :
    ∫⁻ x, ‖(thickenedIndicator hδ K (x + h) : ℝ) * f (x + h) -
        (thickenedIndicator hδ K x : ℝ) * f x‖ₑ ∂μ ≤
      (2 * ENNReal.ofReal (r / δ) + (μ (ball (0 : E) r))⁻¹ * μ (ball (-h) r ∆ ball 0 r) +
        ENNReal.ofReal (‖h‖ / δ)) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hWm : MeasurableSet (thickening (2 * δ) K) := isOpen_thickening.measurableSet
  have htrans := setLIntegral_enorm_comp_add_sub_le (μ := μ) hf hWm hK.thickening
    isOpen_thickening.measurableSet (thickening_mono (by linarith) K)
    (fun x hx ↦ (show δ + 2 * δ = 3 * δ by ring) ▸ thickening_thickening_subset δ (2 * δ) K
      (ball_subset_thickening hx δ (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]))) hr hδ
    (hsub.mono fun x hx hxW' ↦ hx <| (thickening_thickening_subset δ (3 * δ) K).trans
      (thickening_mono (by linarith) K) hxW')
  calc _ ≤ ∫⁻ x, ((thickening (2 * δ) K).indicator (fun x ↦ ‖f (x + h) - f x‖ₑ) x +
          ENNReal.ofReal (‖h‖ / δ) * ‖f x‖ₑ) ∂μ :=
        lintegral_mono (enorm_mul_comp_add_sub_le hδ f hh)
    _ = ∫⁻ x in thickening (2 * δ) K, ‖f (x + h) - f x‖ₑ ∂μ +
          ENNReal.ofReal (‖h‖ / δ) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
        rw [lintegral_add_right' _ (hf.aestronglyMeasurable.aemeasurable.eNorm.const_mul _),
          lintegral_indicator hWm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        rw [add_mul _ (ENNReal.ofReal (‖h‖ / δ))]
        exact add_le_add htrans le_rfl

/-- For every `ε > 0` the bound of `lintegral_enorm_mul_comp_add_sub_le` is below `ε` for a
suitable scale `r ≤ δ` and all sufficiently small translations. -/
private theorem exists_forall_norm_lt_le {δ : ℝ} (hδ : 0 < δ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r > 0, r ≤ δ ∧ ∃ η > 0, ∀ h : E, ‖h‖ < η → ‖h‖ < δ ∧
      (2 * ENNReal.ofReal (r / δ) + (μ (ball (0 : E) r))⁻¹ * μ (ball (-h) r ∆ ball 0 r) +
        ENNReal.ofReal (‖h‖ / δ)) * M ≤ ε := by
  -- First the scale `r`, making the smoothing error at most `ε / 2`.
  obtain ⟨t, ht, htM⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * M) (by finiteness)
    (ENNReal.half_pos hε.ne').ne'
  set r := min δ (t * δ)
  have hr : 0 < r := lt_min hδ (by positivity)
  have hrδ : ENNReal.ofReal (r / δ) ≤ t := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hδ).2 (min_le_right _ _))
  -- Then the translations, making the two remaining terms at most `ε / 2`.
  have hV : (μ (ball (0 : E) r))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (measure_ball_pos μ 0 hr).ne'
  have hlim : Tendsto (fun h : E ↦ ((μ (ball (0 : E) r))⁻¹ * μ (ball (-h) r ∆ ball 0 r) +
      ENNReal.ofReal (‖h‖ / δ)) * M) (𝓝 0) (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.const_mul (tendsto_measure_ball_neg_symmDiff_ball (mu := μ) r)
      (Or.inr hV)
    have h₂ : Tendsto (fun h : E ↦ ENNReal.ofReal (‖h‖ / δ)) (𝓝 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((continuous_norm.div_const δ).tendsto (0 : E))
    simpa using ENNReal.Tendsto.mul_const (h₁.add h₂) (Or.inr hM)
  obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
  refine ⟨r, hr, min_le_left _ _, min η δ, lt_min hη hδ, fun h hh ↦
    ⟨hh.trans_le (min_le_right _ _), ?_⟩⟩
  calc (2 * ENNReal.ofReal (r / δ) + (μ (ball (0 : E) r))⁻¹ * μ (ball (-h) r ∆ ball 0 r) +
        ENNReal.ofReal (‖h‖ / δ)) * M
      = ENNReal.ofReal (r / δ) * (2 * M) + ((μ (ball (0 : E) r))⁻¹ *
          μ (ball (-h) r ∆ ball 0 r) + ENNReal.ofReal (‖h‖ / δ)) * M := by ring
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        · exact (mul_le_mul_left hrδ _).trans htM.le
        · exact (hηε (by simpa using hh.trans_le (min_le_left _ _))).le
    _ = ε := ENNReal.add_halves ε

/-- The Fréchet–Kolmogorov step: a family `T` of integrable functions with `‖f‖₁ ≤ M` and the
sub-mean-value property at every scale `r ≤ δ` on the `4 δ`-neighbourhood of a bounded `K` becomes
totally bounded in `L¹` after multiplication by the Lipschitz cutoff of radius `δ` about `K`. -/
private theorem totallyBounded_setOf_ae_eq_mul {K : Set E} (hK : Bornology.IsBounded K) {δ : ℝ}
    (hδ : 0 < δ) {T : Set (E → ℝ)} {M : ℝ≥0} (hT : ∀ f ∈ T, Integrable f μ)
    (hTM : ∀ f ∈ T, ∫⁻ x, ‖f x‖ₑ ∂μ ≤ M)
    (hTsub : ∀ f ∈ T, ∀ r, 0 < r → r ≤ δ →
      ∀ᵐ x ∂μ, x ∈ thickening (4 * δ) K → f x ≤ ballAverage μ r f x) :
    TotallyBounded
      {F : Lp ℝ 1 μ | ∃ f ∈ T, F =ᵐ[μ] fun x ↦ (thickenedIndicator hδ K x : ℝ) * f x} := by
  set χ : E → ℝ := fun x ↦ (thickenedIndicator hδ K x : ℝ)
  have hχm : AEStronglyMeasurable χ μ :=
    (lipschitzWith_coe_thickenedIndicator hδ K).continuous.aestronglyMeasurable
  have hint {f : E → ℝ} (hf : f ∈ T) : Integrable (fun x ↦ χ x * f x) μ :=
    (hT f hf).bdd_mul hχm (Eventually.of_forall (norm_coe_thickenedIndicator_le hδ K))
  refine totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl ENNReal.one_ne_top
    (s := thickening δ K) hK.thickening ?_ (M := M) ENNReal.coe_ne_top ?_ ?_
  · rintro F ⟨f, -, hF⟩
    filter_upwards [hF] with x hx hxs
    simp only [hx, thickenedIndicator_zero hδ K hxs, NNReal.coe_zero, zero_mul]
  · rintro F ⟨f, hf, hF⟩
    rw [eLpNorm_congr_ae hF, eLpNorm_one_eq_lintegral_eNorm (hint hf).aestronglyMeasurable]
    refine le_trans (lintegral_mono fun x ↦ ?_) (hTM f hf)
    rw [eNorm_mul]
    calc ‖χ x‖ₑ * ‖f x‖ₑ ≤ 1 * ‖f x‖ₑ := by
          gcongr
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact norm_coe_thickenedIndicator_le hδ K x
      _ = ‖f x‖ₑ := one_mul _
  · intro ε hε
    obtain ⟨r, hr, hrδ, η, hη, hηε⟩ := exists_forall_norm_lt_le (μ := μ) hδ ENNReal.coe_ne_top hε
    refine ⟨η, hη, ?_⟩
    rintro F ⟨f, hf, hF⟩ h hh
    obtain ⟨hhδ, hle⟩ := hηε h hh
    have hae : (fun x ↦ F (x + h) - F x) =ᵐ[μ] fun x ↦ χ (x + h) * f (x + h) - χ x * f x :=
      ((measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp hF).sub hF
    rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm
      (f := fun x ↦ χ (x + h) * f (x + h) - χ x * f x)
      (((hint hf).aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_right μ h)).sub (hint hf).aestronglyMeasurable)]
    refine (lintegral_enorm_mul_comp_add_sub_le hK hδ hr (hT f hf) (hTsub f hf r hr hrδ)
      hhδ).trans (le_trans ?_ hle)
    gcongr
    exact hTM f hf

/-- **Compactness of functions with the sub-mean-value property.** Let `U` be open and `K ⊆ U`
compact, and let `S` be a family of functions, locally integrable on `U`, with the sub-mean-value
property `u x ≤ ⨍ z in ball x r, u z ∂μ` at almost every `x ∈ U` on every ball with
`closedBall x r ⊆ U`, and bounded in `L¹_loc(U)`: on each compact `L ⊆ U` the integrals
`∫_L |u|` are bounded uniformly in `u ∈ S`. Then the restrictions to `K` of the members of `S`
form a totally bounded subset of `L¹(K)`. -/
theorem totallyBounded_of_ae_le_setAverage_ball {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {S : Set (E → ℝ)} (hS : ∀ u ∈ S, LocallyIntegrableOn u U μ)
    (hsub : ∀ u ∈ S, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      u x ≤ ⨍ z in ball x r, u z ∂μ)
    (hbdd : ∀ L, IsCompact L → L ⊆ U → ∃ M : ℝ≥0, ∀ u ∈ S, ∫⁻ x in L, ‖u x‖ₑ ∂μ ≤ M) :
    TotallyBounded {f : Lp ℝ 1 (μ.restrict K) | ∃ u ∈ S, f =ᵐ[μ.restrict K] u} := by
  obtain ⟨δ', hδ', hδ'U⟩ := hK.exists_cthickening_subset_open hU hKU
  set δ := δ' / 6
  have hδ : 0 < δ := by positivity
  -- Cut the functions off to the compact `C`, the closed `5 δ`-neighbourhood of `K`.
  set C := cthickening (5 * δ) K
  have hC : IsCompact C := hK.cthickening
  have hCU : C ⊆ U := (cthickening_mono (by simp only [δ]; linarith) K).trans hδ'U
  obtain ⟨M, hM⟩ := hbdd C hC hCU
  have hint {u : E → ℝ} (hu : u ∈ S) : Integrable (C.indicator u) μ :=
    ((hS u hu).integrableOn_compact_subset hCU hC).integrable_indicator hC.measurableSet
  have hnorm {u : E → ℝ} (hu : u ∈ S) : ∫⁻ x, ‖C.indicator u x‖ₑ ∂μ ≤ M := by
    simp_rw [eNorm_indicator_eq_indicator_eNorm]
    rw [lintegral_indicator hC.measurableSet]
    exact hM u hu
  -- The cut-off functions keep the sub-mean-value property at scales `r ≤ δ` on the
  -- `4 δ`-neighbourhood of `K`, whose closed `δ`-balls lie in `C`.
  have hsubC {u : E → ℝ} (hu : u ∈ S) (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) :
      ∀ᵐ x ∂μ, x ∈ thickening (4 * δ) K → C.indicator u x ≤ ballAverage μ r (C.indicator u) x := by
    filter_upwards [hsub u hu] with x hx hxK
    have hball : closedBall x r ⊆ C := fun y hy ↦ by
      obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.1 hxK
      refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨z, hz, ?_⟩)
      linarith [dist_triangle y x z, mem_closedBall.1 hy]
    have hxC : x ∈ C := hball (mem_closedBall_self hr.le)
    rw [ballAverage_apply, setAverage_congr_fun measurableSet_ball (Eventually.of_forall
      fun z hz ↦ indicator_of_mem (hball (ball_subset_closedBall hz)) u), indicator_of_mem hxC]
    exact hx (hCU hxC) r hr (hball.trans hCU)
  -- On `K` the cutoff of radius `δ` is one, and the cut-off functions agree with the originals.
  refine totallyBounded_restrict_of_forall_eqOn
    (g := fun u x ↦ (thickenedIndicator hδ K x : ℝ) * C.indicator u x) hK.measurableSet
    (fun u hu ↦ memLp_one_iff_integrable.2 ((hint hu).bdd_mul
      (lipschitzWith_coe_thickenedIndicator hδ K).continuous.aestronglyMeasurable
      (Eventually.of_forall (norm_coe_thickenedIndicator_le hδ K))))
    (fun u _ x hx ↦ by
      rw [thickenedIndicator_one hδ K hx, NNReal.coe_one, one_mul,
        indicator_of_mem (self_subset_cthickening K hx)])
    ((totallyBounded_setOf_ae_eq_mul (μ := μ) hK.isBounded hδ (T := (C.indicator ·) '' S)
      (M := M) (by rintro _ ⟨u, hu, rfl⟩; exact hint hu) (by rintro _ ⟨u, hu, rfl⟩; exact hnorm hu)
      (by rintro _ ⟨u, hu, rfl⟩; exact hsubC hu)).subset ?_)
  rintro F ⟨u, hu, hF⟩
  exact ⟨_, ⟨u, hu, rfl⟩, hF⟩

/-- **Sequential compactness of functions with the sub-mean-value property.** Let `U` be open and
let `u n` be locally integrable on `U`, with the sub-mean-value property
`u n x ≤ ⨍ z in ball x r, u n z ∂μ` at almost every `x ∈ U` on every ball with
`closedBall x r ⊆ U`, and bounded in `L¹_loc(U)`: on each compact `K ⊆ U` the integrals
`∫_K |u n|` are bounded uniformly in `n`. Then a subsequence converges in `L¹_loc(U)` to a
locally integrable function `v`: for every compact `K ⊆ U`, `∫_K |u (φ j) - v| → 0`.

This is the compactness half of Hartogs' lemma for subharmonic functions (Hörmander,
Theorem 4.1.9); for superharmonic functions apply it to `-u n`. -/
theorem exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball {U : Set E}
    (hU : IsOpen U) {u : ℕ → E → ℝ} (hu : ∀ n, LocallyIntegrableOn (u n) U μ)
    (hsub : ∀ n, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      u n x ≤ ⨍ z in ball x r, u n z ∂μ)
    (hbdd : ∀ K, IsCompact K → K ⊆ U → ∃ M : ℝ≥0, ∀ n, ∫⁻ x in K, ‖u n x‖ₑ ∂μ ≤ M) :
    ∃ v : E → ℝ, LocallyIntegrableOn v U μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K, IsCompact K → K ⊆ U →
        Tendsto (fun j ↦ ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hint (n : ℕ) (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp (u n) 1 (μ.restrict K) :=
    memLp_one_iff_integrable.2 ((hu n).integrableOn_compact_subset hKU hK)
  obtain ⟨v, hv, φ, hφ, hlim⟩ := exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure hU hint
    fun K hK hKU ↦ by
      simpa using (totallyBounded_of_ae_le_setAverage_ball (S := range u) hU hK hKU
        (by rintro _ ⟨n, rfl⟩; exact hu n) (by rintro _ ⟨n, rfl⟩; exact hsub n)
        (fun L hL hLU ↦ (hbdd L hL hLU).imp fun M hM ↦ by rintro _ ⟨n, rfl⟩; exact hM n)
        ).closure.isCompact_of_isClosed isClosed_closure
  refine ⟨v, (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK ↦
    memLp_one_iff_integrable.1 (hv K hK hKU), φ, hφ, fun K hK hKU ↦
      (hlim K hK hKU).congr fun j ↦ ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm ((hint _ K hK hKU).aestronglyMeasurable.sub
    (hv K hK hKU).aestronglyMeasurable)]
  simp only [Pi.sub_apply]


end TauCeti
