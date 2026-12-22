/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Subsequence
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.MetricSpace.ThickenedIndicator

/-!
# Compactness of functions with the sub-mean-value property

Let `E` be a proper normed additive group, such as a finite-dimensional real normed space, with
an additive Haar measure `μ`, and let `U ⊆ E` be open. Consider functions `u`, locally integrable
on `U`, with the **sub-mean-value property** at almost every point of `U`:

`u x ≤ ⨍ z in ball x r, u z ∂μ` whenever `closedBall x r ⊆ U`.

Subharmonic functions with values in `[-∞, ∞)` have it once they are known to be locally
integrable, after replacing them by their real parts. This file proves that a family of such
functions that is bounded in `L¹_loc(U)` is relatively compact in `L¹_loc(U)`
(`TauCeti.totallyBounded_of_ae_le_setAverage_ball`): a sequence bounded in `L¹` on every compact
subset of `U` has a subsequence converging in `L¹(K)` for every compact `K ⊆ U`
(`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball`). This is the
compactness half of Hartogs' lemma on sequences of subharmonic functions.

## The argument

Write `A_r u` for the ball average of `u` at scale `r` (`TauCeti.ballAverage`). The sub-mean-value
property says `A_r u - u ≥ 0`, so its `L¹` norm against a nonnegative weight `ψ` is the pairing
`∫ ψ (A_r u - u)`. For a bounded `L`-Lipschitz `ψ` this pairing is at most `L r ∫ |u|`
(`TauCeti.abs_integral_mul_ballAverage_sub_integral_mul_le`), so `u` lies within `O(r)` of its
ball averages in `L¹`, uniformly over a family bounded in `L¹`
(`TauCeti.integral_mul_abs_ballAverage_sub_le`). The ball averages themselves have a translation
modulus in `L¹` that depends only on how much the ball moves
(`TauCeti.lintegral_enorm_ballAverage_add_sub_ballAverage_le`). Together they make the
translation increments of `χ u`, for a Lipschitz cutoff `χ`, uniformly small in `L¹`, and the
Fréchet–Kolmogorov criterion
(`TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`) gives total
boundedness. A diagonal argument over a compact exhaustion of `U`
(`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_isCompact_closure`) turns this into
sequential compactness in `L¹_loc(U)`.

No upper bound on the functions is needed: the `L¹_loc` bound alone gives compactness. In Hartogs'
lemma the bound comes from the dichotomy for sequences locally uniformly bounded above: unless they
tend to `-∞` locally uniformly, a subsequence has locally bounded ball means
(`TauCeti.forall_eventually_lt_or_exists_strictMono_ballMean_le`, in the sign of superharmonic
functions), and bounded means together with the upper bound bound the `L¹` norms.

## Main declarations

* `TauCeti.integral_mul_abs_ballAverage_sub_le`: a function with the sub-mean-value property is
  within `O(r)` of its ball averages at scale `r`, in `L¹` against a Lipschitz weight.
* `TauCeti.totallyBounded_of_ae_le_setAverage_ball`: a family with the sub-mean-value property,
  bounded in `L¹_loc(U)`, is totally bounded in `L¹(K)` for every compact `K ⊆ U`.
* `TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball`: a sequence with
  the sub-mean-value property, bounded in `L¹_loc(U)`, has a subsequence converging in
  `L¹_loc(U)`.
* `TauCeti.totallyBounded_of_ae_setAverage_ball_le`,
  `TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_setAverage_ball_le`: the same
  statements for the super-mean-value property `⨍ z in ball x r, u z ∂μ ≤ u x` of superharmonic
  functions.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal symmDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **A function with the sub-mean-value property is close to its ball averages.** Let `g` be
integrable with `g x ≤ A_r g x` at almost every point of the topological support `tsupport ψ` of a
bounded `L`-Lipschitz weight `ψ`, where `A_r g` is the ball average of `g` at scale `r > 0`. Then
`∫ ψ |A_r g - g| ≤ L r ∫ |g|`. For a nonnegative `ψ` this bounds the `L¹` distance from `g` to its
ball averages, weighted by `ψ`. -/
theorem integral_mul_abs_ballAverage_sub_le {ψ g : E → ℝ} {L : ℝ≥0} {C r : ℝ}
    (hψ : LipschitzWith L ψ) (hC : ∀ x, ‖ψ x‖ ≤ C) (hg : Integrable g μ) (hr : 0 < r)
    (hsub : ∀ᵐ x ∂μ, x ∈ tsupport ψ → g x ≤ ballAverage μ r g x) :
    ∫ x, ψ x * |ballAverage μ r g x - g x| ∂μ ≤ L * r * ∫ x, |g x| ∂μ := by
  have hψA : Integrable (fun x ↦ ψ x * ballAverage μ r g x) μ :=
    (integrable_ballAverage hg).bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hψg : Integrable (fun x ↦ ψ x * g x) μ :=
    hg.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  -- On the support of `ψ` the difference `A_r g - g` is nonnegative.
  have heq : ∫ x, ψ x * |ballAverage μ r g x - g x| ∂μ =
      ∫ x, ψ x * ballAverage μ r g x ∂μ - ∫ x, ψ x * g x ∂μ := by
    rw [← integral_sub hψA hψg]
    refine integral_congr_ae ?_
    filter_upwards [hsub] with x hx
    by_cases hxs : x ∈ tsupport ψ
    · rw [abs_of_nonneg (sub_nonneg.2 (hx hxs)), mul_sub]
    · simp [image_eq_zero_of_notMem_tsupport hxs]
  rw [heq]
  exact (le_abs_self _).trans (abs_integral_mul_ballAverage_sub_integral_mul_le hψ hC hg hr)

/-- The `L¹` distance from `g` to its ball averages against a weight `ψ ≥ 0`, as a lower integral:
the form in which `TauCeti.integral_mul_abs_ballAverage_sub_le` enters the translation
estimate. -/
private theorem lintegral_ofReal_mul_abs_ballAverage_sub_le {ψ g : E → ℝ} {L : ℝ≥0} {C r : ℝ}
    (hψ : LipschitzWith L ψ) (hC : ∀ x, ‖ψ x‖ ≤ C) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hg : Integrable g μ) (hr : 0 < r)
    (hsub : ∀ᵐ x ∂μ, x ∈ tsupport ψ → g x ≤ ballAverage μ r g x) :
    ∫⁻ x, ENNReal.ofReal (ψ x * |ballAverage μ r g x - g x|) ∂μ ≤
      ENNReal.ofReal (L * r * ∫ x, |g x| ∂μ) := by
  have hint : Integrable (fun x ↦ ψ x * |ballAverage μ r g x - g x|) μ :=
    ((integrable_ballAverage hg).sub hg).abs.bdd_mul hψ.continuous.aestronglyMeasurable
      (ae_of_all _ hC)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ mul_nonneg (hψ0 x) (abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (integral_mul_abs_ballAverage_sub_le hψ hC hg hr hsub)

/-- The pointwise splitting behind the translation estimate: with `a = χ (x + h)`, `b = χ x`,
`g' = g (x + h)` and `A`, `A'` the ball averages at `x` and `x + h`, the increment of `χ g` is
controlled by the two distances from `g` to its ball averages, the increment of the ball averages
and the increment of `χ`. -/
private theorem enorm_mul_sub_mul_le {a b g g' A A' c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hab : |a - b| ≤ c) :
    ‖a * g' - b * g‖ₑ ≤ (ENNReal.ofReal (a * |A' - g'|) + ENNReal.ofReal (a * |A - g|)) +
      (‖A' - A‖ₑ + ENNReal.ofReal (c * |g|)) := by
  have h0 (y : ℝ) : 0 ≤ a * |y| := mul_nonneg ha.1 (abs_nonneg y)
  have hc : 0 ≤ c * |g| := mul_nonneg ((abs_nonneg _).trans hab) (abs_nonneg _)
  -- The content is the triangle inequality for the splitting, in `ℝ`.
  have hreal : |a * g' - b * g| ≤ (a * |A' - g'| + a * |A - g|) + (|A' - A| + c * |g|) := by
    have t1 : |a * (g' - A')| = a * |A' - g'| := by
      rw [abs_mul, abs_of_nonneg ha.1, abs_sub_comm]
    have t2 : |a * (A - g)| = a * |A - g| := by rw [abs_mul, abs_of_nonneg ha.1]
    have t3 : |a * (A' - A)| ≤ |A' - A| := by
      rw [abs_mul, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ha.2
    have t4 : |(a - b) * g| ≤ c * |g| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    have hsplit : a * g' - b * g =
        a * (g' - A') + a * (A - g) + a * (A' - A) + (a - b) * g := by
      ring
    rw [hsplit]
    linarith [abs_add_le (a * (g' - A') + a * (A - g) + a * (A' - A)) ((a - b) * g),
      abs_add_le (a * (g' - A') + a * (A - g)) (a * (A' - A)),
      abs_add_le (a * (g' - A')) (a * (A - g))]
  calc ‖a * g' - b * g‖ₑ = ENNReal.ofReal |a * g' - b * g| := Real.eNorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal ((a * |A' - g'| + a * |A - g|) + (|A' - A| + c * |g|)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      simp only [ENNReal.ofReal_add, add_nonneg, h0, hc, abs_nonneg, Real.eNorm_eq_ofReal_abs]

/-- The translation estimate behind the compactness theorem: for a cutoff `χ` with values in
`[0, 1]` and an integrable `g` with the sub-mean-value property at scale `r` on the supports of
`χ` and of its translate by `h`, the `L¹` norm of the increment of `χ g` is at most
`2 L r ∫ |g|` (the distance from `g` to its ball averages, at both ends), plus the translation
modulus of the ball averages, plus `L ‖h‖ ∫ |g|` (the increment of `χ`). -/
private theorem lintegral_enorm_mul_comp_add_sub_le {χ g : E → ℝ} {L : ℝ≥0} {r : ℝ}
    (hχ : LipschitzWith L χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hg : Integrable g μ) (hr : 0 < r) (h : E)
    (hsub : ∀ᵐ x ∂μ, (x ∈ tsupport χ ∨ x + h ∈ tsupport χ) → g x ≤ ballAverage μ r g x) :
    ∫⁻ x, ‖χ (x + h) * g (x + h) - χ x * g x‖ₑ ∂μ ≤
      ENNReal.ofReal (2 * (L * r * ∫ x, |g x| ∂μ)) +
        (μ (ball h r ∆ ball (0 : E) r) / μ (ball (0 : E) r) * ∫⁻ x, ‖g x‖ₑ ∂μ +
          ENNReal.ofReal (L * ‖h‖ * ∫ x, |g x| ∂μ)) := by
  set A := ballAverage μ r g
  have hχ1 (x : E) : ‖χ x‖ ≤ 1 := by simpa [abs_of_nonneg (hχ01 x).1] using (hχ01 x).2
  have hgm : AEMeasurable g μ := hg.aestronglyMeasurable.aemeasurable
  have hAm : Measurable A :=
    (continuous_ballAverage le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hg)).measurable
  have hχm : Measurable χ := hχ.continuous.measurable
  -- The two ends: `g` is within `L r ∫ |g|` of its ball averages against `χ` and its translate,
  -- which is again an `L`-Lipschitz cutoff.
  have h1 : ∫⁻ x, ENNReal.ofReal (χ (x + h) * |A (x + h) - g (x + h)|) ∂μ ≤
      ENNReal.ofReal (L * r * ∫ x, |g x| ∂μ) := by
    rw [lintegral_add_right_eq_self (fun y ↦ ENNReal.ofReal (χ y * |A y - g y|)) h]
    exact lintegral_ofReal_mul_abs_ballAverage_sub_le hχ hχ1 (fun x ↦ (hχ01 x).1) hg hr
      (hsub.mono fun x hx hxs ↦ hx (Or.inl hxs))
  have h3 : ∫⁻ x, ENNReal.ofReal (χ (x + h) * |A x - g x|) ∂μ ≤
      ENNReal.ofReal (L * r * ∫ x, |g x| ∂μ) := by
    refine lintegral_ofReal_mul_abs_ballAverage_sub_le
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [dist_add_right] using hχ.dist_le_mul (x + h) (y + h))
      (fun x ↦ hχ1 (x + h)) (fun x ↦ (hχ01 _).1) hg hr ?_
    filter_upwards [hsub] with x hx hxs
    exact hx (Or.inr (tsupport_comp_subset_preimage χ (continuous_id.add continuous_const) hxs))
  have h4 : ∫⁻ x, ENNReal.ofReal (L * ‖h‖ * |g x|) ∂μ =
      ENNReal.ofReal (L * ‖h‖ * ∫ x, |g x| ∂μ) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hg.abs.const_mul _)
      (ae_of_all _ fun x ↦ by positivity)]
  -- Integrate the pointwise splitting term by term.
  have hT1 : AEMeasurable (fun x ↦ ENNReal.ofReal (χ (x + h) * |A (x + h) - g (x + h)|)) μ := by
    have hF : AEMeasurable (fun y ↦ ENNReal.ofReal (χ y * |A y - g y|)) μ := by fun_prop
    exact hF.comp_quasiMeasurePreserving (measurePreserving_add_right μ h).quasiMeasurePreserving
  have hT13 : AEMeasurable (fun x ↦ ENNReal.ofReal (χ (x + h) * |A (x + h) - g (x + h)|) +
      ENNReal.ofReal (χ (x + h) * |A x - g x|)) μ := hT1.add (by fun_prop)
  calc ∫⁻ x, ‖χ (x + h) * g (x + h) - χ x * g x‖ₑ ∂μ
      ≤ ∫⁻ x, ((ENNReal.ofReal (χ (x + h) * |A (x + h) - g (x + h)|) +
          ENNReal.ofReal (χ (x + h) * |A x - g x|)) +
          (‖A (x + h) - A x‖ₑ + ENNReal.ofReal (L * ‖h‖ * |g x|))) ∂μ :=
        lintegral_mono fun x ↦ enorm_mul_sub_mul_le (hχ01 (x + h))
          (by simpa [dist_eq_norm] using hχ.dist_le_mul (x + h) x)
    _ = (∫⁻ x, ENNReal.ofReal (χ (x + h) * |A (x + h) - g (x + h)|) ∂μ +
          ∫⁻ x, ENNReal.ofReal (χ (x + h) * |A x - g x|) ∂μ) +
        (∫⁻ x, ‖A (x + h) - A x‖ₑ ∂μ + ∫⁻ x, ENNReal.ofReal (L * ‖h‖ * |g x|) ∂μ) := by
      rw [lintegral_add_left' hT13, lintegral_add_left' hT1,
        lintegral_add_left' (by fun_prop)]
    _ ≤ (ENNReal.ofReal (L * r * ∫ x, |g x| ∂μ) + ENNReal.ofReal (L * r * ∫ x, |g x| ∂μ)) +
        (μ (ball h r ∆ ball (0 : E) r) / μ (ball (0 : E) r) * ∫⁻ x, ‖g x‖ₑ ∂μ +
          ENNReal.ofReal (L * ‖h‖ * ∫ x, |g x| ∂μ)) := by
      rw [h4]
      gcongr
      exact lintegral_enorm_ballAverage_add_sub_ballAverage_le hg h
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

/-- **Uniformly small translation increments.** Let `χ` be an `L`-Lipschitz cutoff with values in
`[0, 1]`, and let `G` be a family of integrable functions with `∫ |g| ≤ M`, each with the
sub-mean-value property at every scale `r ≤ η` near the support of `χ`. Then the translation
increments of the functions `χ g`, `g ∈ G`, are uniformly small in `L¹`. -/
private theorem exists_forall_lintegral_enorm_mul_comp_add_sub_le {χ : E → ℝ} {L : ℝ≥0}
    (hχ : LipschitzWith L χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M) {G : Set (E → ℝ)} (hG : ∀ g ∈ G, Integrable g μ)
    (hGM : ∀ g ∈ G, ∫ x, |g x| ∂μ ≤ M)
    (hGsub : ∀ g ∈ G, ∀ r, 0 < r → r ≤ η →
      ∀ᵐ x ∂μ, x ∈ cthickening η (tsupport χ) → g x ≤ ballAverage μ r g x)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g ∈ G, ∀ h : E, ‖h‖ < δ →
      ∫⁻ x, ‖χ (x + h) * g (x + h) - χ x * g x‖ₑ ∂μ ≤ ε := by
  -- The three error terms of the translation estimate, each made at most `ε' / 3`.
  set ε' : ℝ := (min ε 1).toReal
  have hε1 : min ε 1 ≠ ∞ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top |>.ne
  have hε' : 0 < ε' := ENNReal.toReal_pos (lt_min hε one_pos).ne' hε1
  have h6 : 0 < 6 * ((L : ℝ) * M + 1) := by positivity
  set r := min η (ε' / (6 * (L * M + 1)))
  have hr : 0 < r := lt_min hη (div_pos hε' h6)
  have hrM : 2 * (L * r * M) ≤ ε' / 3 := by
    have hle := (le_div_iff₀ h6).1 (min_le_right η (ε' / (6 * (L * M + 1))))
    nlinarith [hr.le, L.coe_nonneg]
  have hlim : Tendsto (fun h : E ↦ μ (ball h r ∆ ball (0 : E) r) / μ (ball (0 : E) r) *
      ENNReal.ofReal M) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.div_const
      (Measure.tendsto_addHaar_ball_symmDiff_ball μ r) (Or.inr (measure_ball_pos μ 0 hr).ne'))
      (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨δ₁, hδ₁, hδ₁lim⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < ε' / 3))))
  refine ⟨min δ₁ (min η (ε' / (3 * (L * M + 1)))), lt_min hδ₁ (lt_min hη (by positivity)),
    fun g hg h hh ↦ ?_⟩
  have hhη : ‖h‖ ≤ η := (hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hhL : L * ‖h‖ * M ≤ ε' / 3 := by
    have hle := (le_div_iff₀ (by positivity)).1
      (hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    nlinarith [norm_nonneg h, L.coe_nonneg]
  have hsubh : ∀ᵐ x ∂μ, (x ∈ tsupport χ ∨ x + h ∈ tsupport χ) → g x ≤ ballAverage μ r g x := by
    filter_upwards [hGsub g hg r hr (min_le_left _ _)] with x hx hxs
    refine hx ?_
    rcases hxs with hxs | hxs
    · exact self_subset_cthickening _ hxs
    · exact mem_cthickening_of_dist_le x (x + h) η _ hxs (by simpa [dist_eq_norm] using hhη)
  calc ∫⁻ x, ‖χ (x + h) * g (x + h) - χ x * g x‖ₑ ∂μ
      ≤ ENNReal.ofReal (2 * (L * r * ∫ x, |g x| ∂μ)) +
          (μ (ball h r ∆ ball (0 : E) r) / μ (ball (0 : E) r) * ∫⁻ x, ‖g x‖ₑ ∂μ +
            ENNReal.ofReal (L * ‖h‖ * ∫ x, |g x| ∂μ)) :=
        lintegral_enorm_mul_comp_add_sub_le hχ hχ01 (hG g hg) hr h hsubh
    _ ≤ ENNReal.ofReal (ε' / 3) + (ENNReal.ofReal (ε' / 3) + ENNReal.ofReal (ε' / 3)) := by
        gcongr
        · exact hrM.trans' (by gcongr; exact hGM g hg)
        · refine le_trans ?_ (hδ₁lim (by simpa using hh.trans_le (min_le_left _ _))).le
          gcongr
          exact (ofReal_integral_norm_eq_lintegral_eNorm (hG g hg)).symm.trans_le
            (ENNReal.ofReal_le_ofReal (hGM g hg))
        · exact hhL.trans' (by gcongr; exact hGM g hg)
    _ = min ε 1 := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc, add_thirds,
          ENNReal.ofReal_toReal hε1]
    _ ≤ ε := min_le_left _ _

/-- **The Fréchet–Kolmogorov step.** Under the hypotheses of
`exists_forall_lintegral_enorm_mul_comp_add_sub_le`, the functions `χ g`, `g ∈ G`, form a
totally bounded subset of `L¹(μ)`. -/
private theorem totallyBounded_setOf_ae_eq_mul {χ : E → ℝ} {L : ℝ≥0}
    (hχ : LipschitzWith L χ) (hχc : HasCompactSupport χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M) {G : Set (E → ℝ)} (hG : ∀ g ∈ G, Integrable g μ)
    (hGM : ∀ g ∈ G, ∫ x, |g x| ∂μ ≤ M)
    (hGsub : ∀ g ∈ G, ∀ r, 0 < r → r ≤ η →
      ∀ᵐ x ∂μ, x ∈ cthickening η (tsupport χ) → g x ≤ ballAverage μ r g x) :
    TotallyBounded {f : Lp ℝ 1 μ | ∃ g ∈ G, f =ᵐ[μ] fun x ↦ χ x * g x} := by
  have hm (g : E → ℝ) (hg : g ∈ G) : AEStronglyMeasurable (fun x ↦ χ x * g x) μ :=
    hχ.continuous.aestronglyMeasurable.mul (hG g hg).aestronglyMeasurable
  refine totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl ENNReal.one_ne_top
    hχc.isCompact.isBounded (fun f ⟨g, _, hf⟩ ↦ ?_) (M := ENNReal.ofReal M)
    ENNReal.ofReal_ne_top (fun f ⟨g, hg, hf⟩ ↦ ?_) fun ε hε ↦ ?_
  · filter_upwards [hf] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  · rw [eLpNorm_congr_ae hf, eLpNorm_one_eq_lintegral_eNorm (hm g hg)]
    refine (lintegral_mono fun x ↦ ?_).trans ((ofReal_integral_norm_eq_lintegral_eNorm
      (hG g hg)).symm.trans_le (ENNReal.ofReal_le_ofReal (hGM g hg)))
    rw [eNorm_mul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
    exact ENNReal.ofReal_le_one.2 (hχ01 x).2
  obtain ⟨δ, hδ, hδε⟩ :=
    exists_forall_lintegral_enorm_mul_comp_add_sub_le hχ hχ01 hη hM hG hGM hGsub hε
  refine ⟨δ, hδ, fun f ⟨g, hg, hf⟩ h hh ↦ ?_⟩
  have hτ : MeasurePreserving (· + h) μ μ := measurePreserving_add_right μ h
  have hfh : (fun x ↦ f (x + h) - f x) =ᵐ[μ] fun x ↦ χ (x + h) * g (x + h) - χ x * g x :=
    (hτ.quasiMeasurePreserving.ae_eq_comp hf).sub hf
  have hmh : AEStronglyMeasurable (fun x ↦ χ (x + h) * g (x + h) - χ x * g x) μ :=
    ((hm g hg).comp_measurePreserving hτ).sub (hm g hg)
  rw [eLpNorm_congr_ae hfh, eLpNorm_one_eq_lintegral_eNorm hmh]
  exact hδε g hg h hh

/-- **Compactness of functions with the sub-mean-value property.** Let `S` be a family of
functions, locally integrable on the open set `U`, each with the sub-mean-value property
`u x ≤ ⨍ z in ball x r, u z ∂μ` at almost every `x ∈ U` for every ball with `closedBall x r ⊆ U`.
If `S` is bounded in `L¹_loc(U)`, that is `∫_L |u|` is bounded over `S` for every compact
`L ⊆ U`, then for every compact `K ⊆ U` the restrictions to `K` of the members of `S` form a
totally bounded subset of `L¹(K)`. -/
theorem totallyBounded_of_ae_le_setAverage_ball {U K : Set E} (hU : IsOpen U) {S : Set (E → ℝ)}
    (hu : ∀ u ∈ S, LocallyIntegrableOn u U μ)
    (hsub : ∀ u ∈ S, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      u x ≤ ⨍ z in ball x r, u z ∂μ)
    (hbdd : ∀ L, IsCompact L → L ⊆ U → ∃ M, ∀ u ∈ S, ∫ x in L, |u x| ∂μ ≤ M)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    TotallyBounded {f : Lp ℝ 1 (μ.restrict K) | ∃ u ∈ S, f =ᵐ[μ.restrict K] u} := by
  -- A Lipschitz cutoff `χ`, equal to one on `K` and supported in `K₀ ⊆ cthickening (ε / 3) K`,
  -- whose closed `2ε / 3`-neighbourhood `W` is a compact subset of `U`.
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, hχ, hχc, hχ01, hχK, hK₀⟩ := hK.exists_lipschitzWith_cutoff (η := ε / 3)
    (by positivity)
  set K₀ := tsupport χ
  set W := cthickening (2 * (ε / 3)) K₀
  have hWc : IsCompact W := hχc.isCompact.cthickening
  have hWU : W ⊆ U := ((cthickening_subset_of_subset _ hK₀).trans
    ((cthickening_cthickening_subset (by positivity) (by positivity) K).trans
      (cthickening_mono (by linarith) K))).trans hεU
  have hKW : K ⊆ W := fun x hx ↦
    self_subset_cthickening K₀ (subset_tsupport χ (by simp [hχK x hx]))
  obtain ⟨M, hM⟩ := hbdd W hWc hWU
  -- The members of `S`, cut off to `W`, are integrable with the sub-mean-value property at scales
  -- `r ≤ ε / 3` near `K₀`.
  have hgM (u : E → ℝ) (hu' : u ∈ S) : ∫ x, |W.indicator u x| ∂μ ≤ max M 0 := by
    have : (fun x ↦ |W.indicator u x|) = W.indicator fun x ↦ |u x| := by
      ext x
      by_cases hx : x ∈ W <;> simp [hx]
    rw [this, integral_indicator hWc.measurableSet]
    exact (hM u hu').trans (le_max_left _ _)
  have hgsub (u : E → ℝ) (hu' : u ∈ S) (r : ℝ) (hr : 0 < r) (hrη : r ≤ ε / 3) :
      ∀ᵐ x ∂μ, x ∈ cthickening (ε / 3) K₀ →
        W.indicator u x ≤ ballAverage μ r (W.indicator u) x := by
    filter_upwards [hsub u hu'] with x hx hxK
    have hball : closedBall x r ⊆ W :=
      (closedBall_subset_cthickening hxK r).trans
        ((cthickening_cthickening_subset hr.le (by positivity) K₀).trans
          (cthickening_mono (by linarith) K₀))
    have hxW : x ∈ W := hball (mem_closedBall_self hr.le)
    rw [ballAverage_apply, setAverage_congr_fun measurableSet_ball
      (ae_of_all _ fun z hz ↦ indicator_of_mem (hball (ball_subset_closedBall hz)) u)]
    simpa [indicator_of_mem hxW] using hx (hWU hxW) r hr (hball.trans hWU)
  have hgi (u : E → ℝ) (hu' : u ∈ S) : Integrable (W.indicator u) μ :=
    ((hu u hu').integrableOn_compact_subset hWU hWc).integrable_indicator hWc.measurableSet
  have hT := totallyBounded_setOf_ae_eq_mul hχ hχc hχ01 (η := ε / 3) (by positivity)
    (le_max_right M 0)
    (G := W.indicator '' S) (by rintro _ ⟨u, hu', rfl⟩; exact hgi u hu')
    (by rintro _ ⟨u, hu', rfl⟩; exact hgM u hu') (by rintro _ ⟨u, hu', rfl⟩; exact hgsub u hu')
  refine totallyBounded_restrict_of_forall_eqOn (g := fun u x ↦ χ x * W.indicator u x)
    hK.measurableSet (fun u hu' ↦ ?_) (fun u _ x hx ↦ ?_) (by simpa using hT)
  · refine memLp_one_iff_integrable.2 ((hgi u hu').bdd_mul (c := 1)
      hχ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_of_nonneg (hχ01 x).1]
    exact (hχ01 x).2
  · simp [hχK x hx, indicator_of_mem (hKW hx)]

/-- **Sequential compactness of functions with the sub-mean-value property in `L¹_loc`.** Let
`u n` be functions, locally integrable on the open set `U`, each with the sub-mean-value property
`u n x ≤ ⨍ z in ball x r, u n z ∂μ` at almost every `x ∈ U` for every ball with
`closedBall x r ⊆ U`, and bounded in `L¹_loc(U)`: `∫_K |u n|` is bounded in `n` for every compact
`K ⊆ U`. Then a subsequence converges in `L¹_loc(U)` to a locally integrable function `v`: for
every compact `K ⊆ U`, `∫_K |u (φ j) - v| → 0`.

This is the compactness half of Hartogs' lemma (Hörmander, Theorem 4.1.9): no upper bound on the
`u n` is needed beyond the `L¹_loc` bound. -/
theorem exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball {U : Set E}
    (hU : IsOpen U) {u : ℕ → E → ℝ} (hu : ∀ n, LocallyIntegrableOn (u n) U μ)
    (hsub : ∀ n, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      u n x ≤ ⨍ z in ball x r, u n z ∂μ)
    (hbdd : ∀ K, IsCompact K → K ⊆ U → ∃ M, ∀ n, ∫ x in K, |u n x| ∂μ ≤ M) :
    ∃ v : E → ℝ, LocallyIntegrableOn v U μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K, IsCompact K → K ⊆ U →
        Tendsto (fun j ↦ ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  refine exists_subseq_tendsto_setLIntegral_enorm_sub_of_isCompact_closure hU
    (fun n K hK hKU ↦ (hu n).integrableOn_compact_subset hKU hK) fun K hK hKU ↦ ?_
  have h := totallyBounded_of_ae_le_setAverage_ball (S := range u) hU
    (by rintro _ ⟨n, rfl⟩; exact hu n) (by rintro _ ⟨n, rfl⟩; exact hsub n)
    (fun L hL hLU ↦ let ⟨M, hM⟩ := hbdd L hL hLU; ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩)
    hK hKU
  simpa using h.closure.isCompact_of_isClosed isClosed_closure

/-! ### The super-mean-value property

Superharmonic functions satisfy the reverse inequality `⨍ z in ball x r, u z ∂μ ≤ u x`, the sign
used by `TauCeti.ae_setAverage_ball_le_of_tendsto_setLIntegral_enorm_sub`. Negation turns it into
the sub-mean-value property, so the compactness statements above transfer. -/

/-- **Compactness of functions with the super-mean-value property.** Let `S` be a family of
functions, locally integrable on the open set `U`, each with the super-mean-value property
`⨍ z in ball x r, u z ∂μ ≤ u x` at almost every `x ∈ U` for every ball with
`closedBall x r ⊆ U`. If `S` is bounded in `L¹_loc(U)`, then for every compact `K ⊆ U` the
restrictions to `K` of the members of `S` form a totally bounded subset of `L¹(K)`. This is
`TauCeti.totallyBounded_of_ae_le_setAverage_ball` applied to the negatives. -/
theorem totallyBounded_of_ae_setAverage_ball_le {U K : Set E} (hU : IsOpen U)
    {S : Set (E → ℝ)} (hu : ∀ u ∈ S, LocallyIntegrableOn u U μ)
    (hsup : ∀ u ∈ S, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      ⨍ z in ball x r, u z ∂μ ≤ u x)
    (hbdd : ∀ L, IsCompact L → L ⊆ U → ∃ M, ∀ u ∈ S, ∫ x in L, |u x| ∂μ ≤ M)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    TotallyBounded {f : Lp ℝ 1 (μ.restrict K) | ∃ u ∈ S, f =ᵐ[μ.restrict K] u} := by
  have h := totallyBounded_of_ae_le_setAverage_ball (S := Neg.neg '' S) hU
    (by rintro _ ⟨u, hu', rfl⟩; exact (hu u hu').neg)
    (by
      rintro _ ⟨u, hu', rfl⟩
      filter_upwards [hsup u hu'] with x hx hxU r hr hrU
      simpa [average_neg] using hx hxU r hr hrU)
    (fun L hL hLU ↦ let ⟨M, hM⟩ := hbdd L hL hLU
      ⟨M, by rintro _ ⟨u, hu', rfl⟩; simpa using hM u hu'⟩)
    hK hKU
  refine (h.image uniformContinuous_neg).subset ?_
  rintro f ⟨u, hu', hf⟩
  refine ⟨-f, ⟨-u, ⟨u, hu', rfl⟩, ?_⟩, neg_neg f⟩
  filter_upwards [Lp.coeFn_neg f, hf] with x h₁ h₂
  rw [h₁, Pi.neg_apply, Pi.neg_apply, h₂]

/-- **Sequential compactness of functions with the super-mean-value property in `L¹_loc`.** Let
`u n` be functions, locally integrable on the open set `U`, each with the super-mean-value property
`⨍ z in ball x r, u n z ∂μ ≤ u n x` at almost every `x ∈ U` for every ball with
`closedBall x r ⊆ U`, and bounded in `L¹_loc(U)`. Then a subsequence converges in `L¹_loc(U)` to a
locally integrable function `v`: for every compact `K ⊆ U`, `∫_K |u (φ j) - v| → 0`. This is
`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball` applied to the
negatives; `TauCeti.ae_setAverage_ball_le_of_tendsto_setLIntegral_enorm_sub` then gives `v` the
super-mean-value property. -/
theorem exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_setAverage_ball_le {U : Set E}
    (hU : IsOpen U) {u : ℕ → E → ℝ} (hu : ∀ n, LocallyIntegrableOn (u n) U μ)
    (hsup : ∀ n, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      ⨍ z in ball x r, u n z ∂μ ≤ u n x)
    (hbdd : ∀ K, IsCompact K → K ⊆ U → ∃ M, ∀ n, ∫ x in K, |u n x| ∂μ ≤ M) :
    ∃ v : E → ℝ, LocallyIntegrableOn v U μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K, IsCompact K → K ⊆ U →
        Tendsto (fun j ↦ ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball hU
      (u := fun n ↦ -u n) (fun n ↦ (hu n).neg)
      (fun n ↦ by
        filter_upwards [hsup n] with x hx hxU r hr hrU
        simpa [average_neg] using hx hxU r hr hrU)
      (fun K hK hKU ↦ let ⟨M, hM⟩ := hbdd K hK hKU; ⟨M, fun n ↦ by simpa using hM n⟩)
  refine ⟨-v, hv.neg, φ, hφ, fun K hK hKU ↦ (hlim K hK hKU).congr fun j ↦
    lintegral_congr fun x ↦ ?_⟩
  rw [← eNorm_neg]
  congr 1
  simp only [Pi.neg_apply]
  ring

end TauCeti
