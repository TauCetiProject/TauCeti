/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Analytic estimates for local limit theorems

Fourier-analytic proofs of local limit theorems compare functions `f i`, the characteristic
functions of normalized sums, with the characteristic function `g` of the limit law. Let `a i → ∞`
be the norming scale. On the central window `|u| ≤ δ a i` the functions `f i` are dominated by an
integrable `G`, so dominated convergence gives

`∫ ‖1_{|u| ≤ δ a i} f i u - g(u)‖ du → 0`

as soon as `f i u → g(u)` almost everywhere. If moreover `‖f i u‖ ≤ e i` for `δ a i < |u| ≤ T a i`,
with `a i * e i → 0`, then the same holds on the wider window `|u| ≤ T a i`, since the extra piece
contributes at most `2 T a i * e i`. For a lattice law of maximal span `d` this is used with
`T = π / d` and `e n = η ^ n`, `η < 1`.

For a limit theorem at the scale `a n = √n`, `f n u = χ(u / √n)ⁿ`, where `χ` is the characteristic
function of a centred summand. A Gaussian bound `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ` then dominates
the powers by `G u = exp (-c u²)`. The frequencies outside the central window are handled
separately, by bounds specific to the lattice or density case.

When the summands have an infinite second moment there is no Gaussian limit to compare with, and
`‖χ(v)‖² ≤ 1 - M v²` holds near `0` for every `M`. Then
`√n ∫_{-T}^{T} ‖χ‖ⁿ ≤ √(2π / M) + 2 T √n ηⁿ`, which is as small as we like for large `n`: this
is how the local probabilities `√n · P(Sₙ = k)` are shown to tend to `0` uniformly in that case.

## Main results

* `TauCeti.Probability.integrable_of_tendsto_of_norm_le_of_abs_le_mul`: the pointwise limit `g` is
  integrable.
* `TauCeti.Probability.tendsto_integral_norm_indicator_Icc_sub`: the integral over the central
  window tends to `0`.
* `TauCeti.Probability.tendsto_integral_norm_indicator_Ioc_sub`: the same on the window
  `|u| ≤ T a i`, given a bound `e i` with `a i * e i → 0` outside the central window.
* `TauCeti.Probability.integrable_norm_indicator_Icc_pow_sub`,
  `TauCeti.Probability.tendsto_integral_norm_indicator_Icc_pow_sub`: the central window at the scale
  `√n`.
* `TauCeti.Probability.integral_norm_pow_le_sqrt_add`: if instead `‖χ(v)‖² ≤ 1 - M v²` for
  `|v| < δ`, then `∫_{-T}^{T} ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 T ηⁿ`.
* `TauCeti.Probability.inv_two_pi_mul_sqrt_mul_sqrt_eq`: for `M = 2 / (π ε²)`, the Gaussian part
  `(2π)⁻¹ √n √(2π / (n M))` of these bounds is `ε / 2`.
* `TauCeti.Probability.integrable_pow_comp_div_sqrt`: `χ(t / √n)ⁿ` is integrable for `n ≥ ν`
  when `‖χ‖ ≤ 1` and `‖χ‖^ν` is integrable.
* `TauCeti.Probability.integrable_of_tendsto_pow_comp_div_sqrt`: the pointwise limit `g` of
  `χ(u / √n)ⁿ` is integrable under the Gaussian bound near `0`.
* `TauCeti.Probability.tendsto_integral_norm_pow_sub`: `∫ ‖χ(u / √n)ⁿ - g(u)‖ du → 0` on the whole
  line, given in addition a bound `‖χ‖ ≤ η < 1` on `δ ≤ |v|` and an integrable power `‖χ‖^ν`.
* `TauCeti.Probability.integral_norm_pow_le_sqrt_add_pow_sub_mul`: the bound of
  `TauCeti.Probability.integral_norm_pow_le_sqrt_add` on the whole line,
  `∫ ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 δ ηⁿ + η^(n - ν) ∫ ‖χ‖^ν`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, the proof of Theorem 3.5.3.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti.Probability

/-! ### General scales -/

section Scale

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → ℝ → ℂ} {g : ℝ → ℂ}
  {a e : ι → ℝ} {G : ℝ → ℝ} {δ T : ℝ}

omit [l.IsCountablyGenerated] in
/-- Let `a i → ∞`, and let `f i u → g(u)` for almost every `u`, with `‖f i u‖ ≤ G(u)` for
`|u| ≤ δ a i`, where `δ > 0`. Then `‖g‖ ≤ G` almost everywhere. -/
private theorem ae_norm_le_of_tendsto_of_norm_le_of_abs_le_mul [l.NeBot] (ha : Tendsto a l atTop)
    (hlim : ∀ᵐ u, Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hδ : 0 < δ)
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) : ∀ᵐ u, ‖g u‖ ≤ G u := by
  filter_upwards [hlim] with u hu
  refine le_of_tendsto hu.norm ?_
  filter_upwards [hsmall, (ha.const_mul_atTop hδ).eventually_ge_atTop |u|] with i hi hu
  exact hi u hu

/-- Let `a i → ∞`, and let `f i u → g(u)` for almost every `u`, with `‖f i u‖ ≤ G(u)` for
`|u| ≤ δ a i`, where `δ > 0` and `G` is integrable. Then `g` is integrable. -/
theorem integrable_of_tendsto_of_norm_le_of_abs_le_mul [l.NeBot]
    (hf : ∀ i, AEStronglyMeasurable (f i)) (ha : Tendsto a l atTop)
    (hlim : ∀ᵐ u, Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hδ : 0 < δ) (hG : Integrable G)
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) : Integrable g :=
  hG.mono' (aestronglyMeasurable_of_tendsto_ae l hf hlim)
    (ae_norm_le_of_tendsto_of_norm_le_of_abs_le_mul ha hlim hδ hsmall)

/-- The pointwise domination of the integrand on the window `|u| ≤ r`, where `‖f‖ ≤ G`, by
`‖G‖ + ‖g‖`. -/
private theorem norm_indicator_Icc_sub_le {f : ℝ → ℂ} {r : ℝ} (hf : ∀ u, |u| ≤ r → ‖f u‖ ≤ G u)
    (u : ℝ) : ‖(Set.Icc (-r) r).indicator f u - g u‖ ≤ ‖G u‖ + ‖g u‖ := by
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [Set.indicator_apply]
  split_ifs with hu
  · exact (hf u (abs_le.2 hu)).trans (Real.le_norm_self _)
  · simp

/-- The pointwise comparison between the windows `|u| ≤ R` and `|u| ≤ r`, for `r ≤ R`, when
`‖f u‖ ≤ e` for `r < |u| ≤ R`. The end point `-R` is excluded, as it lies in the second window only
when `r = R`. -/
private theorem norm_indicator_Ioc_sub_le {f : ℝ → ℂ} {r R e : ℝ} (hrR : r ≤ R)
    (hf : ∀ u, r < |u| → |u| ≤ R → ‖f u‖ ≤ e) {u : ℝ} (hu : u ≠ -R) :
    ‖(Set.Ioc (-R) R).indicator f u - g u‖ ≤
      ‖(Set.Icc (-r) r).indicator f u - g u‖ + (Set.Ioc (-R) R).indicator (fun _ ↦ |e|) u := by
  by_cases huR : u ∈ Set.Ioc (-R) R
  · by_cases hur : u ∈ Set.Icc (-r) r
    · simp [huR, hur]
    · have h := hf u (not_le.1 fun h ↦ hur (abs_le.1 h)) (abs_le.2 ⟨huR.1.le, huR.2⟩)
      simp only [Set.indicator_of_mem huR, Set.indicator_of_notMem hur, zero_sub, norm_neg]
      linarith [norm_sub_le (f u) (g u), le_abs_self e]
  · have hur : u ∉ Set.Icc (-r) r := fun h ↦
      huR ⟨((neg_le_neg hrR).trans h.1).lt_of_ne' hu, h.2.trans hrR⟩
    simp [huR, hur]

omit [l.IsCountablyGenerated] in
/-- If `f i u → g u` and `u` lies in the window `S i` eventually, then `‖1_{S i} f i u - g u‖ → 0`.
-/
private theorem tendsto_norm_indicator_sub {S : ι → Set ℝ} {u : ℝ}
    (hu : Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hS : ∀ᶠ i in l, u ∈ S i) :
    Tendsto (fun i ↦ ‖(S i).indicator (f i) u - g u‖) l (𝓝 0) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.1 hu).congr' ?_
  filter_upwards [hS] with i hi
  rw [Set.indicator_of_mem hi]

/-- **Dominated convergence on the central window.** Let `a i → ∞`, and let `f i u → g(u)` for
almost every `u`, with `‖f i u‖ ≤ G(u)` for `|u| ≤ δ a i`, where `δ > 0` and `G` is integrable. Then
`∫ ‖1_{|u| ≤ δ a i} f i u - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_indicator_Icc_sub (ha : Tendsto a l atTop)
    (hlim : ∀ᵐ u, Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hδ : 0 < δ) (hG : Integrable G)
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) :
    Tendsto (fun i ↦ ∫ u, ‖(Set.Icc (-(δ * a i)) (δ * a i)).indicator (f i) u - g u‖) l
      (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hg := ae_norm_le_of_tendsto_of_norm_le_of_abs_le_mul ha hlim hδ hsmall
  refine tendsto_integral_zero_of_dominated_convergence (hG.norm.add hG.norm)
    (hsmall.mono fun i hi ↦ hg.mono fun u hu ↦ ?_) (hlim.mono fun u hu ↦ ?_)
  · rw [norm_norm]
    exact (norm_indicator_Icc_sub_le hi u).trans
      (add_le_add_right (hu.trans (Real.le_norm_self _)) _)
  exact tendsto_norm_indicator_sub hu
    (((ha.const_mul_atTop hδ).eventually_ge_atTop |u|).mono fun i hi ↦ abs_le.1 hi)

/-- **Dominated convergence on growing windows.** Let `a i → ∞`, and let `f i u → g(u)` for almost
every `u`. Suppose that `‖f i u‖ ≤ G(u)` for `|u| ≤ δ a i`, where `δ > 0` and `G` is integrable,
and that `‖f i u‖ ≤ e i` for `δ a i < |u| ≤ T a i`, where `T > 0` and `a i * e i → 0`. Then
`∫ ‖1_{|u| ≤ T a i} f i u - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_indicator_Ioc_sub (ha : Tendsto a l atTop)
    (hlim : ∀ᵐ u, Tendsto (fun i ↦ f i u) l (𝓝 (g u))) (hδ : 0 < δ) (hG : Integrable G)
    (hsmall : ∀ᶠ i in l, ∀ u, |u| ≤ δ * a i → ‖f i u‖ ≤ G u) (hT : 0 < T)
    (hfar : ∀ᶠ i in l, ∀ u, δ * a i < |u| → |u| ≤ T * a i → ‖f i u‖ ≤ e i)
    (he : Tendsto (fun i ↦ a i * e i) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ u, ‖(Set.Ioc (-(T * a i)) (T * a i)).indicator (f i) u - g u‖) l
      (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- If `T < δ`, then the window `|u| ≤ T a i` is itself central.
  wlog hδT : δ ≤ T generalizing δ
  · refine this hT ?_ (.of_forall fun i u h₁ h₂ ↦ absurd h₂ h₁.not_ge) le_rfl
    filter_upwards [hsmall, ha.eventually_ge_atTop 0] with i hi hai u hu
    exact hi u (hu.trans (mul_le_mul_of_nonneg_right (not_le.1 hδT).le hai))
  -- Up to the null set `{-(T * a i)}`, the integrand `F i` exceeds `E i = 1_{|u| ≤ T a i} |e i|` by
  -- at most the integrand of the central window. So `∫ (F i - E i)⁺ → 0`, and `∫ E i → 0`.
  set F : ι → ℝ → ℝ := fun i u ↦ ‖(Set.Ioc (-(T * a i)) (T * a i)).indicator (f i) u - g u‖
  set E : ι → ℝ → ℝ := fun i ↦ (Set.Ioc (-(T * a i)) (T * a i)).indicator fun _ ↦ |e i|
  have hH : ∀ᶠ i in l, ∀ u ≠ -(T * a i), ‖max (F i u - E i u) 0‖ ≤
      ‖(Set.Icc (-(δ * a i)) (δ * a i)).indicator (f i) u - g u‖ := by
    filter_upwards [hfar, ha.eventually_ge_atTop 0] with i hfar hai u hu
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_iff_le_add.2 (norm_indicator_Ioc_sub_le
      (mul_le_mul_of_nonneg_right hδT hai) hfar hu)) (norm_nonneg _)
  have hg := ae_norm_le_of_tendsto_of_norm_le_of_abs_le_mul ha hlim hδ hsmall
  have hHG : ∀ᶠ i in l, ∀ᵐ u, ‖max (F i u - E i u) 0‖ ≤ ‖G u‖ + ‖G u‖ := by
    filter_upwards [hH, hsmall] with i hi hsmall
    filter_upwards [Measure.ae_ne volume (-(T * a i)), hg] with u hne hu
    exact (hi u hne).trans ((norm_indicator_Icc_sub_le hsmall u).trans
      (add_le_add_right (hu.trans (Real.le_norm_self _)) _))
  have hH₀ : ∀ᵐ u, Tendsto (fun i ↦ max (F i u - E i u) 0) l (𝓝 0) := by
    filter_upwards [hlim] with u hu
    refine squeeze_zero (fun i ↦ le_max_right _ _) (fun i ↦ ?_)
      (tendsto_norm_indicator_sub (S := fun i ↦ Set.Ioc (-(T * a i)) (T * a i)) hu
        (((ha.const_mul_atTop hT).eventually_gt_atTop |u|).mono fun i hi ↦
          Set.Ioo_subset_Ioc_self (abs_lt.1 hi)))
    exact max_le (sub_le_self _ (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)) (norm_nonneg _)
  have hlim₀ := (tendsto_integral_zero_of_dominated_convergence (hG.norm.add hG.norm) hHG hH₀).add
    (he.abs.const_mul (2 * T))
  rw [abs_zero, mul_zero, add_zero] at hlim₀
  refine squeeze_zero' (.of_forall fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ hlim₀
  filter_upwards [ha.eventually_ge_atTop 0] with i hai
  have hE : ∫ u, E i u = 2 * T * |a i * e i| := by
    rw [integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc_of_le (by linarith [mul_nonneg hT.le hai]), smul_eq_mul, abs_mul,
      abs_of_nonneg hai]
    ring
  rw [← hE]
  by_cases hF : Integrable (F i)
  · have hEi : Integrable (E i) :=
      (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
    exact (integral_mono hF ((hF.sub hEi).pos_part.add hEi) fun u ↦
      sub_le_iff_le_add.1 (le_max_left _ _)).trans_eq (integral_add (hF.sub hEi).pos_part hEi)
  · rw [integral_undef hF]
    exact add_nonneg (integral_nonneg fun _ ↦ le_max_right _ _)
      (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)

end Scale

/-! ### Powers at the scale `√n` -/

variable {χ g : ℝ → ℂ} {δ c η T : ℝ}

/-- On the window `|u| ≤ δ √n`, a bound `‖χ v‖ ≤ exp (-c v²)` for `|v| ≤ δ` gives
`‖χ (u / √n) ^ n‖ ≤ exp (-c u²)`. -/
private theorem norm_pow_comp_div_sqrt_le
    (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) {n : ℕ} {u : ℝ}
    (hu : |u| ≤ δ * √n) : ‖χ (u / √n) ^ n‖ ≤ Real.exp (-c * u ^ 2) := by
  rw [norm_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : u = 0 := by simpa using hu
    simp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hv : |u / √n| ≤ δ := by rwa [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
  calc ‖χ (u / √n)‖ ^ n ≤ Real.exp (-c * (u / √n) ^ 2) ^ n := by
        gcongr
        exact hsmall _ hv
    _ = Real.exp (-c * u ^ 2) := by
        rw [← Real.exp_natCast_mul, div_pow, Real.sq_sqrt (by positivity)]
        field_simp

/-- If `χ` is measurable with `‖χ v‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `c > 0`, and `g` is
integrable, then `u ↦ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖` is integrable. -/
theorem integrable_norm_indicator_Icc_pow_sub (hχ : Measurable χ) (hg : Integrable g)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (n : ℕ) :
    Integrable fun u ↦ ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖ :=
  ((integrable_exp_neg_mul_sq hc).norm.add hg.norm).mono'
    ((((hχ.comp (measurable_id.div_const _)).pow_const n).aestronglyMeasurable.indicator
      measurableSet_Icc).sub hg.1).norm
    (.of_forall fun u ↦ by
      rw [norm_norm]
      exact norm_indicator_Icc_sub_le (fun _ hu ↦ norm_pow_comp_div_sqrt_le hsmall hu) u)

/-- **Dominated convergence on the central window, at the scale `√n`.** Let `χ(u / √n)ⁿ → g(u)`
pointwise, and `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `δ, c > 0`. Then
`∫ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_indicator_Icc_pow_sub
    (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u)))
    (hδ : 0 < δ) (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) atTop (𝓝 0) :=
  tendsto_integral_norm_indicator_Icc_sub
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (.of_forall hlim) hδ
    (integrable_exp_neg_mul_sq hc) (.of_forall fun _ _ hu ↦ norm_pow_comp_div_sqrt_le hsmall hu)

/-- **The bound behind the local limit theorem with an infinite second moment.** Let `χ` be
measurable, with `‖χ v‖ ^ 2 ≤ 1 - M v²` for `|v| < δ` and `‖χ v‖ ≤ η` for `δ ≤ |v| ≤ T`, where
`M > 0` and `η ≥ 0`. Then for `n ≥ 1`, `∫_{-T}^{T} ‖χ v‖ⁿ dv ≤ √(2π / (n M)) + 2 T ηⁿ`. -/
theorem integral_norm_pow_le_sqrt_add {M : ℝ} (hχ : Measurable χ) (hM : 0 < M) (hT : 0 ≤ T)
    (hη : 0 ≤ η) (hsmall : ∀ v, |v| < δ → M * v ^ 2 ≤ 1 - ‖χ v‖ ^ 2)
    (hfar : ∀ v, δ ≤ |v| → |v| ≤ T → ‖χ v‖ ≤ η) {n : ℕ} (hn : n ≠ 0) :
    ∫ v in -T..T, ‖χ v‖ ^ n ≤ √(2 * Real.pi / (n * M)) + 2 * T * η ^ n := by
  have hb : 0 < n * M / 2 := by positivity
  -- Pointwise, `‖χ v‖ⁿ ≤ exp (-(n M / 2) v²)` near `0`, as `1 - x ≤ exp (-x)`, and `≤ ηⁿ` away.
  have hpt (v : ℝ) (hv : |v| ≤ T) : ‖χ v‖ ^ n ≤ Real.exp (-(n * M / 2) * v ^ 2) + η ^ n := by
    rcases lt_or_ge |v| δ with hvδ | hvδ
    · have h1 : ‖χ v‖ ≤ Real.exp (-(M / 2) * v ^ 2) := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
        rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-(M / 2) * v ^ 2) = -(M * v ^ 2) by
          push_cast; ring]
        linarith [Real.add_one_le_exp (-(M * v ^ 2)), hsmall v hvδ]
      calc _ ≤ Real.exp (-(M / 2) * v ^ 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
        _ = Real.exp (-(n * M / 2) * v ^ 2) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (hfar v hvδ hv) n).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hexp : Continuous fun v : ℝ ↦ Real.exp (-(n * M / 2) * v ^ 2) := by fun_prop
  have hg := (hexp.add (continuous_const (y := η ^ n))).intervalIntegrable (μ := volume) (-T) T
  have hf : IntervalIntegrable (fun v ↦ ‖χ v‖ ^ n) volume (-T) T := by
    refine hg.mono_fun' (by fun_prop) ((ae_restrict_iff' measurableSet_uIoc).2
      (.of_forall fun v hv ↦ ?_))
    rw [Set.uIoc_of_le (neg_le_self hT)] at hv
    simp only [Pi.add_apply, norm_pow, norm_norm]
    exact hpt v (abs_le.2 ⟨hv.1.le, hv.2⟩)
  calc ∫ v in -T..T, ‖χ v‖ ^ n
      ≤ ∫ v in -T..T, (Real.exp (-(n * M / 2) * v ^ 2) + η ^ n) :=
        intervalIntegral.integral_mono_on (neg_le_self hT) hf hg
          fun v hv ↦ hpt v (abs_le.2 hv)
    _ = (∫ v in -T..T, Real.exp (-(n * M / 2) * v ^ 2)) + 2 * T * η ^ n := by
        rw [intervalIntegral.integral_add (hexp.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ √(2 * Real.pi / (n * M)) + 2 * T * η ^ n := by
        gcongr
        rw [intervalIntegral.integral_of_le (neg_le_self hT),
          show 2 * Real.pi / (n * M) = Real.pi / (n * M / 2) by field_simp, ← integral_gaussian]
        exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

/-- The Gaussian part of the bound with an infinite second moment: for `M = 2 / (π ε²)`,
`(2π)⁻¹ √n √(2π / (n M)) = ε / 2`. -/
theorem inv_two_pi_mul_sqrt_mul_sqrt_eq {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : n ≠ 0) :
    (2 * Real.pi)⁻¹ * (√(n : ℝ) * √(2 * Real.pi / (n * (2 / (Real.pi * ε ^ 2))))) = ε / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← Real.sqrt_mul (Nat.cast_nonneg _),
    show (n : ℝ) * (2 * Real.pi / (n * (2 / (Real.pi * ε ^ 2)))) = (Real.pi * ε) ^ 2 by
      field_simp,
    Real.sqrt_sq (by positivity)]
  field_simp

/-! ### Estimates on the whole line -/

/-- For `ν ≤ n`, the powers `χ(t / √n)ⁿ` are integrable when `‖χ‖ ≤ 1` and `‖χ‖^ν` is
integrable. -/
theorem integrable_pow_comp_div_sqrt (hχ : Measurable χ) (hχ1 : ∀ v, ‖χ v‖ ≤ 1) {ν n : ℕ}
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hνn : ν ≤ n) :
    Integrable fun t ↦ χ (t / √(n : ℝ)) ^ n := by
  have hn : √(n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 ((Nat.pos_of_ne_zero
      (ne_zero_of_integrable_norm_pow Real.volume_univ hν)).trans_le hνn))).ne'
  refine (hν.comp_div hn).mono'
    ((hχ.comp (measurable_id.div_const _)).pow_const n).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (hχ1 _) hνn

/-- Outside a window, `‖z‖ ≤ η` gives `‖z‖ⁿ ≤ η^(n - ν) ‖z‖^ν` for `ν ≤ n`. -/
private theorem norm_pow_le_pow_sub_mul {z : ℂ} (hz : ‖z‖ ≤ η) {ν n : ℕ} (hνn : ν ≤ n) :
    ‖z‖ ^ n ≤ η ^ (n - ν) * ‖z‖ ^ ν := by
  calc ‖z‖ ^ n = ‖z‖ ^ (n - ν) * ‖z‖ ^ ν := by rw [← pow_add, Nat.sub_add_cancel hνn]
    _ ≤ η ^ (n - ν) * ‖z‖ ^ ν := by gcongr

/-- The pointwise comparison between the whole line and the window `|u| ≤ δ √n`. -/
private theorem norm_pow_sub_le_indicator (hη : 0 ≤ η) (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η)
    {ν n : ℕ} (hνn : ν ≤ n) (hsn : 0 < √(n : ℝ)) (u : ℝ) :
    ‖χ (u / √n) ^ n - g u‖ ≤
      ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
        η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν := by
  by_cases hu : u ∈ Set.Icc (-(δ * √n)) (δ * √n)
  · rw [Set.indicator_of_mem hu]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hη _) (by positivity))
  have hv : δ ≤ |u / √n| := by
    rw [abs_div, abs_of_pos hsn, le_div_iff₀ hsn]
    by_contra h
    exact hu (abs_le.1 (not_le.1 h).le)
  rw [Set.indicator_of_notMem hu, zero_sub, norm_neg, add_comm]
  calc ‖χ (u / √n) ^ n - g u‖ ≤ ‖χ (u / √n) ^ n‖ + ‖g u‖ := norm_sub_le _ _
    _ ≤ η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν + ‖g u‖ := by
        rw [norm_pow]
        exact add_le_add_left (norm_pow_le_pow_sub_mul (hfar _ hv) hνn) _

/-- If `χ` is measurable with `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `δ, c > 0`, and
`χ(u / √n)ⁿ → g(u)` pointwise, then `g` is integrable. -/
theorem integrable_of_tendsto_pow_comp_div_sqrt (hχ : Measurable χ)
    (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hδ : 0 < δ)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) : Integrable g :=
  integrable_of_tendsto_of_norm_le_of_abs_le_mul
    (fun n ↦ ((hχ.comp (measurable_id.div_const _)).pow_const n).aestronglyMeasurable)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (.of_forall hlim) hδ
    (integrable_exp_neg_mul_sq hc) (.of_forall fun _ _ hu ↦ norm_pow_comp_div_sqrt_le hsmall hu)

/-- The case `δ > 0` and `g` integrable of `tendsto_integral_norm_pow_sub`. -/
private theorem tendsto_integral_norm_pow_sub_of_pos {ν : ℕ} (hχ : Measurable χ)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hg : Integrable g)
    (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hδ : 0 < δ)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (hη : η < 1)
    (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖χ (u / √n) ^ n - g u‖) atTop (𝓝 0) := by
  wlog hη₀ : 0 < η generalizing η
  · exact this (η := max η (1 / 2)) (max_lt hη (by norm_num))
      (fun v hv ↦ (hfar v hv).trans (le_max_left _ _)) (by positivity)
  set C := ∫ v, ‖χ v‖ ^ ν
  -- `√n η^(n - ν) C = (η^ν)⁻¹ √n ηⁿ C → 0`.
  have htail : Tendsto (fun n : ℕ ↦ (η ^ ν)⁻¹ * (√(n : ℝ) * η ^ n) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_sqrt_mul_pow_of_lt_one hη₀.le hη).const_mul (η ^ ν)⁻¹).mul_const C
  have hmain := (tendsto_integral_norm_indicator_Icc_pow_sub hlim hδ hc
    hsmall).add htail
  rw [zero_add] at hmain
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (max ν 1)).mono fun n hn ↦ ?_) hmain
  have hνn : ν ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hA := integrable_norm_indicator_Icc_pow_sub hχ hg hc hsmall n
  have hB : Integrable fun u ↦ η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν :=
    (hν.comp_div hsn.ne').const_mul _
  calc ∫ u, ‖χ (u / √n) ^ n - g u‖
      ≤ ∫ u, (‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
          η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hA.add hB)
          (.of_forall (norm_pow_sub_le_indicator hη₀.le hfar hνn hsn))
    _ = (∫ u, ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖) +
          (η ^ ν)⁻¹ * (√n * η ^ n) * C := by
        rw [integral_add hA hB, integral_const_mul,
          Measure.integral_comp_div (fun v ↦ ‖χ v‖ ^ ν), abs_of_pos hsn, smul_eq_mul,
          pow_sub₀ _ hη₀.ne' hνn]
        ring

/-- **Dominated convergence on the whole line.** Let `χ` be measurable with
`χ(u / √n)ⁿ → g(u)` pointwise, `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `c > 0`, and
`‖χ(v)‖ ≤ η < 1` for `δ ≤ |v|`, and let `‖χ‖^ν` be integrable for some `ν`. Then
`∫ ‖χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_pow_sub {ν : ℕ} (hχ : Measurable χ)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν)
    (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hc : 0 < c)
    (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (hη : η < 1)
    (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖χ (u / √n) ^ n - g u‖) atTop (𝓝 0) := by
  rcases lt_or_ge 0 δ with hδ | hδ
  · exact tendsto_integral_norm_pow_sub_of_pos hχ hν
      (integrable_of_tendsto_pow_comp_div_sqrt hχ hlim hδ hc hsmall) hlim hδ hc hsmall hη hfar
  -- For `δ ≤ 0`, `‖χ‖ ≤ m := max η (1 / 2)` everywhere, which gives the Gaussian bound on
  -- `|v| ≤ 1` with `c' = -log m`.
  set m := max η (1 / 2)
  have hm : 0 < m := lt_max_of_lt_right (by norm_num)
  have hm1 : m < 1 := max_lt hη (by norm_num)
  have hle (v : ℝ) : ‖χ v‖ ≤ m :=
    (hfar v (hδ.trans (abs_nonneg v))).trans (le_max_left _ _)
  have hc' : 0 < -Real.log m := neg_pos.2 (Real.log_neg hm hm1)
  have hsmall' (v : ℝ) (hv : |v| ≤ 1) : ‖χ v‖ ≤ Real.exp (-(-Real.log m) * v ^ 2) := by
    have hv2 : v ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one v).2 hv
    refine (hle v).trans ((Real.exp_log hm).symm.le.trans (Real.exp_le_exp.2 ?_))
    nlinarith [Real.log_neg hm hm1]
  exact tendsto_integral_norm_pow_sub_of_pos hχ hν
    (integrable_of_tendsto_pow_comp_div_sqrt hχ hlim one_pos hc' hsmall') hlim one_pos hc'
    hsmall' hm1 fun v _ ↦ hle v

/-- **The bound with an infinite second moment.** Let `χ` be measurable with
`‖χ v‖² ≤ 1 - M v²` for `|v| < δ`, `‖χ v‖ ≤ η` for `δ ≤ |v|`, and `‖χ‖^ν` integrable. Then for
`ν ≤ n`,
`∫ ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 δ ηⁿ + η^(n - ν) ∫ ‖χ‖^ν`. -/
theorem integral_norm_pow_le_sqrt_add_pow_sub_mul {M : ℝ} {ν n : ℕ} (hχ : Measurable χ)
    (hM : 0 < M) (hδ : 0 ≤ δ)
    (hsmall : ∀ v, |v| < δ → M * v ^ 2 ≤ 1 - ‖χ v‖ ^ 2) (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hνn : ν ≤ n) :
    ∫ v, ‖χ v‖ ^ n ≤
      √(2 * Real.pi / (n * M)) + 2 * δ * η ^ n + η ^ (n - ν) * ∫ v, ‖χ v‖ ^ ν := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hfar δ (le_abs_self δ))
  by_cases hn' : Integrable fun v ↦ ‖χ v‖ ^ n
  swap
  · rw [integral_undef hn']
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hδ)
      (pow_nonneg hη n))) (mul_nonneg (pow_nonneg hη _) (integral_nonneg fun _ ↦ by positivity))
  have hn : n ≠ 0 := ne_zero_of_integrable_norm_pow Real.volume_univ hn'
  have hA : Integrable ((Set.Ioc (-δ) δ).indicator fun v ↦ ‖χ v‖ ^ n) :=
    hn'.indicator measurableSet_Ioc
  have hB : Integrable fun v ↦ η ^ (n - ν) * ‖χ v‖ ^ ν := hν.const_mul _
  have hpt (v : ℝ) : ‖χ v‖ ^ n ≤
      (Set.Ioc (-δ) δ).indicator (fun v ↦ ‖χ v‖ ^ n) v + η ^ (n - ν) * ‖χ v‖ ^ ν := by
    by_cases hv : v ∈ Set.Ioc (-δ) δ
    · rw [Set.indicator_of_mem hv]
      exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hη _) (by positivity))
    rw [Set.indicator_of_notMem hv, zero_add]
    refine norm_pow_le_pow_sub_mul (hfar v ?_) hνn
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
    rcases hv with h | h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · exact h.le.trans (le_abs_self v)
  calc ∫ v, ‖χ v‖ ^ n
      ≤ ∫ v, ((Set.Ioc (-δ) δ).indicator (fun v ↦ ‖χ v‖ ^ n) v + η ^ (n - ν) * ‖χ v‖ ^ ν) :=
        integral_mono hn' (hA.add hB) hpt
    _ = (∫ v in -δ..δ, ‖χ v‖ ^ n) + η ^ (n - ν) * ∫ v, ‖χ v‖ ^ ν := by
        rw [integral_add hA hB, integral_indicator measurableSet_Ioc, integral_const_mul,
          intervalIntegral.integral_of_le (neg_le_self hδ)]
    _ ≤ _ := add_le_add_left (integral_norm_pow_le_sqrt_add hχ hM hδ hη hsmall
        (fun v h₁ _ ↦ hfar v h₁) hn) _

end TauCeti.Probability
