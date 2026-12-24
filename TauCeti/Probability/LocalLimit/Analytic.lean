/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Normed.Group.Indicator
import TauCeti.Analysis.SpecialFunctions.Exp.PowerScaling
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Integral.GrowingWindow
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus

/-!
# Analytic estimates for local limit theorems

Fourier-analytic proofs of local limit theorems compare functions `f i`, the characteristic
functions of normalized sums, with the characteristic function `g` of the limit law, through
`∫ ‖1_{|u| ≤ T a i} f i u - g(u)‖ du` at a norming scale `a i → ∞`. The convergence of these
integrals to `0`, from a domination by an integrable `G` on `|u| ≤ δ a i` and a bound `e i` with
`a i * e i → 0` beyond, is proved in `TauCeti.MeasureTheory.Integral.GrowingWindow`. For a lattice
law of maximal span `d` it is used with `T = π / d` and `e n = η ^ n`, `η < 1`. The condition
`a n * η ^ n → 0` is then automatic: the powers `‖χ (u / a n)‖ ^ n` of a characteristic function
are at least `q ^ n` on a window `|u| ≤ κ a n`, for any `q < 1`, so if `G` dominates them there,
then `a n * q ^ n` is bounded.

For a limit theorem at the scale `a n = √n`, `f n u = χ(u / √n)ⁿ`, where `χ` is the characteristic
function of a centred summand. A Gaussian bound `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ` then dominates
the powers by `G u = exp (-c u²)`. The frequencies outside the central window are handled
separately, by bounds specific to the lattice or density case. The central window is treated for
functions `χᵢ` and exponents `Nᵢ → ∞` that vary along a filter, as needed for the rows of a
triangular array.

When the summands have an infinite second moment there is no Gaussian limit to compare with, and
`‖χ(v)‖² ≤ 1 - M v²` holds near `0` for every `M`. Then
`√n ∫_{-T}^{T} ‖χ‖ⁿ ≤ √(2π / M) + 2 T √n ηⁿ`, which is as small as we like for large `n`: this
is how the local probabilities `√n · P(Sₙ = k)` are shown to tend to `0` uniformly in that case.

## Main results

* `ContinuousAt.tendsto_mul_pow_of_norm_comp_div_pow_le`: `a n * r ^ n → 0` for `|r| < 1` if the
  powers `‖χ (u / a n)‖ ^ n` have an integrable bound on `|u| ≤ δ a n`.
* `TauCeti.Probability.integrable_norm_indicator_Icc_pow_sub`,
  `TauCeti.Probability.tendsto_integral_norm_indicator_Icc_pow_sub`: the central window at the scale
  `√n`.
* `TauCeti.Probability.integral_norm_pow_le_sqrt_add`: if instead `‖χ(v)‖² ≤ 1 - M v²` for
  `|v| < δ`, then `∫_{-T}^{T} ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 T ηⁿ`.
* `TauCeti.Probability.inv_two_pi_mul_sqrt_mul_sqrt_eq`: for `M = 2 / (π ε²)`, the Gaussian part
  `(2π)⁻¹ √n √(2π / (n M))` of these bounds is `ε / 2`.
* `TauCeti.Probability.exists_forall_tendsto_sqrt_mul_integral_norm_charFun_pow`: if `χ` is the
  characteristic function of a law with an infinite second moment, then
  `√n ∫_{-T}^{T} ‖χ‖ⁿ → 0` for all small `T ≥ 0`.
* `TauCeti.Probability.integrable_pow_comp_div_sqrt`: `χ(t / √n)ⁿ` is integrable for `n ≥ ν`
  when `‖χ‖ ≤ 1` and `‖χ‖^ν` is integrable.
* `TauCeti.Probability.integrable_of_tendsto_pow_comp_div_sqrt`: the pointwise limit `g` of
  `χ(u / √n)ⁿ` is integrable under the Gaussian bound near `0`.
* `TauCeti.Probability.tendsto_integral_norm_pow_sub`: `∫ ‖χ(u / √n)ⁿ - g(u)‖ du → 0` on the whole
  line, given in addition a bound `‖χ‖ ≤ η < 1` on `δ ≤ |v|` and an integrable power `‖χ‖^ν`.
* `TauCeti.Probability.integral_norm_pow_le_sqrt_add_pow_sub_mul`: the bound of
  `TauCeti.Probability.integral_norm_pow_le_sqrt_add` on the whole line,
  `∫ ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 δ ηⁿ + η^(n - ν) ∫ ‖χ‖^ν`.
* `TauCeti.Probability.integral_norm_pow_le_two_mul_add_pow_mul`: if `‖χ v‖ ≤ 1` for `|v| ≤ δ`, and
  `‖χ v‖ᵐ ≤ q` for `ρ < |v| ≤ δ`, then
  `∫_{-δ}^{δ} ‖χ‖ⁿ ≤ 2 ρ + qᵏ ∫_{-δ}^{δ} ‖χ‖ᵐ` for `n ≥ (k + 1) m`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, the proof of Theorem 3.5.3.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti.Probability

/-! ### Growth of the norming scale -/

/-- **Domination bounds the norming scale.** Let `χ` be continuous at `0` with `‖χ 0‖ ≥ 1`, and let
`a n ≥ 0` eventually. If for some `δ > 0` an integrable `G` satisfies, eventually,
`‖χ (t / a n)‖ ^ n ≤ G t` for `|t| ≤ δ a n`, then `a n * r ^ n → 0` for every `|r| < 1`. -/
theorem _root_.ContinuousAt.tendsto_mul_pow_of_norm_comp_div_pow_le {E : Type*}
    [SeminormedAddCommGroup E] {χ : ℝ → E} (hχ : ContinuousAt χ 0) (h0 : 1 ≤ ‖χ 0‖) {a : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 ≤ a n) {δ : ℝ} (hδ : 0 < δ) {G : ℝ → ℝ} (hG : Integrable G)
    (hdom : ∀ᶠ n in atTop, ∀ t, |t| ≤ δ * a n → ‖χ (t / a n)‖ ^ n ≤ G t) {r : ℝ} (hr : |r| < 1) :
    Tendsto (fun n ↦ a n * r ^ n) atTop (𝓝 0) := by
  -- For `|r| < q < 1`, `q ≤ ‖χ‖` near `0`, so `q ^ n ≤ G` on a window of length `2 κ a n`. Hence
  -- `a n * q ^ n` is bounded, and `a n * r ^ n = a n * q ^ n * (r / q) ^ n → 0`.
  obtain ⟨q, hrq, hq⟩ := exists_between hr
  have hq0 : 0 < q := (abs_nonneg r).trans_lt hrq
  obtain ⟨κ, hκ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hχ.norm.eventually_const_lt (hq.trans_le h0))
  set ρ := min δ (κ / 2)
  have hρ : 0 < ρ := lt_min hδ (half_pos hκ)
  have hbound : ∀ᶠ n in atTop, a n * q ^ n ≤ (∫ t, ‖G t‖) / (2 * ρ) := by
    filter_upwards [ha, hdom] with n hn hdom
    have hle : ∀ t ∈ Set.Icc (-(ρ * a n)) (ρ * a n), q ^ n ≤ ‖G t‖ := fun t ht ↦ by
      have ht' : |t| ≤ ρ * a n := abs_le.2 ht
      have hv : |t / a n| ≤ κ / 2 := by
        rw [abs_div, abs_of_nonneg hn]
        exact (div_le_of_le_mul₀ hn hρ.le ht').trans (min_le_right _ _)
      calc q ^ n ≤ ‖χ (t / a n)‖ ^ n := by
            gcongr
            exact (hball _ (mem_ball_zero_iff.2 (hv.trans_lt (half_lt_self hκ)))).le
        _ ≤ G t := hdom t (ht'.trans (by gcongr; exact min_le_left _ _))
        _ ≤ ‖G t‖ := Real.le_norm_self _
    have h := (setIntegral_mono_on (integrableOn_const (by simp)) hG.norm.integrableOn
      measurableSet_Icc hle).trans
        (setIntegral_le_integral hG.norm (.of_forall fun _ ↦ norm_nonneg _))
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [mul_nonneg hρ.le hn]),
      smul_eq_mul] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hq0).2 hrq)).const_mul ((∫ t, ‖G t‖) / (2 * ρ))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [ha, hbound] with n hn hb
  calc ‖a n * r ^ n‖ = a n * q ^ n * (|r| / q) ^ n := by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hn, Real.norm_eq_abs, div_pow]
        field_simp
    _ ≤ _ := by gcongr

/-! ### Powers at the scale `√n` -/

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {χ g : ℝ → ℂ} {δ c η T : ℝ}

/-- If `χ` is almost everywhere measurable, then so is `u ↦ χ(u / √n)ⁿ` for every `n`. -/
private theorem aemeasurable_pow_comp_div_sqrt (hχ : AEMeasurable χ) (n : ℕ) :
    AEMeasurable fun u : ℝ ↦ χ (u / √n) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsn : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  simpa only [Function.comp_def, smul_eq_mul, inv_mul_eq_div] using
    (hχ.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hsn)).pow_const n

/-- If `χ` is almost everywhere measurable with `‖χ v‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `c > 0`,
and `g` is integrable, then `u ↦ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖` is integrable. -/
theorem integrable_norm_indicator_Icc_pow_sub (hχ : AEMeasurable χ) (hg : Integrable g)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (n : ℕ) :
    Integrable fun u ↦ ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖ :=
  ((integrable_exp_neg_mul_sq hc).norm.add hg.norm).mono'
    (((aemeasurable_pow_comp_div_sqrt hχ n).aestronglyMeasurable.indicator
      measurableSet_Icc).sub hg.1).norm
    (.of_forall fun u ↦ by
      rw [norm_norm]
      refine norm_indicator_sub_le (fun hu ↦ ?_) _
      rw [norm_pow]
      exact Real.norm_comp_div_sqrt_pow_le hsmall (abs_le.2 hu))

/-- **Dominated convergence on the central window, at the scale `√Nᵢ`.** Let `N i → ∞` along a
countably generated filter, with `χᵢ(u / √Nᵢ)^Nᵢ → g(u)` for almost every `u`, and eventually
`‖χᵢ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `δ, c > 0`. Then
`∫ ‖1_{|u| ≤ δ√Nᵢ} χᵢ(u / √Nᵢ)^Nᵢ - g(u)‖ du → 0`. The case of one function `χ` is `χ i = χ`,
`N = id`. -/
theorem tendsto_integral_norm_indicator_Icc_pow_sub [l.IsCountablyGenerated] {χ : ι → ℝ → ℂ}
    (hN : Tendsto N l atTop) (hlim : ∀ᵐ u, Tendsto (fun i ↦ χ i (u / √(N i)) ^ N i) l (𝓝 (g u)))
    (hδ : 0 < δ) (hc : 0 < c)
    (hsmall : ∀ᶠ i in l, ∀ v, |v| ≤ δ → ‖χ i v‖ ≤ Real.exp (-c * v ^ 2)) :
    Tendsto (fun i ↦ ∫ u, ‖(Set.Icc (-(δ * √(N i))) (δ * √(N i))).indicator
      (fun u ↦ χ i (u / √(N i)) ^ N i) u - g u‖) l (𝓝 0) :=
  Tendsto.tendsto_integral_norm_indicator_Icc_sub
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)) hlim hδ
    (integrable_exp_neg_mul_sq hc) (hsmall.mono fun _ hi _ hu ↦ by
      rw [norm_pow]
      exact Real.norm_comp_div_sqrt_pow_le hi hu)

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

/-- **Decay of the powers of a characteristic function near `0`.** If a probability measure on `ℝ`
has an infinite second moment and characteristic function `φ`, then there is `δ₀ > 0` such that
`√n ∫_{-T}^{T} |φ(t)|ⁿ dt → 0` for every `T ∈ [0, δ₀)`. The law may be a lattice law; `δ₀` depends
on it, since `|φ|` returns to `1` at nonzero frequencies for a lattice law. -/
theorem exists_forall_tendsto_sqrt_mul_integral_norm_charFun_pow {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ¬ MemLp id 2 μ) :
    ∃ δ₀ > 0, ∀ T, 0 ≤ T → T < δ₀ →
      Tendsto (fun n : ℕ ↦ √n * ∫ t in -T..T, ‖charFun μ t‖ ^ n) atTop (𝓝 0) := by
  -- On `|t| < δ₀` we have `‖φ t‖ ^ 2 ≤ 1 - t ^ 2`.
  obtain ⟨δ₀, hδ₀, hφ₀⟩ := exists_mul_sq_le_one_sub_norm_charFun_sq hμ 1
  refine ⟨δ₀, hδ₀, fun T hT hTδ ↦ tendsto_order.2 ⟨fun c hc ↦ .of_forall fun n ↦ hc.trans_le ?_,
    fun ε hε ↦ ?_⟩⟩
  · exact mul_nonneg (Real.sqrt_nonneg _)
      (intervalIntegral.integral_nonneg (neg_le_self hT) fun _ _ ↦ by positivity)
  -- Near `0`, `‖φ t‖ ^ 2 ≤ 1 - M t ^ 2`, for `M` as large as we like.
  set ε' := ε / (2 * Real.pi) with hε'
  have hε'₀ : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hnear⟩ := exists_mul_sq_le_one_sub_norm_charFun_sq hμ (2 / (Real.pi * ε' ^ 2))
  have hfar (t : ℝ) (h₁ : δ ≤ |t|) (h₂ : |t| ≤ T) : ‖charFun μ t‖ ≤ √(1 - δ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h₃ := hφ₀ t (h₂.trans_lt hTδ)
    have h₄ : δ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      gcongr
    linarith
  have hη : √(1 - δ ^ 2) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith [pow_pos hδ 2])
  have hpow := (tendsto_sqrt_mul_pow_of_lt_one (Real.sqrt_nonneg _) hη).const_mul (2 * T)
  rw [mul_zero] at hpow
  filter_upwards [eventually_ne_atTop 0, hpow.eventually (gt_mem_nhds (half_pos hε))] with n hn hηn
  have hint := integral_norm_pow_le_sqrt_add measurable_charFun (by positivity) hT
    (Real.sqrt_nonneg _) hnear hfar hn
  have hgauss := inv_two_pi_mul_sqrt_mul_sqrt_eq hε'₀ hn
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity)] at hgauss
  calc _ ≤ √n * (√(2 * Real.pi / (n * (2 / (Real.pi * ε' ^ 2)))) + 2 * T * √(1 - δ ^ 2) ^ n) := by
        gcongr
    _ = ε / 2 + 2 * T * (√n * √(1 - δ ^ 2) ^ n) := by
        rw [mul_add, hgauss, hε']
        field_simp
    _ < ε := by linarith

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
`χ(u / √n)ⁿ → g(u)` for almost every `u`, then `g` is integrable. -/
theorem integrable_of_tendsto_pow_comp_div_sqrt (hχ : Measurable χ)
    (hlim : ∀ᵐ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hδ : 0 < δ)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) : Integrable g :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).integrable_of_norm_le_of_abs_le_mul
    (.of_forall fun n ↦
      ((hχ.comp (measurable_id.div_const _)).pow_const n).aestronglyMeasurable)
    hlim hδ (integrable_exp_neg_mul_sq hc) (.of_forall fun _ _ hu ↦ by
      rw [norm_pow]
      exact Real.norm_comp_div_sqrt_pow_le hsmall hu)

/-- The case `δ > 0` and `g` integrable of `tendsto_integral_norm_pow_sub`. -/
private theorem tendsto_integral_norm_pow_sub_of_pos {ν : ℕ} (hχ : Measurable χ)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hg : Integrable g)
    (hlim : ∀ᵐ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hδ : 0 < δ)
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
  have hmain := (tendsto_integral_norm_indicator_Icc_pow_sub (χ := fun _ ↦ χ) tendsto_id hlim hδ
    hc (.of_forall fun _ ↦ hsmall)).add htail
  rw [zero_add] at hmain
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (max ν 1)).mono fun n hn ↦ ?_) hmain
  have hνn : ν ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hA := integrable_norm_indicator_Icc_pow_sub hχ.aemeasurable hg hc hsmall n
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
`χ(u / √n)ⁿ → g(u)` for almost every `u`, `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `c > 0`, and
`‖χ(v)‖ ≤ η < 1` for `δ ≤ |v|`, and let `‖χ‖^ν` be integrable for some `ν`. Then
`∫ ‖χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_pow_sub {ν : ℕ} (hχ : Measurable χ)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν)
    (hlim : ∀ᵐ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hc : 0 < c)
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

/-- The pointwise bound behind `integral_norm_pow_le_two_mul_add_pow_mul`: for `|v| ≤ δ`, `‖χ v‖ⁿ`
is at most `1` if `|v| ≤ ρ`, and at most `qᵏ ‖χ v‖ᵐ` if not. -/
private theorem norm_pow_le_indicator_add_pow_mul {ρ q : ℝ} {k m n : ℕ}
    (hχ1 : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ 1) (hq : 0 ≤ q) (hkn : (k + 1) * m ≤ n)
    (hle : ∀ v, |v| ≤ δ → ρ < |v| → ‖χ v‖ ^ m ≤ q) {v : ℝ} (hv : |v| ≤ δ) :
    ‖χ v‖ ^ n ≤ (Set.Icc (-ρ) ρ).indicator 1 v + q ^ k * ‖χ v‖ ^ m := by
  by_cases hv' : v ∈ Set.Icc (-ρ) ρ
  · rw [Set.indicator_of_mem hv', Pi.one_apply]
    exact (pow_le_one₀ (norm_nonneg _) (hχ1 v hv)).trans (le_add_of_nonneg_right (by positivity))
  · rw [Set.indicator_of_notMem hv', zero_add]
    rw [Set.mem_Icc, ← abs_le, not_le] at hv'
    calc ‖χ v‖ ^ n ≤ ‖χ v‖ ^ ((k + 1) * m) :=
          pow_le_pow_of_le_one (norm_nonneg _) (hχ1 v hv) hkn
      _ = (‖χ v‖ ^ m) ^ k * ‖χ v‖ ^ m := by ring
      _ ≤ q ^ k * ‖χ v‖ ^ m := by
          gcongr
          exact hle v hv hv'

/-- **The bound by a smaller power.** Suppose that `‖χ v‖ ≤ 1` whenever `|v| ≤ δ`, and that
`‖χ v‖ᵐ ≤ q` whenever `ρ < |v| ≤ δ`, where `ρ, q, δ ≥ 0`. Then for `n ≥ (k + 1) m`,
`∫_{-δ}^{δ} ‖χ‖ⁿ ≤ 2 ρ + qᵏ ∫_{-δ}^{δ} ‖χ‖ᵐ`. The first term bounds the part `|v| ≤ ρ`. The
function `χ` need not be measurable: if `‖χ‖ⁿ` is not integrable on `[-δ, δ]`, its integral is `0`
in Lean. -/
theorem integral_norm_pow_le_two_mul_add_pow_mul {ρ q : ℝ} {k m n : ℕ}
    (hχ1 : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ 1) (hρ : 0 ≤ ρ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hkn : (k + 1) * m ≤ n) (hle : ∀ v, |v| ≤ δ → ρ < |v| → ‖χ v‖ ^ m ≤ q) :
    ∫ v in -δ..δ, ‖χ v‖ ^ n ≤ 2 * ρ + q ^ k * ∫ v in -δ..δ, ‖χ v‖ ^ m := by
  have hind : Integrable ((Set.Icc (-ρ) ρ).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hI : 0 ≤ ∫ v in -δ..δ, ‖χ v‖ ^ m :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  by_cases hn : IntervalIntegrable (fun v ↦ ‖χ v‖ ^ n) volume (-δ) δ
  swap
  · rw [intervalIntegral.integral_undef hn]
    positivity
  -- `‖χ‖ᵐ` is a power of `‖χ‖ⁿ`, so it is measurable too, and it is bounded.
  have hm : IntervalIntegrable (fun v ↦ ‖χ v‖ ^ m) volume (-δ) δ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain rfl : m = 0 := by simpa using hkn
      exact hn
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_
      (ae_restrict_of_forall_mem measurableSet_uIoc fun v hv ↦ ?_)
    swap
    · rw [Set.uIoc_of_le (by linarith)] at hv
      simpa using pow_le_one₀ (norm_nonneg _) (hχ1 v (abs_le.2 ⟨hv.1.le, hv.2⟩))
    refine (hn.def'.aestronglyMeasurable.aemeasurable.pow_const
      ((n : ℝ)⁻¹ * m)).aestronglyMeasurable.congr (.of_forall fun v ↦ ?_)
    simp only [Real.rpow_mul (pow_nonneg (norm_nonneg (χ v)) n), Real.rpow_natCast,
      Real.pow_rpow_inv_natCast (norm_nonneg _) hn0]
  calc ∫ v in -δ..δ, ‖χ v‖ ^ n
      ≤ ∫ v in -δ..δ, ((Set.Icc (-ρ) ρ).indicator 1 v + q ^ k * ‖χ v‖ ^ m) :=
        intervalIntegral.integral_mono_on (by linarith) hn
          (hind.intervalIntegrable.add (hm.const_mul _)) fun v hv ↦
            norm_pow_le_indicator_add_pow_mul hχ1 hq hkn hle (abs_le.2 hv)
    _ = (∫ v in -δ..δ, (Set.Icc (-ρ) ρ).indicator 1 v) +
          q ^ k * ∫ v in -δ..δ, ‖χ v‖ ^ m := by
        rw [intervalIntegral.integral_add hind.intervalIntegrable (hm.const_mul _),
          intervalIntegral.integral_const_mul]
    _ ≤ 2 * ρ + q ^ k * ∫ v in -δ..δ, ‖χ v‖ ^ m := by
        gcongr
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine (setIntegral_le_integral hind
          (ae_of_all _ (Set.indicator_nonneg fun _ _ ↦ zero_le_one))).trans_eq ?_
        rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
        ring

end TauCeti.Probability
