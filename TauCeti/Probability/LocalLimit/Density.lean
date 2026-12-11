/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.CharacteristicFunction
public import TauCeti.Analysis.Bochner.CharFun.Inversion
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.CentralLimitTheorem.CharFun
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.LocalLimit.Analytic
import TauCeti.Probability.Moments.Variance

/-!
# Gnedenko's local limit theorem for densities

Let `X 0, X 1, …` be independent identically distributed real random variables with mean `m` and
variance `σ²`, let `φ` be the characteristic function of `X 0`, and let
`Zₙ = (X 0 + ⋯ + X (n - 1) - n m) / √n`. Assume the smoothing condition: some power `|φ|^ν` is
integrable. Then for `n ≥ ν` the law of `Zₙ` has the continuous density
`MeasureTheory.Measure.charFunDensity`, and these densities converge to the normal density with
mean `0` and variance `σ²` uniformly on `ℝ`. No moment is assumed: if `X 0` is not square
integrable, then `σ² = 0` by Mathlib's convention, the normal density with variance `0` is the
zero function, and the densities of `Zₙ` converge to `0` uniformly.

## Proof

The characteristic function of `Zₙ` is `χ(t / √n)ⁿ`, with `χ` that of `X 0 - m`, and
`‖χ‖ = ‖φ‖`. For `n ≥ ν` its modulus is at most `‖φ(t / √n)‖^ν`, which is integrable, so the
inversion theorem gives the density. The law of `Z_ν` is then absolutely continuous, so its
characteristic function `χ(t / √ν)^ν` satisfies Cramér's condition, and so does `χ`: for every
`δ > 0` there is `η < 1` with `‖χ v‖ ≤ η` on `δ ≤ |v|`.

With a finite second moment, `σ² > 0`, since a law with `‖χ‖ < 1` away from `0` is not a point
mass. The distance between the density of `Zₙ` and the normal density is at most
`(2π)⁻¹ ∫ ‖χ(u / √n)ⁿ - exp (-σ² u² / 2)‖ du`. On the window `|u| ≤ δ √n` dominated convergence
applies, and outside it the integrand is at most `η^(n - ν) ‖χ(u / √n)‖^ν` plus the Gaussian
term, whose integral is `√n η^(n - ν) ∫ ‖χ‖^ν → 0`.

With an infinite second moment the density of `Zₙ` is at most `(2π)⁻¹ √n ∫ ‖χ‖ⁿ`. Near `0`,
`‖χ(v)‖² ≤ 1 - M v²` for `M` as large as we like, which bounds the part of the integral over
`|v| ≤ δ` by `√(2π / (n M)) + 2 δ ηⁿ`; the rest is at most `η^(n - ν) ∫ ‖χ‖^ν`.

## Main results

* `TauCeti.Probability.localLimit_density`: Gnedenko's local limit theorem for densities.
* `TauCeti.Probability.charFun_map_inv_sqrt_mul_sum_sub`: the characteristic function of
  `(Sₙ - n m) / √n` is `χ(t / √n)ⁿ`.
* `TauCeti.Probability.localLimit_density_eq_withDensity`: for `n ≥ ν` the law of
  `(Sₙ - n m) / √n` is `volume.withDensity` of its inversion density, for every centre `m`.
* `TauCeti.Probability.localLimit_density_of_not_memLp`: with an infinite second moment, the
  densities of `(Sₙ - n m) / √n` tend to `0` uniformly, for every centre `m`.

## References

* Sergey G. Bobkov and Arnaud Marsiglietti, *Asymptotic behavior of Rényi entropy in the central
  limit theorem* (extended version), arXiv:1802.10212v1 (2018): §2, display (2.1), p. 4, for the
  statement with a finite second moment, mean `0` and variance `1`.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables* (1954).
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex Real
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Characteristic functions of the normalized sums -/

/-- The characteristic function of `(√n)⁻¹ (X 0 + ⋯ + X (n - 1) - n m)`, for independent
identically distributed `X i` and any `m`, is `χ(t / √n)ⁿ`, where `χ` is the characteristic
function of `X 0 - m`. -/
theorem charFun_map_inv_sqrt_mul_sum_sub {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (m : ℝ) (n : ℕ) (t : ℝ) :
    charFun (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) t =
      charFun (P.map fun ω ↦ X 0 ω - m) (t / √(n : ℝ)) ^ n := by
  have h := charFun_inv_sqrt_mul_sum (P := P) (X := fun i ω ↦ X i ω - m) (n := n) (t := t)
    (hindep.comp (fun _ x ↦ x - m) fun _ ↦ measurable_sub_const m)
    (fun i ↦ (hident i).comp (measurable_sub_const m))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rwa [div_eq_inv_mul]

/-- Centring does not change the modulus of the characteristic function. -/
private theorem norm_charFun_map_sub_const {X : Ω → ℝ} (hX : AEMeasurable X P) (m t : ℝ) :
    ‖charFun (P.map fun ω ↦ X ω - m) t‖ = ‖charFun (P.map X) t‖ := by
  have h : (P.map fun ω ↦ X ω - m) = (P.map X).map (· + -m) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]
    congr 1 with ω
  rw [h, charFun_map_add_const, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The characteristic function `χ` of `X - m` is continuous with `‖χ‖ ≤ 1`, and `‖χ‖^ν` is
integrable when `‖φ‖^ν` is, for the characteristic function `φ` of `X`. -/
private theorem charFun_map_sub_const_props [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {ν : ℕ} (hν : Integrable fun t ↦ ‖charFun (P.map X) t‖ ^ ν)
    (m : ℝ) :
    Continuous (charFun (P.map fun ω ↦ X ω - m)) ∧
      (∀ t, ‖charFun (P.map fun ω ↦ X ω - m) t‖ ≤ 1) ∧
      Integrable fun t ↦ ‖charFun (P.map fun ω ↦ X ω - m) t‖ ^ ν :=
  ⟨TauCeti.continuous_charFun_of_opensMeasurableSpace,
    fun t ↦ (norm_charFun_map_sub_const hX m t).trans_le (norm_charFun_le_one t),
    hν.congr (.of_forall fun t ↦ by simp only [norm_charFun_map_sub_const hX])⟩

/-- With an infinite second moment, for every `M` there is `δ > 0` with
`M t² ≤ 1 - ‖φ t‖²` for `|t| < δ`. -/
private theorem exists_mul_sq_le_one_sub_norm_charFun_sq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ¬MemLp id 2 μ) (M : ℝ) :
    ∃ δ > 0, ∀ t, |t| < δ → M * t ^ 2 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((tendsto_one_sub_norm_charFun_sq_div_sq_atTop hμ).eventually (eventually_ge_atTop M)))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht₀
  · simp
  · exact (le_div_iff₀ (by positivity)).1 (h (by simpa using ht) ht₀)

/-- If `‖f‖^ν` is integrable on `ℝ`, then `ν` is positive: the constant `1` is not
integrable. -/
private theorem pos_of_integrable_norm_pow {f : ℝ → ℂ} {ν : ℕ}
    (hν : Integrable fun t ↦ ‖f t‖ ^ ν) : 0 < ν := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  subst h
  simp only [pow_zero] at hν
  have := ((integrable_const_iff.1 hν).resolve_left one_ne_zero).measure_univ_lt_top
  simp at this

/-- For `ν ≤ n`, the powers `χ(t / √n)ⁿ` are integrable when `‖χ‖ ≤ 1` and `‖χ‖^ν` is
integrable. -/
private theorem integrable_pow_comp_div {χ : ℝ → ℂ} (hχ : Continuous χ) (hχ1 : ∀ v, ‖χ v‖ ≤ 1)
    {ν n : ℕ} (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hνn : ν ≤ n) :
    Integrable fun t ↦ χ (t / √(n : ℝ)) ^ n := by
  have hn : √(n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 ((pos_of_integrable_norm_pow hν).trans_le hνn))).ne'
  refine (hν.comp_div hn).mono' ((hχ.comp (continuous_id.div_const _)).pow n).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (hχ1 _) hνn

/-- **Existence of the densities.** Let `X 0, X 1, …` be independent identically distributed and
real, and let `|φ|^ν` be integrable for the characteristic function `φ` of `X 0`. Then for every
`m` and every `n ≥ ν` the law of `(√n)⁻¹ (X 0 + ⋯ + X (n - 1) - n m)` is `volume.withDensity` of
its inversion density `charFunDensity`. -/
theorem localLimit_density_eq_withDensity (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : ℕ}
    (hν : Integrable fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ ν) (m : ℝ) {n : ℕ} (hn : ν ≤ n) :
    P.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) x) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨hc, h1, hint⟩ := charFun_map_sub_const_props (hident 0).aemeasurable_fst hν m
  refine Measure.eq_withDensity_charFunDensity ?_
  rw [funext (charFun_map_inv_sqrt_mul_sum_sub hindep hident m n)]
  exact integrable_pow_comp_div hc h1 hint hn

/-- **Cramér's condition for the centred summand.** Under the smoothing condition, for every
`δ > 0` there is `0 < η < 1` with `‖χ v‖ ≤ η` on `δ ≤ |v|`, where `χ` is the characteristic
function of `X 0 - m`. -/
private theorem exists_forall_norm_charFun_sub_le {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : ℕ}
    (hν : Integrable fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ ν) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η, 0 < η ∧ η < 1 ∧
      ∀ v, δ ≤ |v| → ‖charFun (P.map fun ω ↦ X 0 ω - m) v‖ ≤ η := by
  have := hindep.isProbabilityMeasure
  have hν0 := pos_of_integrable_norm_pow hν
  have hsν : 0 < √(ν : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hν0)
  -- The law of `Z_ν` has a density, so it satisfies Cramér's condition.
  have hac : P.map (fun ω ↦ (√(ν : ℝ))⁻¹ * (∑ i ∈ Finset.range ν, X i ω - ν * m)) ≪ volume := by
    rw [localLimit_density_eq_withDensity X hindep hident hν m le_rfl]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨η, hη, hle⟩ := hac.exists_lt_one_forall_norm_charFun_le (mul_pos hsν hδ)
  set η₁ := max η (1 / 2)
  have hη₁ : 0 < η₁ := lt_max_of_lt_right (by norm_num)
  refine ⟨η₁ ^ ((ν : ℝ)⁻¹), Real.rpow_pos_of_pos hη₁ _,
    Real.rpow_lt_one hη₁.le (max_lt hη (by norm_num)) (by positivity), fun v hv ↦ ?_⟩
  -- Take `ν`-th roots in `‖χ v‖^ν = ‖charFun (law of Z_ν) (√ν v)‖ ≤ η`.
  have h1 : ‖charFun (P.map fun ω ↦ X 0 ω - m) v‖ ^ ν ≤ η₁ := by
    have h := hle (√(ν : ℝ) * v) (by rw [abs_mul, abs_of_pos hsν]; gcongr)
    rw [charFun_map_inv_sqrt_mul_sum_sub hindep hident, mul_div_cancel_left₀ _ hsν.ne',
      norm_pow] at h
    exact h.trans (le_max_left _ _)
  calc ‖charFun (P.map fun ω ↦ X 0 ω - m) v‖
      = (‖charFun (P.map fun ω ↦ X 0 ω - m) v‖ ^ ν) ^ ((ν : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) hν0.ne').symm
    _ ≤ η₁ ^ ((ν : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)

/-- Under the smoothing condition the law of `X 0` is not a lattice law. -/
private theorem not_isLatticeLaw_map {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : ℕ}
    (hν : Integrable fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ ν) :
    ¬ (P.map (X 0)).IsLatticeLaw := by
  have := hindep.isProbabilityMeasure
  rw [Measure.isLatticeLaw_iff_exists_norm_charFun_eq_one]
  rintro ⟨t, ht, h1⟩
  obtain ⟨η, -, hη, hfar⟩ := exists_forall_norm_charFun_sub_le hindep hident hν 0 (abs_pos.2 ht)
  have h := hfar t le_rfl
  rw [norm_charFun_map_sub_const (hident 0).aemeasurable_fst, h1] at h
  linarith

/-- The inversion density of `(√n)⁻¹ (X 0 + ⋯ + X (n - 1) - n m)` is at most `(2π)⁻¹ √n ∫ ‖χ‖ⁿ`,
where `χ` is the characteristic function of `X 0 - m`. -/
private theorem charFunDensity_map_le {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (m : ℝ) {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) x ≤
      (2 * π)⁻¹ * (√n * ∫ v, ‖charFun (P.map fun ω ↦ X 0 ω - m) v‖ ^ n) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  refine (Measure.charFunDensity_le _ x).trans_eq ?_
  simp only [charFun_map_inv_sqrt_mul_sum_sub hindep hident, norm_pow]
  rw [Measure.integral_comp_div (fun v ↦ ‖charFun (P.map fun ω ↦ X 0 ω - m) v‖ ^ n),
    abs_of_pos hsn, smul_eq_mul]

/-! ### Estimates for the Fourier integrals -/

/-- Outside a window, `‖z‖ ≤ η` gives `‖z‖ⁿ ≤ η^(n - ν) ‖z‖^ν` for `ν ≤ n`. -/
private theorem norm_pow_le_pow_sub_mul {z : ℂ} {η : ℝ} (hz : ‖z‖ ≤ η) {ν n : ℕ}
    (hνn : ν ≤ n) : ‖z‖ ^ n ≤ η ^ (n - ν) * ‖z‖ ^ ν := by
  calc ‖z‖ ^ n = ‖z‖ ^ (n - ν) * ‖z‖ ^ ν := by rw [← pow_add, Nat.sub_add_cancel hνn]
    _ ≤ η ^ (n - ν) * ‖z‖ ^ ν := by gcongr

/-- The pointwise comparison between the whole line and the window `|u| ≤ δ √n`. -/
private theorem norm_pow_sub_le_indicator {χ g : ℝ → ℂ} {δ η : ℝ} (hη : 0 ≤ η)
    (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η) {ν n : ℕ} (hνn : ν ≤ n) (hsn : 0 < √(n : ℝ)) (u : ℝ) :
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

/-- **Dominated convergence on the whole line.** Let `χ` be continuous with
`χ(u / √n)ⁿ → g(u)` pointwise for an integrable `g`, `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`,
`‖χ(v)‖ ≤ η < 1` for `δ ≤ |v|`, and `‖χ‖^ν` integrable. Then
`∫ ‖χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
private theorem tendsto_integral_norm_pow_sub {χ g : ℝ → ℂ} {δ c η : ℝ} {ν : ℕ}
    (hχ : Continuous χ) (hg : Integrable g)
    (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hδ : 0 < δ)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (hη₀ : 0 < η)
    (hη : η < 1) (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η) (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖χ (u / √n) ^ n - g u‖) atTop (𝓝 0) := by
  set C := ∫ v, ‖χ v‖ ^ ν
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ by positivity
  -- `√n η^(n - ν) C ≤ (η^ν)⁻¹ n ηⁿ C → 0`.
  have htail : Tendsto (fun n : ℕ ↦ (η ^ ν)⁻¹ * (n * η ^ n) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_self_mul_const_pow_of_lt_one hη₀.le hη).const_mul (η ^ ν)⁻¹).mul_const C
  have hmain := (tendsto_integral_norm_indicator_Icc_pow_sub hχ.measurable hg hlim hδ hc
    hsmall).add htail
  rw [zero_add] at hmain
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (max ν 1)).mono fun n hn ↦ ?_) hmain
  have hνn : ν ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hA := integrable_norm_indicator_Icc_pow_sub hχ.measurable hg hc hsmall n
  have hB : Integrable fun u ↦ η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν :=
    (hν.comp_div hsn.ne').const_mul _
  calc ∫ u, ‖χ (u / √n) ^ n - g u‖
      ≤ ∫ u, (‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
          η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hA.add hB)
          (.of_forall (norm_pow_sub_le_indicator hη₀.le hfar hνn hsn))
    _ = (∫ u, ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖) +
          (η ^ ν)⁻¹ * η ^ n * C * √n := by
        rw [integral_add hA hB, integral_const_mul,
          Measure.integral_comp_div (fun v ↦ ‖χ v‖ ^ ν), abs_of_pos hsn, smul_eq_mul,
          pow_sub₀ _ hη₀.ne' hνn]
        ring
    _ ≤ _ := by
        have hs : √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.2 (.inr hn1)
        have := mul_le_mul_of_nonneg_left hs
          (mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hη₀.le ν)) (pow_nonneg hη₀.le n)) hC)
        linarith

/-- **The bound with an infinite second moment.** Let `χ` be continuous with `‖χ‖ ≤ 1`,
`‖χ v‖² ≤ 1 - M v²` for `|v| < δ`, `‖χ v‖ ≤ η` for `δ ≤ |v|`, and `‖χ‖^ν` integrable. Then for
`ν ≤ n` with `n ≠ 0`,
`∫ ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 δ ηⁿ + η^(n - ν) ∫ ‖χ‖^ν`. -/
private theorem integral_norm_pow_le {χ : ℝ → ℂ} {δ M η : ℝ} {ν n : ℕ} (hχ : Continuous χ)
    (hχ1 : ∀ v, ‖χ v‖ ≤ 1) (hM : 0 < M) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hsmall : ∀ v, |v| < δ → M * v ^ 2 ≤ 1 - ‖χ v‖ ^ 2) (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hνn : ν ≤ n) (hn : n ≠ 0) :
    ∫ v, ‖χ v‖ ^ n ≤
      √(2 * π / (n * M)) + 2 * δ * η ^ n + η ^ (n - ν) * ∫ v, ‖χ v‖ ^ ν := by
  have hn' : Integrable fun v ↦ ‖χ v‖ ^ n := hν.mono' (by fun_prop) (.of_forall fun v ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one (norm_nonneg _) (hχ1 v) hνn)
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
    _ ≤ _ := add_le_add_left (integral_norm_pow_le_sqrt_add hχ.measurable hM hδ hη hsmall
        (fun v h₁ _ ↦ hfar v h₁) hn) _

/-- The Gaussian part of the bound with an infinite second moment: for `M = 2 / (π ε²)`,
`(2π)⁻¹ √n √(2π / (n M)) = ε / 2`. -/
private theorem inv_two_pi_mul_sqrt_mul_sqrt_eq {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : n ≠ 0) :
    (2 * π)⁻¹ * (√(n : ℝ) * √(2 * π / (n * (2 / (π * ε ^ 2))))) = ε / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← Real.sqrt_mul (Nat.cast_nonneg _),
    show (n : ℝ) * (2 * π / (n * (2 / (π * ε ^ 2)))) = (π * ε) ^ 2 by field_simp,
    Real.sqrt_sq (by positivity)]
  field_simp

/-- The distance between the inversion density of a finite measure with integrable characteristic
function and the normal density is at most `(2π)⁻¹` times the `L¹` distance between their
characteristic functions. -/
private theorem abs_charFunDensity_sub_gaussianPDFReal_le {μ : Measure ℝ}
    (hμ : Integrable (charFun μ)) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    |μ.charFunDensity x - gaussianPDFReal 0 v x| ≤
      (2 * π)⁻¹ * ∫ t, ‖charFun μ t - charFun (gaussianReal 0 v) t‖ := by
  have hG := (Measure.integrable_cexp_mul_charFun_iff (μ := gaussianReal 0 v) x).2
    (integrable_charFun_gaussianReal 0 hv)
  have hM := (Measure.integrable_cexp_mul_charFun_iff (μ := μ) x).2 hμ
  have h2π : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have hre : gaussianPDFReal 0 v x =
      (2 * π)⁻¹ * (∫ t : ℝ, cexp (-(t * x * I)) * charFun (gaussianReal 0 v) t).re := by
    have h := congrArg Complex.re (gaussianPDFReal_eq_integral_cexp_mul_charFun 0 v x)
    rwa [Complex.ofReal_re, h2π, Complex.re_ofReal_mul] at h
  rw [Measure.charFunDensity_def, hre, ← mul_sub, ← Complex.sub_re, ← integral_sub hM hG,
    abs_mul, abs_of_pos (by positivity)]
  gcongr
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (.of_forall fun t ↦ ?_)))
  simp only
  rw [← mul_sub, norm_mul]
  simp [Complex.norm_exp]

/-! ### The local limit theorem -/

/-- **Gnedenko's local limit theorem for densities with a finite variance.** Let `X 0, X 1, …` be
independent, identically distributed, real and square integrable, with mean `m` and variance
`σ²`, and let `|φ|^ν` be integrable for the characteristic function `φ` of `X 0`. Then the
inversion densities of the laws of `(X 0 + ⋯ + X (n - 1) - n m) / √n` converge to the normal
density with mean `0` and variance `σ²` uniformly on `ℝ`. -/
private theorem localLimit_density_of_memLp (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : ℕ}
    (hν : Integrable fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ ν) (hX : MemLp (X 0) 2 P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |Measure.charFunDensity
          (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * P[X 0])) x -
        gaussianPDFReal 0 (Var[X 0; P]).toNNReal x| ≤ ε := by
  have := hindep.isProbabilityMeasure
  intro ε hε
  set V := Var[X 0; P]
  set m := P[X 0]
  have hX0 := (hident 0).aemeasurable_fst
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℂ, χ = charFun (P.map fun ω ↦ X 0 ω - m) := ⟨_, rfl⟩
  have hχn (n : ℕ) (t : ℝ) : charFun (P.map fun ω ↦ (√(n : ℝ))⁻¹ *
      (∑ i ∈ Finset.range n, X i ω - n * m)) t = χ (t / √(n : ℝ)) ^ n := by
    rw [charFun_map_inv_sqrt_mul_sum_sub hindep hident, hχdef]
  obtain ⟨hχc, hχ1, hνχ⟩ := hχdef ▸ charFun_map_sub_const_props hX0 hν m
  -- The law of `X 0` is not a lattice law, so the variance is positive.
  have hV := variance_pos_of_not_isLatticeLaw hX (not_isLatticeLaw_map hindep hident hν)
  have hv : V.toNNReal ≠ 0 := by simpa using hV
  -- `Z = (X 0 - m) / σ` is standardized, and `χ(t) = ψ(σ t)` with `ψ` its characteristic function.
  set Z := fun ω ↦ (X 0 ω - m) / √V
  have hZ0 : P[Z] = 0 := integral_sub_integral_div_sqrt_variance (hX.integrable one_le_two)
  have hZ1 : P[Z ^ 2] = 1 := integral_sub_integral_div_sqrt_variance_sq hX0 hV.ne'
  have hZ : AEMeasurable Z P := by fun_prop
  have hsV : √V ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  have hχZ (t : ℝ) : χ t = charFun (P.map Z) (√V * t) := by
    rw [hχdef, ← charFun_map_mul, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ]
    congr 2 with ω
    simp only [Function.comp_apply, Z]
    field_simp
  have hlim (u : ℝ) : Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop
      (𝓝 (charFun (gaussianReal 0 V.toNNReal) u)) := by
    have h := tendsto_charFun_mul_div_sqrt_pow hZ hZ0 hZ1 √V u
    rw [Real.sq_sqrt hV.le] at h
    simpa only [hχZ] using h
  obtain ⟨δ, hδ, hsmall⟩ := exists_norm_charFun_mul_le_exp hZ hZ0 hZ1 √V
  obtain ⟨η, hη₀, hη, hfar⟩ := exists_forall_norm_charFun_sub_le hindep hident hν m hδ
  have hcore := tendsto_integral_norm_pow_sub hχc (integrable_charFun_gaussianReal 0 hv)
    hlim hδ (div_pos (pow_pos (Real.sqrt_pos.2 hV) 2) four_pos)
    (fun v hv ↦ (hχZ v).symm ▸ hsmall v hv) hη₀ hη (fun v hv ↦ hχdef ▸ hfar v hv) hνχ
  filter_upwards [(hcore.const_mul (2 * π)⁻¹).eventually (ge_mem_nhds (by simpa using hε)),
    eventually_ge_atTop ν] with n hn hνn x
  refine (abs_charFunDensity_sub_gaussianPDFReal_le ?_ hv x).trans ?_
  · rw [funext (hχn n)]
    exact integrable_pow_comp_div hχc hχ1 hνχ hνn
  · simpa only [hχn] using hn

/-- **Gnedenko's local limit theorem for densities with an infinite second moment.** Let
`X 0, X 1, …` be independent, identically distributed, real and not square integrable, and let
`|φ|^ν` be integrable for the characteristic function `φ` of `X 0`. Then for every `m` the
inversion densities of the laws of `(X 0 + ⋯ + X (n - 1) - n m) / √n` converge to `0` uniformly
on `ℝ`. -/
theorem localLimit_density_of_not_memLp (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : ℕ}
    (hν : Integrable fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ ν) (hX : ¬MemLp (X 0) 2 P) (m : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      Measure.charFunDensity
          (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) x ≤ ε := by
  have := hindep.isProbabilityMeasure
  intro ε hε
  have hX0 := (hident 0).aemeasurable_fst
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℂ, χ = charFun (P.map fun ω ↦ X 0 ω - m) := ⟨_, rfl⟩
  obtain ⟨hχc, hχ1, hνχ⟩ := hχdef ▸ charFun_map_sub_const_props hX0 hν m
  have hμ : ¬MemLp id 2 (P.map (X 0)) := by
    rwa [memLp_map_measure_iff aestronglyMeasurable_id hX0]
  -- Near `0`, `‖χ t‖ ^ 2 ≤ 1 - M t ^ 2`, for `M` as large as we like.
  set M : ℝ := 2 / (π * ε ^ 2)
  obtain ⟨δ, hδ, hnear⟩ := exists_mul_sq_le_one_sub_norm_charFun_sq hμ M
  have hnear' (t : ℝ) (ht : |t| < δ) : M * t ^ 2 ≤ 1 - ‖χ t‖ ^ 2 := by
    rw [hχdef, norm_charFun_map_sub_const hX0]
    exact hnear t ht
  -- Away from `0`, Cramér's condition bounds `‖χ‖` by `η < 1`.
  obtain ⟨η, hη₀, hη, hfar⟩ := exists_forall_norm_charFun_sub_le hindep hident hν m hδ
  set C := ∫ v, ‖χ v‖ ^ ν
  have hK : 0 ≤ 2 * δ + (η ^ ν)⁻¹ * C :=
    add_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 (pow_nonneg hη₀.le ν))
      (integral_nonneg fun _ ↦ by positivity))
  have htail : Tendsto (fun n : ℕ ↦ (2 * π)⁻¹ * (n * η ^ n) * (2 * δ + (η ^ ν)⁻¹ * C)) atTop
      (𝓝 0) := by
    simpa using ((tendsto_self_mul_const_pow_of_lt_one hη₀.le hη).const_mul
      (2 * π)⁻¹).mul_const (2 * δ + (η ^ ν)⁻¹ * C)
  filter_upwards [eventually_ge_atTop (max ν 1),
    htail.eventually (ge_mem_nhds (half_pos hε))] with n hn htn x
  have hνn : ν ≤ n := (le_max_left _ _).trans hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 ((le_max_right _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hs : √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.2 (.inr hn1)
  have hint := integral_norm_pow_le hχc hχ1 (by positivity) hδ.le hη₀.le hnear'
    (fun v hv ↦ hχdef ▸ hfar v hv) hνχ hνn hn0
  have hle := charFunDensity_map_le hindep hident m hn0 x
  rw [← hχdef] at hle
  have hmono := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hη₀.le n)) hK :
      0 ≤ (2 * π)⁻¹ * η ^ n * (2 * δ + (η ^ ν)⁻¹ * C))
  calc Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) x
      ≤ (2 * π)⁻¹ * (√n * ∫ v, ‖χ v‖ ^ n) := hle
    _ ≤ (2 * π)⁻¹ * (√n * (√(2 * π / (n * M)) + 2 * δ * η ^ n + η ^ (n - ν) * C)) := by
        gcongr
    _ = (2 * π)⁻¹ * (√n * √(2 * π / (n * M))) +
          (2 * π)⁻¹ * η ^ n * (2 * δ + (η ^ ν)⁻¹ * C) * √n := by
        rw [pow_sub₀ _ hη₀.ne' hνn]
        ring
    _ ≤ ε := by
        rw [inv_two_pi_mul_sqrt_mul_sqrt_eq hε hn0]
        linarith

/-- **Gnedenko's local limit theorem for densities.** Let `X 0, X 1, …` be independent,
identically distributed and real, with mean `m` and variance `σ²`, and let `|φ|^ν` be integrable
for the characteristic function `φ` of `X 0`. Then for `n ≥ ν` the law of
`Zₙ = (X 0 + ⋯ + X (n - 1) - n m) / √n` has the continuous density `charFunDensity`, and these
densities converge to the normal density with mean `0` and variance `σ²` uniformly on `ℝ`. No
moment is assumed: if `X 0` is not square integrable, then `σ² = 0` by Mathlib's convention and
the densities converge to `0` uniformly. -/
theorem localLimit_density (X : ℕ → Ω → ℝ) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ν : ℕ)
    (hν : Integrable (fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ ν)) :
    (∀ n : ℕ, ν ≤ n →
      P.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * P[X 0])) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (Measure.charFunDensity
          (P.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * P[X 0]))) x))) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |Measure.charFunDensity
          (P.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * P[X 0]))) x -
        gaussianPDFReal 0 (Var[X 0; P]).toNNReal x| ≤ ε := by
  refine ⟨fun n hn ↦ localLimit_density_eq_withDensity X hindep hident hν _ hn, ?_⟩
  have := hindep.isProbabilityMeasure
  by_cases hX : MemLp (X 0) 2 P
  · exact localLimit_density_of_memLp X hindep hident hν hX
  intro ε hε
  filter_upwards [localLimit_density_of_not_memLp X hindep hident hν hX P[X 0] ε hε] with n hn x
  rw [variance_of_not_memLp (hident 0).aemeasurable_fst.aestronglyMeasurable hX,
    Real.toNNReal_zero, gaussianPDFReal_zero_var, Pi.zero_apply, sub_zero,
    abs_of_nonneg (Measure.charFunDensity_nonneg x)]
  exact hn x

end TauCeti.Probability
