/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.LocalLimit.MaximalSpanOne
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.InfiniteVariance
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.CentralLimitTheorem.CharFun
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Independence.IntInversion
import TauCeti.Probability.LocalLimit.Analytic
import TauCeti.Probability.LocalLimit.CharFun
import TauCeti.Probability.Moments.Variance

/-!
# Gnedenko's local limit theorem for integer laws

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common
law has maximal span one, with mean `m` and finite variance `σ²` (positive, since such a law is
not a point mass), and let
`Sₙ = X 0 + ⋯ + X (n - 1)`. Then the local probabilities of `Sₙ` are uniformly close to the normal
density: uniformly in the integer `k`,

`√n · P(Sₙ = k) - (2πσ²)^(-1/2) exp (-(k - n m)² / (2 n σ²)) → 0`.

The central limit theorem only compares the distribution functions of `(Sₙ - n m) / √n` with the
normal one; the local theorem compares individual probabilities, at the scale `1 / √n` of the
spacing of the lattice `(ℤ - n m) / √n`. With infinite second moment the rescaled probabilities
`√n · P(Sₙ = k)` instead tend to zero uniformly in `k`. This is also the statement of the
normal approximation under the convention that the variance and the normal density are zero
in this case.

The span hypothesis matters in the finite-variance case: for a law carried by a proper coset
`b + hℤ`, the normalized sums miss lattice points where the normal density stays positive.

## Proof

Write `φ` for the characteristic function of `X 0` on the line and `χ(t) = exp (-i t m) φ(t)` for
that of `X 0 - m`. Inversion on the integers and the substitution `t = u / √n` give, with
`x = (k - n m) / √n`,

`√n · P(Sₙ = k) = (2π)⁻¹ ∫_{|u| ≤ π√n} exp (-i u x) χ(u / √n)ⁿ du`,

and Fourier inversion for the Gaussian writes the normal density at `x` as
`(2π)⁻¹ ∫ exp (-i u x) exp (-σ² u² / 2) du`. The difference is therefore bounded, independently
of `k`, by `(2π)⁻¹ ∫ |1_{|u| ≤ π√n} χ(u / √n)ⁿ - exp (-σ² u² / 2)| du`, and this integral tends
to `0`:

* on the window `|u| ≤ δ √n` the integrand tends to `0` pointwise, by the central limit theorem
  for characteristic functions, and is dominated by `exp (-σ² u² / 4) + exp (-σ² u² / 2)`, by the
  bound `|χ(v)| ≤ exp (-σ² v² / 4)` for small `|v|` that comes from the Taylor expansion of `χ`;
* on `δ √n < |u| ≤ π √n` the span hypothesis bounds `|χ|` by some `η < 1`, so this piece is at
  most `2π √n ηⁿ` plus a Gaussian tail.

For an infinite second moment, the same inversion bound uses the uncentered characteristic
function `φ` and a zero limit in place of the normal characteristic function. Near zero,
`(1 - ‖φ(t)‖²) / t²` tends to infinity, giving both Gaussian domination and
`φ(u / √n)ⁿ → 0` for `u ≠ 0`. The bound away from zero again follows from maximal span one.

## Main results

* `TauCeti.Probability.localLimit_lattice`: Gnedenko's lattice local limit theorem, with no
  moment hypothesis.
* `TauCeti.Probability.localLimit_lattice_of_memLp`: Gnedenko's local limit theorem for
  independent identically distributed integer summands of maximal span one with a finite second
  moment.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.3 (p. 162) and its
  proof (pp. 163–164), in the case of span `1`.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex Real
open scoped NNReal Topology

namespace TauCeti.Probability

/-! ### Local probabilities and the normal density -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Inversion on the integers after the substitution `t = u / √n`: if the characteristic function
of `X 0` is `exp (i t m) χ(t)`, then
`√n · P(Sₙ = k) = (2π)⁻¹ ∫_{-π√n}^{π√n} exp (-i u x) χ(u / √n)ⁿ du` with `x = (k - n m) / √n`. -/
private theorem sqrt_mul_measureReal_sum_eq_integral [IsFiniteMeasure P] {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {m : ℝ} {χ : ℝ → ℂ}
    (hφ : ∀ t, charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) t = cexp (t * m * I) * χ t)
    {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    ((√n * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} : ℝ) : ℂ) = (2 * π : ℂ)⁻¹ *
      ∫ u in -(π * √n)..π * √n, cexp (-(u * ((k - n * m) / √n : ℝ) * I)) * χ (u / √n) ^ n := by
  have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  -- Substitute `t = u / √n` in the inversion formula on the integers.
  have hsub := intervalIntegral.integral_comp_div
    (fun t : ℝ ↦ cexp (-(t * (k - n * m) * I)) * χ t ^ n) (a := -(π * √n)) (b := π * √n) hsn
  rw [neg_div, mul_div_cancel_right₀ _ hsn] at hsub
  rw [Complex.ofReal_mul, hindep.measureReal_sum_range_eq_integral_charFun_pow hident]
  have hint : (∫ u in -(π * √n)..π * √n,
      cexp (-(u * ((k - n * m) / √n : ℝ) * I)) * χ (u / √n) ^ n) =
      ∫ u in -(π * √n)..π * √n, cexp (-(((u / √n : ℝ) : ℂ) * (k - n * m) * I)) *
        χ (u / √n) ^ n := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast
    ring_nf
  have hφn : (∫ t in -π..π, cexp (-(t * k * I)) *
      charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) t ^ n) =
      ∫ t in -π..π, cexp (-(t * (k - n * m) * I)) * χ t ^ n := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hφ, mul_pow, ← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.exp_add]
    ring_nf
  rw [hint, hsub, hφn, real_smul]
  ring

/-- The error of the local approximation at `k` is bounded, independently of `k`, by
`(2π)⁻¹ ∫ ‖1_{|u| ≤ π√n} χ(u / √n)ⁿ - charFun (gaussianReal 0 v) u‖ du`. -/
private theorem abs_sqrt_mul_measureReal_sum_sub_gaussianPDFReal_le [IsFiniteMeasure P]
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m : ℝ} {χ : ℝ → ℂ} (hχ : Continuous χ)
    (hφ : ∀ t, charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) t = cexp (t * m * I) * χ t)
    {v : ℝ≥0} (hv : v ≠ 0) {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    |√n * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        gaussianPDFReal 0 v ((k - n * m) / √n)| ≤
      (2 * π)⁻¹ * ∫ u, ‖(Set.Ioc (-(π * √n)) (π * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u -
        charFun (gaussianReal 0 v) u‖ := by
  set x : ℝ := (k - n * m) / √n
  set T := Set.Ioc (-(π * √n)) (π * √n)
  have hT : IntegrableOn (fun u : ℝ ↦ cexp (-(u * x * I)) * χ (u / √n) ^ n) T :=
    (by fun_prop : Continuous fun u : ℝ ↦ cexp (-(u * x * I)) * χ (u / √n) ^ n).integrableOn_Ioc
  have hG := (Measure.integrable_cexp_mul_charFun_iff (μ := gaussianReal 0 v) x).2
    (integrable_charFun_gaussianReal 0 hv)
  have h := sqrt_mul_measureReal_sum_eq_integral hindep hident hφ hn k
  rw [intervalIntegral.integral_of_le (neg_le_self (by positivity)),
    ← integral_indicator measurableSet_Ioc] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h,
    gaussianPDFReal_eq_integral_cexp_mul_charFun, ← mul_sub,
    ← integral_sub (hT.integrable_indicator measurableSet_Ioc) hG, norm_mul]
  have h2π : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h2π]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun u ↦ ?_))
  simp only [Set.indicator_mul_right _ (fun u : ℝ ↦ cexp (-(u * x * I))), ← mul_sub, norm_mul]
  simp [Complex.norm_exp]

/-- **Gnedenko's local limit theorem for integer laws with a finite variance.** Let `X 0, X 1, …`
be independent, identically distributed and integer valued, with the law of `X 0` of maximal span
one and `X 0` square integrable, of mean `m` and variance `σ²`. Then, uniformly in `k : ℤ`,
`√n · P(X 0 + ⋯ + X (n - 1) = k) - (2πσ²)^(-1/2) exp (-(k - n m)² / (2 n σ²)) → 0`; the second
term is the normal density with mean `0` and variance `σ²` at `(k - n m) / √n`. -/
theorem localLimit_lattice_of_memLp [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpanOne) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
            ((k - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  intro ε hε
  have hV := hspan.variance_pos hX
  set V := Var[fun ω ↦ (X 0 ω : ℝ); P]
  set m := P[fun ω ↦ (X 0 ω : ℝ)]
  have hY : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
  -- `Z = (X 0 - m) / σ` is standardized, with characteristic function `ψ`, and `χ(t) = ψ(σ t)`.
  set Z := fun ω ↦ ((X 0 ω : ℝ) - m) / √V
  have hZ0 : P[Z] = 0 := integral_sub_integral_div_sqrt_variance (hX.integrable one_le_two)
  have hZ1 : P[Z ^ 2] = 1 := integral_sub_integral_div_sqrt_variance_sq hY hV.ne'
  have hZ : AEMeasurable Z P := by fun_prop
  set χ : ℝ → ℂ := fun t ↦ charFun (P.map Z) (√V * t)
  have hχ : Continuous χ := continuous_charFun.comp (continuous_const.mul continuous_id)
  have hφ (t : ℝ) : charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) t =
      cexp (t * m * I) * χ t := by
    have hmap : (P.map (X 0)).map (Int.cast : ℤ → ℝ) = (P.map Z).map fun z ↦ m + √V * z := by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable
        (hident 0).aemeasurable_fst, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ]
      congr 1 with ω
      simp only [Function.comp_apply, Z]
      field_simp
      ring
    rw [hmap, charFun_map_affine, mul_comm (m : ℂ)]
  have hv : V.toNNReal ≠ 0 := by simpa using hV
  have hlim (u : ℝ) := tendsto_charFun_mul_div_sqrt_pow hZ hZ0 hZ1 (σ := √V) u
  rw [Real.sq_sqrt hV.le] at hlim
  obtain ⟨δ₀, hδ₀, hsmall₀⟩ := exists_norm_charFun_mul_le_exp hZ hZ0 hZ1 √V
  obtain ⟨δ, hδ, hδπ, hδδ₀⟩ : ∃ δ, 0 < δ ∧ δ < π ∧ δ ≤ δ₀ :=
    ⟨min δ₀ (π / 2), by positivity, (min_le_right _ _).trans_lt (by linarith [pi_pos]),
      min_le_left _ _⟩
  have hsmall (v : ℝ) (hv : |v| ≤ δ) := hsmall₀ v (hv.trans hδδ₀)
  -- Away from the origin, `|χ| = |φ|` is bounded away from one by the span condition.
  obtain ⟨η, hη, hfar⟩ := hspan.exists_lt_one_forall_norm_charFun_le_of_le_abs hδ
  have hfar' (v : ℝ) (h₁ : δ ≤ |v|) (h₂ : |v| ≤ π) : ‖χ v‖ ≤ η := by
    refine (hfar v h₁ h₂).trans_eq' ?_
    rw [hφ, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcore := tendsto_integral_norm_indicator_Ioc_pow_sub hχ.measurable
    (integrable_charFun_gaussianReal 0 hv) (.of_forall hlim) hδ hδπ (by positivity) hsmall hη hfar'
  filter_upwards [(hcore.const_mul (2 * π)⁻¹).eventually (ge_mem_nhds (by simpa using hε)),
    eventually_ne_atTop 0] with n hn hn₀ k
  exact (abs_sqrt_mul_measureReal_sum_sub_gaussianPDFReal_le hindep hident hχ hφ hv hn₀ k).trans hn

/-- The scaled lattice atom is bounded by the integral of the norm of the scaled
characteristic-function power over its Fourier inversion window. -/
private theorem sqrt_mul_measureReal_sum_le_integral_norm
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (n : ℕ) (k : ℤ) :
    √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤
      (2 * π)⁻¹ * ∫ u, ‖(Set.Ioc (-(π * √n)) (π * √n)).indicator (fun u ↦
        charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) (u / √n) ^ n) u‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let φ := charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ))
  let := hindep.isProbabilityMeasure
  have h := sqrt_mul_measureReal_sum_eq_integral hindep hident (m := 0) (χ := φ)
    (by intro t; simp [φ]) hn k
  have hends : -(π * √(n : ℝ)) ≤ π * √(n : ℝ) := neg_le_self (by positivity)
  simp only [mul_zero, sub_zero] at h
  have hmass : 0 ≤ √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} := by positivity
  rw [← Real.norm_of_nonneg hmass, ← Complex.norm_real, h, norm_mul]
  have h2π : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_two, Complex.norm_of_nonneg pi_pos.le]
  rw [h2π]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm hends).trans_eq ?_
  rw [intervalIntegral.integral_of_le hends, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [φ, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_I_re,
    ← Complex.ofReal_mul, Complex.ofReal_im, neg_zero, Real.exp_zero,
    one_mul, norm_indicator_eq_indicator_norm]

/-- If the common law has maximal span one and infinite second moment, the rescaled masses of
the partial sums tend to zero uniformly over the integers. -/
private theorem localLimit_lattice_zero_of_not_memLp {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpanOne) (hX : ¬ MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ ε := by
  let μ := (P.map (X 0)).map (Int.cast : ℤ → ℝ)
  have hX₀ := (hident 0).aemeasurable_fst
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  let := hindep.isProbabilityMeasure
  let : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hmap : μ = P.map (fun ω ↦ (X 0 ω : ℝ)) :=
    AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable hX₀
  have hμ : ¬ MemLp id 2 μ := by
    rw [hmap]
    exact fun h ↦ hX ((memLp_map_measure_iff aestronglyMeasurable_id
      (hcast.comp_aemeasurable hX₀)).1 h)
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.1
    (μ.eventually_norm_charFun_le_exp_neg_mul_sq_of_not_memLp hμ 1)
  obtain ⟨δ, hδ, hδπ, hδr⟩ : ∃ δ, 0 < δ ∧ δ < π ∧ δ < r :=
    ⟨min (π / 2) (r / 2), by positivity, (min_le_left _ _).trans_lt (by linarith [pi_pos]),
      (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨η, hη, hfar⟩ := hspan.exists_lt_one_forall_norm_charFun_le_of_le_abs hδ
  have hlim : ∀ᵐ u ∂(volume : Measure ℝ),
      Tendsto (fun n : ℕ ↦ charFun μ (u / √(n : ℝ)) ^ n) atTop (𝓝 0) :=
    (volume.ae_ne 0).mono fun _ hu ↦ μ.tendsto_charFun_div_sqrt_pow_zero_of_not_memLp hμ hu
  have hcore := tendsto_integral_norm_indicator_Ioc_pow_sub
    (continuous_charFun (μ := μ)).measurable (integrable_zero ℝ ℂ volume) hlim hδ hδπ one_pos
    (fun v hv ↦ hsmall (by simpa [Real.dist_eq] using hv.trans_lt hδr)) hη hfar
  intro ε hε
  have hbound := (hcore.const_mul (2 * π)⁻¹).eventually (ge_mem_nhds (by simpa using hε))
  filter_upwards [hbound] with n hn k
  exact (sqrt_mul_measureReal_sum_le_integral_norm hindep hident n k).trans
    (by simpa only [Pi.zero_apply, sub_zero] using hn)

/-- **Gnedenko's lattice local limit theorem.** For independent identically distributed
integer-valued summands of maximal span one, the rescaled masses of their partial sums are
uniformly approximated by the normal density with the summands' variance at the centered,
rescaled lattice points. If the second moment is infinite, the normal term is zero and
the rescaled masses tend uniformly to zero. -/
theorem localLimit_lattice (X : ℕ → Ω → ℤ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpanOne) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
            ((k - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  let := hindep.isProbabilityMeasure
  by_cases hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P
  · exact localLimit_lattice_of_memLp X hindep hident hspan hX
  · have hm : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
      (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
    rw [variance_of_not_memLp hm.aestronglyMeasurable hX, Real.toNNReal_zero,
      gaussianPDFReal_zero_var]
    intro ε hε
    filter_upwards [localLimit_lattice_zero_of_not_memLp hindep hident hspan hX ε hε] with n hn k
    rw [Pi.zero_apply, sub_zero, abs_of_nonneg (by positivity)]
    exact hn k

end TauCeti.Probability
