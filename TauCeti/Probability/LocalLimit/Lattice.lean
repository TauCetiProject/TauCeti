/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.LocalLimit.MaximalSpan.One
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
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
law has maximal span one, with mean `m` and variance `σ²` (positive when finite, since such a law
is not a point mass), and let
`Sₙ = X 0 + ⋯ + X (n - 1)`. Then the local probabilities of `Sₙ` are uniformly close to the normal
density: uniformly in the integer `k`,

`√n · P(Sₙ = k) - (2πσ²)^(-1/2) exp (-(k - n m)² / (2 n σ²)) → 0`.

The central limit theorem only compares the distribution functions of `(Sₙ - n m) / √n` with the
normal one; the local theorem compares individual probabilities, at the scale `1 / √n` of the
spacing of the lattice `(ℤ - n m) / √n`. The span hypothesis cannot be dropped: a law carried by
a coset `b + hℤ` with `h ≥ 2` puts no mass on most integers.

## Proof

Consider first a finite second moment. Write `φ` for the characteristic function of `X 0` on the
line and `χ(t) = exp (-i t m) φ(t)` for that of `X 0 - m`. Inversion on the integers and the
substitution `t = u / √n` give, with `x = (k - n m) / √n`,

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

No moment hypothesis is needed. If `X 0` is not square integrable, its variance is `0` by
Mathlib's convention, the normal density with variance `0` is the zero function, and the theorem
says that `√n · P(Sₙ = k) → 0` uniformly in `k`. Inversion gives
`√n · P(Sₙ = k) ≤ (2π)⁻¹ √n ∫_{-π}^{π} |φ(t)|ⁿ dt`. With an infinite second moment,
`(1 - |φ(t)|²) / t² → ∞` as `t → 0`, so for every `M` there is `δ > 0` with
`|φ(t)|ⁿ ≤ exp (-n M t² / 2)` for `|t| < δ`, while `|φ| ≤ η < 1` on `δ ≤ |t| ≤ π`. Hence the
bound is at most `(2π)⁻¹ √(2π / M) + √n ηⁿ`, which is eventually as small as we like.

## Main results

* `TauCeti.Probability.localLimit_lattice`: Gnedenko's local limit theorem for independent
  identically distributed integer summands of maximal span one.
* `TauCeti.Probability.localLimit_lattice_of_memLp`: its case of a finite second moment.
* `TauCeti.Probability.localLimit_lattice_of_not_memLp`: its case of an infinite second moment,
  `√n · P(Sₙ = k) → 0` uniformly in `k`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.3 (p. 162) and its
  proof (pp. 163–164), in the case of span `1` and a finite second moment.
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
    (integrable_charFun_gaussianReal 0 hv) hlim hδ hδπ (by positivity) hsmall hη hfar'
  filter_upwards [(hcore.const_mul (2 * π)⁻¹).eventually (ge_mem_nhds (by simpa using hε)),
    eventually_ne_atTop 0] with n hn hn₀ k
  exact (abs_sqrt_mul_measureReal_sum_sub_gaussianPDFReal_le hindep hident hχ hφ hv hn₀ k).trans hn

/-- **Gnedenko's local limit theorem for integer laws with an infinite second moment.** Let
`X 0, X 1, …` be independent, identically distributed and integer valued, with the law of `X 0` of
maximal span one and `X 0` not square integrable. Then `√n · P(X 0 + ⋯ + X (n - 1) = k) → 0`
uniformly in `k : ℤ`. -/
theorem localLimit_lattice_of_not_memLp [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpanOne) (hX : ¬MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ≤ ε := by
  intro ε hε
  set μ := (P.map (X 0)).map (Int.cast : ℤ → ℝ)
  have hY : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
  have hμeq : μ = P.map fun ω ↦ (X 0 ω : ℝ) := AEMeasurable.map_map_of_aemeasurable
    (measurable_of_countable _).aemeasurable (hident 0).aemeasurable_fst
  have hμ : ¬MemLp id 2 μ := by
    rwa [hμeq, memLp_map_measure_iff aestronglyMeasurable_id hY]
  -- Near `0`, `‖φ t‖ ^ 2 ≤ 1 - M t ^ 2`, for `M` as large as we like.
  set M : ℝ := 2 / (π * ε ^ 2)
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ t, |t| < δ → M * t ^ 2 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((tendsto_one_sub_norm_charFun_sq_div_sq_atTop hμ).eventually (eventually_ge_atTop M)))
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht₀
    · simp
    · exact (le_div_iff₀ (by positivity)).1 (h (by simpa using ht) ht₀)
  -- Away from `0`, the span condition bounds `‖φ‖` by `η₀ < 1`.
  obtain ⟨η, hη, hfar⟩ := hspan.exists_lt_one_forall_norm_charFun_le_of_le_abs hδ
  set η₀ := max η 0
  filter_upwards [eventually_ne_atTop 0, (tendsto_order.1 (tendsto_self_mul_const_pow_of_lt_one
    (le_max_right η 0) (max_lt hη one_pos))).2 (ε / 2) (by positivity)] with n hn hηn k
  -- `√n · P(Sₙ = k) ≤ (2π)⁻¹ √n ∫_{-π}^{π} ‖φ‖ⁿ ≤ (2π)⁻¹ √(2π / M) + √n η₀ⁿ = ε / 2 + √n η₀ⁿ`.
  have hint := integral_norm_pow_le_sqrt_add continuous_charFun.measurable (by positivity)
    pi_pos.le (le_max_right η 0) hnear (fun t h₁ h₂ ↦ (hfar t h₁ h₂).trans (le_max_left _ _)) hn
  have hgauss : √(n : ℝ) * √(2 * π / (n * M)) = π * ε := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ π * ε)]
    congr 1
    simp only [M]
    field_simp
  have hsqrt : √(n : ℝ) * η₀ ^ n ≤ n * η₀ ^ n := by
    gcongr
    exact Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn))
  calc √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k}
      ≤ √(n : ℝ) * ((2 * π)⁻¹ * (√(2 * π / (n * M)) + 2 * π * η₀ ^ n)) := by
        gcongr
        exact (hindep.measureReal_sum_range_le_integral_norm_charFun_pow hident n k).trans
          (by gcongr)
    _ = (2 * π)⁻¹ * (√(n : ℝ) * √(2 * π / (n * M))) + √(n : ℝ) * η₀ ^ n := by
        field_simp
    _ ≤ ε := by
        rw [hgauss]
        have : (2 * π)⁻¹ * (π * ε) = ε / 2 := by field_simp
        linarith

/-- **Gnedenko's local limit theorem for integer laws.** Let `X 0, X 1, …` be independent,
identically distributed and integer valued, with the law of `X 0` of maximal span one, mean `m`
and variance `σ²`. Then, uniformly in `k : ℤ`,
`√n · P(X 0 + ⋯ + X (n - 1) = k) - (2πσ²)^(-1/2) exp (-(k - n m)² / (2 n σ²)) → 0`; the second
term is the normal density with mean `0` and variance `σ²` at `(k - n m) / √n`. No moment is
assumed: if `X 0` is not square integrable, then `σ² = 0` by convention, the normal term is `0`,
and the statement says that `√n · P(X 0 + ⋯ + X (n - 1) = k) → 0` uniformly in `k`. -/
theorem localLimit_lattice [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpanOne) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
            ((k - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  by_cases hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P
  · exact localLimit_lattice_of_memLp X hindep hident hspan hX
  intro ε hε
  have hY : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
  filter_upwards [localLimit_lattice_of_not_memLp X hindep hident hspan hX ε hε] with n hn k
  rw [variance_of_not_memLp hY.aestronglyMeasurable hX, Real.toNNReal_zero,
    gaussianPDFReal_zero_var, Pi.zero_apply, sub_zero, abs_of_nonneg (by positivity)]
  exact hn k

end TauCeti.Probability
