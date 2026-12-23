/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.LocalLimit.MaximalSpan.One
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.IntInversion
import TauCeti.Probability.LocalLimit.Analytic
import TauCeti.Probability.LocalLimit.CharFun
import TauCeti.Probability.LocalLimit.Norming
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
a coset `b + hℤ` with `h ≥ 2` puts no mass on most integers. For a square integrable law it is
exactly what the theorem needs: the uniform approximation of `√n · P(Sₙ = k)` by the normal density
holds if and only if the law has maximal span one.

## Proof

Consider first a finite second moment, and write `φ` for the characteristic function of `X 0` on
the line. By the central limit theorem `(Sₙ - n m) / √n` converges in distribution to the normal law
with mean `0` and variance `σ²`, and the Taylor expansion of the characteristic function of
`X 0 - m` gives `|φ(v)| ≤ exp (-σ² v² / 4)` for small `|v|`, so
`|φ(u / √n)|ⁿ ≤ exp (-σ² u² / 4)` for `|u| ≤ δ √n`. The lattice local limit theorem with a general
norming, `TauCeti.Probability.localLimit_lattice_of_tendstoInDistribution`, therefore applies with
`a n = √n` and `b n = n m`.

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
* `TauCeti.Probability.hasMaximalSpanOne_of_localLimit_lattice`: conversely, for identically
  distributed square integrable integer summands, the conclusion of the theorem forces maximal
  span one.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.3 (p. 162) and its
  proof (pp. 163–164), in the case of span `1` and a finite second moment.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

namespace TauCeti.Probability

/-! ### The local limit theorem -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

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
  have hV := hspan.variance_pos hX
  set V := Var[fun ω ↦ (X 0 ω : ℝ); P]
  set m := P[fun ω ↦ (X 0 ω : ℝ)]
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hY : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    hcast.comp_aemeasurable (hident 0).aemeasurable_fst
  have hconv : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - n * m) / √n) atTop id (fun _ ↦ P)
      (gaussianReal 0 V.toNNReal) := by
    simpa only [inv_mul_eq_div] using tendstoInDistribution_inv_sqrt_mul_sum_sub
      (X := fun i ω ↦ (X i ω : ℝ)) HasLaw.id hX
      (hindep.comp (fun _ ↦ (Int.cast : ℤ → ℝ)) fun _ ↦ hcast) fun i ↦ (hident i).comp hcast
  -- `Z = (X 0 - m) / σ` is standardized, so `‖φ(t)‖ = ‖charFun Z (σ t)‖ ≤ exp (-σ² t² / 4)`
  -- near `0`.
  set Z := fun ω ↦ ((X 0 ω : ℝ) - m) / √V
  have hZ0 : P[Z] = 0 := integral_sub_integral_div_sqrt_variance (hX.integrable one_le_two)
  have hZ1 : P[Z ^ 2] = 1 := integral_sub_integral_div_sqrt_variance_sq hY hV.ne'
  obtain ⟨δ, hδ, hsmall⟩ := exists_norm_charFun_mul_le_exp (by fun_prop) hZ0 hZ1 √V
  have hφ (t : ℝ) : ‖charFun (P.map Z) (√V * t)‖ = ‖charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t‖ := by
    have hmap : P.map Z = (P.map fun ω ↦ (X 0 ω : ℝ)).map fun x ↦ (x - m) / √V := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY, Function.comp_def]
    rw [hmap, norm_charFun_map_sub_div, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hV).ne']
  have h := localLimit_lattice_of_tendstoInDistribution hindep hident
    ((Measure.hasMaximalSpan_one_iff (c := 0)).2 hspan)
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (fun r hr₀ hr ↦ tendsto_sqrt_mul_pow_of_lt_one hr₀.le hr) hconv hδ
    (integrable_exp_neg_mul_sq (b := √V ^ 2 / 4) (by positivity)) ?_
  · simpa [charFunDensity_gaussianReal] using h
  filter_upwards [eventually_gt_atTop 0] with n hn t ht
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [← hφ]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hsmall _ ?_) n).trans_eq ?_
  · rwa [abs_div, Function.comp_apply, abs_of_pos hsn, div_le_iff₀ hsn]
  · rw [← Real.exp_natCast_mul, Function.comp_apply, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    congr 1
    field_simp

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
  obtain ⟨δ, hδ, hnear⟩ := exists_mul_sq_le_one_sub_norm_charFun_sq hμ M
  -- Away from `0`, the span condition bounds `‖φ‖` by `η₀ < 1`.
  obtain ⟨η, hη, hfar⟩ := hspan.exists_lt_one_forall_norm_charFun_le_of_le_abs hδ
  set η₀ := max η 0
  filter_upwards [eventually_ne_atTop 0, (tendsto_order.1 (tendsto_sqrt_mul_pow_of_lt_one
    (le_max_right η 0) (max_lt hη one_pos))).2 (ε / 2) (by positivity)] with n hn hηn k
  -- `√n · P(Sₙ = k) ≤ (2π)⁻¹ √n ∫_{-π}^{π} ‖φ‖ⁿ ≤ (2π)⁻¹ √(2π / M) + √n η₀ⁿ = ε / 2 + √n η₀ⁿ`.
  have hint := integral_norm_pow_le_sqrt_add continuous_charFun.measurable (by positivity)
    pi_pos.le (le_max_right η 0) hnear (fun t h₁ h₂ ↦ (hfar t h₁ h₂).trans (le_max_left _ _)) hn
  calc √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k}
      ≤ √(n : ℝ) * ((2 * π)⁻¹ * (√(2 * π / (n * M)) + 2 * π * η₀ ^ n)) := by
        gcongr
        exact (hindep.measureReal_sum_range_le_integral_norm_charFun_pow hident n k).trans
          (by gcongr)
    _ = (2 * π)⁻¹ * (√(n : ℝ) * √(2 * π / (n * M))) + √(n : ℝ) * η₀ ^ n := by
        field_simp
    _ ≤ ε := by
        rw [inv_two_pi_mul_sqrt_mul_sqrt_eq hε hn]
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

/-! ### The span hypothesis is necessary -/

/-- If the law of `X 0` is carried by the coset `b + hℤ`, then `Sₙ` lies in `n b + hℤ` almost
surely, so `P(Sₙ = k) = 0` for every `k` outside it. -/
private theorem measureReal_sum_eq_zero_of_not_dvd {X : ℕ → Ω → ℤ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {b k : ℤ} {h n : ℕ}
    (hb : P.map (X 0) {k : ℤ | ¬ (h : ℤ) ∣ k - b} = 0) (hk : ¬ (h : ℤ) ∣ k - n * b) :
    P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} = 0 := by
  rw [measureReal_def, measure_mono_null (fun ω hω ↦ ?_)
    (ae_iff.1 (ae_dvd_sum_range_sub_of_identDistrib hident (ae_iff.2 hb) n)), ENNReal.toReal_zero]
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rwa [hω]

/-- If `X 0` is square integrable with variance `0`, then it is almost surely a constant `c`, and
`Sₙ = n c` almost surely. -/
private theorem exists_measureReal_sum_eq_one_of_variance_eq_zero [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℤ} (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) (hV : Var[fun ω ↦ (X 0 ω : ℝ); P] = 0) :
    ∃ c : ℤ, ∀ n : ℕ, P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * c} = 1 := by
  have hc := ae_eq_integral_of_variance_eq_zero hX hV
  obtain ⟨ω₀, hω₀⟩ := hc.exists
  have h0 : X 0 =ᵐ[P] fun _ ↦ X 0 ω₀ := hc.mono fun ω hω ↦ by exact_mod_cast hω.trans hω₀.symm
  refine ⟨X 0 ω₀, fun n ↦ ?_⟩
  rw [measureReal_def, measure_congr (ae_eq_univ.2 ?_), measure_univ, ENNReal.toReal_one]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 (ae_forall_eq_of_identDistrib hident h0))
  rw [Set.mem_ofPred_eq]
  exact fun hall ↦ hω (by simp [hall])

/-- **The span hypothesis of the lattice local limit theorem is necessary.** Let `X 0, X 1, …` be
identically distributed, integer valued and square integrable, with mean `m` and variance `σ²`.
If, uniformly in `k : ℤ`,
`√n · P(X 0 + ⋯ + X (n - 1) = k) - (2πσ²)^(-1/2) exp (-(k - n m)² / (2 n σ²)) → 0`,
then the law of `X 0` has maximal span one. Independence is not needed. -/
theorem hasMaximalSpanOne_of_localLimit_lattice [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P)
    (hlim : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
            ((k - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε) :
    (P.map (X 0)).HasMaximalSpanOne := by
  set V := Var[fun ω ↦ (X 0 ω : ℝ); P]
  set m := P[fun ω ↦ (X 0 ω : ℝ)]
  -- If the law is carried by a coset `b + hℤ` with `h ≥ 2` and `σ² > 0`, then `Sₙ` lies in
  -- `n b + hℤ` almost surely, while one of the two integers next to `n m` does not, and there the
  -- normal term stays above a positive constant. If `σ² = 0`, then `X 0` is almost surely a
  -- constant `c`, the normal term vanishes and `√n · P(Sₙ = n c) = √n`.
  rcases (variance_nonneg _ _).eq_or_lt with hV | hV
  · -- With variance `0`, `√n · P(Sₙ = n c) = √n`, while the normal term vanishes.
    replace hV : V = 0 := hV.symm
    obtain ⟨c, hc⟩ := exists_measureReal_sum_eq_one_of_variance_eq_zero hident hX hV
    obtain ⟨n, hn, hn₀⟩ := ((hlim (1 / 2) (by norm_num)).and (eventually_ne_atTop 0)).exists
    have h1 : (1 : ℝ) ≤ √(n : ℝ) :=
      Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn₀)
    have := hn (n * c)
    simp [hc, hV, gaussianPDFReal_zero_var, abs_of_nonneg] at this
    linarith
  -- Otherwise suppose that the law is carried by a coset `b + hℤ` with `h ≥ 2`.
  by_contra hspan
  simp only [Measure.hasMaximalSpanOne_iff, not_forall, not_not] at hspan
  obtain ⟨b, h, hh, hb⟩ := hspan
  have hg := gaussianPDFReal_pos 0 V.toNNReal 1 (by simpa using hV)
  obtain ⟨n, hn, hn₀⟩ :=
    ((hlim (gaussianPDFReal 0 V.toNNReal 1 / 2) (by positivity)).and
      (eventually_ne_atTop 0)).exists
  -- One of `⌊n m⌋` and `⌊n m⌋ + 1` lies outside `n b + hℤ`.
  obtain ⟨k, hk, hkm⟩ : ∃ k : ℤ, ¬ (h : ℤ) ∣ k - n * b ∧ |(k : ℝ) - n * m| ≤ 1 := by
    have h₁ := Int.floor_le ((n : ℝ) * m)
    have h₂ := Int.lt_floor_add_one ((n : ℝ) * m)
    by_cases hd : (h : ℤ) ∣ ⌊(n : ℝ) * m⌋ - n * b
    · refine ⟨⌊(n : ℝ) * m⌋ + 1, fun hd' ↦ ?_, ?_⟩
      · have := Int.le_of_dvd one_pos (by simpa using Int.dvd_sub hd' hd)
        omega
      · rw [abs_le]; push_cast; constructor <;> linarith
    · exact ⟨_, hd, by rw [abs_le]; constructor <;> linarith⟩
  -- There `P(Sₙ = k) = 0`, while the normal term is at least its value at `1`.
  have hle : gaussianPDFReal 0 V.toNNReal 1 ≤
      gaussianPDFReal 0 V.toNNReal ((k - n * m) / √(n : ℝ)) := by
    refine gaussianPDFReal_le_of_sq_le ?_
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn₀
    simp only [sub_zero, one_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (div_le_one (by positivity)).2
      (by nlinarith [sq_abs ((k : ℝ) - n * m), abs_nonneg ((k : ℝ) - n * m)])
  have := hn k
  rw [measureReal_sum_eq_zero_of_not_dvd hident hb hk] at this
  linarith [(abs_le.1 this).1]

end TauCeti.Probability
