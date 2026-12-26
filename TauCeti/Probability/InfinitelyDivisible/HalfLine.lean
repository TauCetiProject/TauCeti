/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Growth
import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse
import TauCeti.Probability.InfinitelyDivisible.ScaledRoot

/-!
# Infinitely divisible laws on the half-line

A law `μ` with Lévy–Khintchine triplet `T = (b, σ², ν)` is carried by `[0, ∞)` if and only if

* there is no Gaussian part, `σ² = 0`;
* the Lévy measure `ν` is carried by `[0, ∞)`, hence by `(0, ∞)` since `ν {0} = 0`;
* `ν` integrates `min 1 x`, so the jumps have bounded variation;
* the drift `b - ∫_{(0, 1]} x dν` left once the small jumps are no longer compensated is
  nonnegative.

These are the triplets of the laws of subordinators, the Lévy processes with nondecreasing paths.

**Sufficiency.** Under the four conditions, for `s ≥ 0` the Laplace exponent `ψ_T(s)` of the
triplet is minus the subordinator Laplace exponent `TauCeti.laplaceExponent`
(`TauCeti.tripletLogLaplace_eq_of_integrable_min_one`), which is nonnegative by the Bernstein form
of the Lévy–Khintchine formula (`TauCeti.laplaceExponent_eq_bernsteinLevyKhintchineExponent`), so
`ψ_T(s) ≤ 0` for `s ≥ 0`.
Now `ψ_T` is also the Laplace exponent of `μ` on `[0, ∞)` (`TauCeti.HasLevyTriplet.logLaplace_eq`),
which would tend to `+∞` if `μ` charged `(-∞, 0)` (`TauCeti.tendsto_logLaplace_atTop`, by
Chernoff's bound). So `μ` does not charge `(-∞, 0)`.

**Necessity.** If `μ` does not charge `(-∞, 0)`, neither do its convolution roots `ν n`, since `n`
negative draws have a negative sum. The scaled roots `n • ν n` converge to `ν` away from the origin
(`TauCeti.HasLevyTriplet.tendstoAwayFromZero_root`), so `ν` does not charge `(-∞, 0)` either.
Hence `ψ_T` is the Laplace exponent of `μ` on `[0, ∞)`, and it is nonpositive there. Its growth at
`+∞` gives the other three conditions: `ψ_T(s) / s²` tends to `σ² / 2`, so `σ² = 0`; a linear
upper bound on `ψ_T` makes `ν` integrate `min 1 x`; and then `-ψ_T(s) / s` tends to
`b - ∫_{(0, 1]} x dν` (`TauCeti.tendsto_bernsteinLevyKhintchineExponent_div_atTop`), which is
therefore nonnegative.

**Laplace transform.** On `[0, ∞)`, the Laplace transform of a law `μ` that does not charge
`(-∞, 0)` is `exp (-Φ_T)`, where `Φ_T` is the subordinator Laplace exponent
`TauCeti.laplaceExponent`: here `ψ_T = -Φ_T`, since the four conditions hold.

## Main results

* `TauCeti.HasLevyTriplet.measure_Iio_zero_eq_zero`: a law whose triplet satisfies the four
  conditions does not charge `(-∞, 0)`.
* `TauCeti.HasLevyTriplet.ae_nonneg_levyMeasure`: the Lévy measure of a law that does not charge
  `(-∞, 0)` is carried by `[0, ∞)`.
* `TauCeti.HasLevyTriplet.measure_Iio_zero_eq_zero_iff`: a law with a triplet does not charge
  `(-∞, 0)` if and only if the triplet satisfies the four conditions.
* `TauCeti.HasLevyTriplet.integral_exp_neg`: `∫ e^{-s x} μ(dx) = exp (-Φ_T(s))` for `s ≥ 0` if `μ`
  does not charge `(-∞, 0)`.

## References

* A. Klenke, *Probability Theory*, 3rd ed., Universitext, Springer, 2020, Theorem 16.14.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.5(ii).
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorem 24.11.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace TauCeti

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- **Infinitely divisible laws on the half-line.** A law whose triplet `(b, σ², ν)` has `σ² = 0`,
`ν` carried by `[0, ∞)` and integrating `min 1 x`, and `b - ∫_{(0, 1]} x dν ≥ 0`, does not charge
`(-∞, 0)`. -/
theorem HasLevyTriplet.measure_Iio_zero_eq_zero (h : HasLevyTriplet μ T)
    (hσ : T.gaussVar = 0) (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x)
    (hint : Integrable (fun x ↦ min 1 x) T.levyMeasure)
    (hb : 0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) : μ (Iio 0) = 0 := by
  -- Under the four conditions `ψ_T(s) ≤ 0` for `s ≥ 0`.
  have hψ {s : ℝ} (hs : 0 ≤ s) : tripletLogLaplace T s ≤ 0 := by
    rw [tripletLogLaplace_eq_of_integrable_min_one hν hint hs, hσ, NNReal.coe_zero, zero_mul,
      zero_div, zero_sub, neg_nonpos, laplaceExponent_eq_bernsteinLevyKhintchineExponent T hν s,
      bernsteinLevyKhintchineExponent_apply]
    exact add_nonneg (add_nonneg le_rfl (mul_nonneg hb hs)) (bernsteinLevyJumpExponent_nonneg _ hs)
  -- A law charging `(-∞, 0)` would have a Laplace exponent tending to `+∞`.
  by_contra hneg
  obtain ⟨s, hgt, hs⟩ := (((tendsto_logLaplace_atTop
    (fun s hs ↦ h.integrable_exp_neg_mul hν hs) hneg).eventually_gt_atTop 0).and
    (eventually_ge_atTop 0)).exists
  rw [h.logLaplace_eq hν hs] at hgt
  exact (hψ hs).not_gt hgt

/-- **No negative jumps.** If a law with triplet `T` does not charge `(-∞, 0)`, then the Lévy
measure of `T` is carried by `[0, ∞)`. -/
theorem HasLevyTriplet.ae_nonneg_levyMeasure (h : HasLevyTriplet μ T) (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂T.levyMeasure, 0 ≤ x := by
  have := h.isProbabilityMeasure
  obtain ⟨ν, hν, hνμ⟩ := h.isInfinitelyDivisible.exists_seq_iidSumLaw_eq
  -- The sum of `n ≥ 1` negative draws from a root is negative.
  have hneg {n : ℕ} (hn : 0 < n) : ν n (Iio 0) = 0 := by
    have hle := measure_pow_le_iidSumLaw (ν n) (s := Iio 0) (t := Iio 0) fun x hx ↦
      Finset.sum_neg (fun i _ ↦ hx i) (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    rw [hνμ n hn, hμ, nonpos_iff_eq_zero] at hle
    exact eq_zero_of_pow_eq_zero hle
  have hnull := (h.tendstoAwayFromZero_root hνμ).measure_sdiff_singleton_eq_zero_of_isOpen
    (fun r hr ↦ (T.measure_abs_ge_lt_top hr).ne) (isOpen_Iio (a := (0 : ℝ)))
    ((eventually_gt_atTop 0).mono fun n hn ↦ by simp [hneg hn]).frequently
  rw [sdiff_singleton_eq_self self_notMem_Iio] at hnull
  exact (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun _ ↦ notMem_Iio.1

/-- **Infinitely divisible laws on the half-line.** A law with triplet `(b, σ², ν)` does not charge
`(-∞, 0)` if and only if `σ² = 0`, `ν` is carried by `[0, ∞)` and integrates `min 1 x`, and
`b - ∫_{(0, 1]} x dν ≥ 0`. -/
theorem HasLevyTriplet.measure_Iio_zero_eq_zero_iff (h : HasLevyTriplet μ T) :
    μ (Iio 0) = 0 ↔ T.gaussVar = 0 ∧ (∀ᵐ x ∂T.levyMeasure, 0 ≤ x) ∧
      Integrable (fun x ↦ min 1 x) T.levyMeasure ∧
      0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure := by
  refine ⟨fun hμ ↦ ?_, fun ⟨hσ, hν, hint, hb⟩ ↦ h.measure_Iio_zero_eq_zero hσ hν hint hb⟩
  have := h.isProbabilityMeasure
  have hν := h.ae_nonneg_levyMeasure hμ
  -- The Laplace transform of `μ` is at most `1` on `[0, ∞)`, so `ψ_T ≤ 0` there.
  have hψ {s : ℝ} (hs : 0 ≤ s) : tripletLogLaplace T s ≤ 0 := by
    have hmgf : mgf id μ (-s) ≤ mgf (fun _ ↦ (0 : ℝ)) μ (-s) := mgf_anti_of_nonpos
      ((measure_eq_zero_iff_ae_notMem.1 hμ).mono fun _ ↦ notMem_Iio.1) (neg_nonpos.2 hs)
      (by simp)
    rw [← h.logLaplace_eq hν hs, logLaplace_eq_log_mgf]
    exact Real.log_nonpos mgf_nonneg (by simpa using hmgf)
  have hψ' : ∀ᶠ s in atTop, tripletLogLaplace T s ≤ 0 :=
    (eventually_ge_atTop 0).mono fun _ ↦ hψ
  have hint := integrable_min_one_of_frequently_tripletLogLaplace_le (C := 0) hν
    (by simpa using hψ'.frequently)
  have hσ : T.gaussVar = 0 := by
    have hle : (T.gaussVar : ℝ) / 2 ≤ 0 := le_of_tendsto (tendsto_tripletLogLaplace_div_sq_atTop hν)
      (hψ'.mono fun s hs ↦ div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg s))
    exact NNReal.coe_eq_zero.1 (le_antisymm (by linarith) T.gaussVar.coe_nonneg)
  refine ⟨hσ, hν, hint, ge_of_tendsto (tendsto_bernsteinLevyKhintchineExponent_div_atTop 0 _
    (T.levyMeasure.map Real.toNNReal)) ?_⟩
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [← laplaceExponent_eq_bernsteinLevyKhintchineExponent T hν]
  have hs' := hψ hs
  rw [tripletLogLaplace_eq_of_integrable_min_one hν hint hs] at hs'
  exact div_nonneg (by linarith [(by positivity : 0 ≤ T.gaussVar * s ^ 2 / 2)]) hs

/-- **The Laplace transform of an infinitely divisible law on the half-line.** If a law `μ` with
triplet `T` does not charge `(-∞, 0)`, then `∫ e^{-s x} μ(dx) = exp (-Φ_T(s))` for every `s ≥ 0`,
where `Φ_T` is the subordinator Laplace exponent `TauCeti.laplaceExponent`. -/
theorem HasLevyTriplet.integral_exp_neg (h : HasLevyTriplet μ T) (hμ : μ (Iio 0) = 0) {s : ℝ}
    (hs : 0 ≤ s) : ∫ x, Real.exp (-(s * x)) ∂μ = Real.exp (-laplaceExponent T s) := by
  obtain ⟨hσ, hν, hint, -⟩ := h.measure_Iio_zero_eq_zero_iff.1 hμ
  have hψ : tripletLogLaplace T s = -laplaceExponent T s := by
    simp [tripletLogLaplace_eq_of_integrable_min_one hν hint hs, hσ]
  simpa [mgf, hψ] using h.mgf_id_neg hν hs

end TauCeti
