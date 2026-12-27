/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.InfinitelyDivisible.Stable
import TauCeti.Probability.LocalLimit.Analytic
import TauCeti.Probability.LocalLimit.Stable.Nonlattice

/-!
# Stone's local limit theorem at the scale `√n`

Let `X 0, X 1, …` be independent identically distributed real random variables with mean `m` and
variance `σ²`, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. If the common law is nonlattice, that is, not
carried by any `c + dℤ` with `d > 0`, then the probabilities that `Sₙ` falls in an interval of
bounded length are uniformly close to those predicted by the normal density: for every `H`,
uniformly in the real `x` and in `h ∈ [0, H]`,

`√n · P(Sₙ ∈ [x, x + h]) - h (2πσ²)^(-1/2) exp (-(x - n m)² / (2 n σ²)) → 0`.

The central limit theorem only gives the probabilities of intervals of length comparable with `√n`.
The law of `Sₙ` need not have a density: the summands may be discrete, for instance with the
values `0`, `1` and `√2`. For lattice laws with a finite second
moment the statement fails, and `TauCeti.Probability.localLimit_lattice` takes its place for integer
summands of maximal span one.

No moment hypothesis is needed. If `X 0` is not square integrable, its variance is `0` by Mathlib's
convention, the normal density with variance `0` is the zero function, and the theorem says that
`√n · P(Sₙ ∈ [x, x + h]) → 0` uniformly.

## Proof

If the second moment is finite, then `(Sₙ - n m) / √n` converges in distribution to `N(0, σ²)` by
the central limit theorem, and `σ² > 0` because the law is nonlattice, so this is the case
`a n = √n`, `b n = n m` of Stone's theorem in a stable domain of attraction,
`ProbabilityTheory.iIndepFun.localLimit_stable_nonlattice`.

With an infinite second moment, let `φ` be the characteristic function of `X 0`. For every `M`,
`|φ(t)|² ≤ 1 - M t²` for small `|t|`. With `M = 1` this holds for `|t| < δ₀`, so for `T < δ₀` and
every `δ > 0` it bounds `|φ|` by some `η < 1` on `δ ≤ |t| ≤ T`, whether or not the law is lattice.
Hence `∫_{|t| ≤ T} |φ(t)|ⁿ dt ≤ √(2π / (n M)) + 2 T ηⁿ` with `M` as large as we like
(`TauCeti.Probability.exists_forall_tendsto_sqrt_mul_integral_norm_charFun_pow`). By Esseen's
concentration inequality this integral, for a small `T`, bounds `P(Sₙ ∈ [x, x + h])` up to a factor
that depends only on `H` and `T`.

## Main results

* `TauCeti.Probability.localLimit_nonlattice`: Stone's local limit theorem at the scale `√n`.
* `TauCeti.Probability.eventually_sqrt_mul_measureReal_sum_mem_Icc_le_of_not_memLp`: with an
  infinite second moment, `√n · P(Sₙ ∈ [x, x + h]) → 0` uniformly, for lattice laws as well.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.4 (p. 164),
  for a finite second moment.
* C. Stone, *A local limit theorem for nonlattice multi-dimensional distribution functions*,
  Ann. Math. Statist. 36 (1965), 546–551.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Interval probabilities of sums with an infinite second moment.** If the summands are
independent and identically distributed but not square integrable, then
`√n · P(Sₙ ∈ [x, x + h]) → 0`, uniformly in the real `x` and in `h ∈ [0, H]`, where
`Sₙ = X 0 + ⋯ + X (n - 1)`. The law may be a lattice law. -/
theorem eventually_sqrt_mul_measureReal_sum_mem_Icc_le_of_not_memLp (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX : ¬ MemLp (X 0) 2 P) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      √(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} ≤ ε := by
  intro ε hε
  have := hindep.isProbabilityMeasure
  have hX₀ := (hident 0).aemeasurable_fst
  have hμ : ¬ MemLp id 2 (P.map (X 0)) := by
    rwa [memLp_map_measure_iff aestronglyMeasurable_id hX₀]
  obtain ⟨δ₀, hδ₀, hdecay⟩ := exists_forall_tendsto_sqrt_mul_integral_norm_charFun_pow hμ
  -- Esseen's inequality at a radius `r ≥ H / 2` with `r⁻¹ < δ₀`.
  set r := max (H / 2) (2 / δ₀)
  have hr : 0 < r := lt_max_of_lt_right (by positivity)
  have hrδ : r⁻¹ < δ₀ := by
    refine (inv_anti₀ (by positivity) (le_max_right _ _)).trans_lt ?_
    rw [inv_div]
    exact half_lt_self hδ₀
  have hlim := (hdecay r⁻¹ (inv_pos.2 hr).le hrδ).const_mul ((24 / 23) ^ 2 * r)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (ge_mem_nhds hε)] with n hn x h hh
  have hhr : h / 2 ≤ r := (div_le_div_of_nonneg_right hh.2 zero_le_two).trans (le_max_left _ _)
  have hE := (hindep.restrict (Finset.range n))
    |>.measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun
      (fun i _ ↦ (hident i).aemeasurable_fst) (x + h / 2) hr
  simp only [(hident _).map_eq, Finset.prod_const, Finset.card_range] at hE
  have hball : P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} ≤
      P.real {ω | |∑ i ∈ Finset.range n, X i ω - (x + h / 2)| ≤ r} := by
    refine measureReal_mono fun ω hω ↦ ?_
    rw [mem_ofPred_eq, abs_le]
    constructor <;> linarith [hω.1, hω.2]
  refine le_trans ?_ hn
  rw [mul_left_comm]
  gcongr
  exact hball.trans hE

/-- **Stone's local limit theorem at the scale `√n`.** Let `X 0, X 1, …` be independent,
identically distributed and real, with a nonlattice law, mean `m` and variance `σ²`, and let
`Sₙ = X 0 + ⋯ + X (n - 1)`. Then, uniformly in the real `x` and in `h ∈ [0, H]`,
`√n · P(Sₙ ∈ [x, x + h]) - h (2πσ²)^(-1/2) exp (-(x - n m)² / (2 n σ²)) → 0`; the second term is `h`
times the normal density with mean `0` and variance `σ²` at `(x - n m) / √n`. No moment is assumed:
if `X 0` is not square integrable, then `σ² = 0` by convention, the normal term is `0`, and the
statement says that `√n · P(Sₙ ∈ [x, x + h]) → 0` uniformly. -/
theorem localLimit_nonlattice (X : ℕ → Ω → ℝ) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hlattice : ¬ (P.map (X 0)).IsLatticeLaw)
    (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * gaussianPDFReal 0 (Var[X 0; P]).toNNReal ((x - n * P[X 0]) / √(n : ℝ))| ≤ ε := by
  intro ε hε
  have := hindep.isProbabilityMeasure
  by_cases hX : MemLp (X 0) 2 P
  swap
  · filter_upwards
      [eventually_sqrt_mul_measureReal_sum_mem_Icc_le_of_not_memLp X hindep hident hX H ε hε]
      with n hn x h hh
    rw [variance_of_not_memLp (hident 0).aemeasurable_fst.aestronglyMeasurable hX,
      Real.toNNReal_zero, gaussianPDFReal_zero_var, Pi.zero_apply, mul_zero, sub_zero,
      abs_of_nonneg (by positivity)]
    exact hn x h hh
  -- With a finite second moment, the central limit theorem holds with a normal limit of positive
  -- variance, and the general theorem applies.
  have hV := (Real.toNNReal_pos.2 (variance_pos_of_not_isLatticeLaw hX hlattice)).ne'
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id hX hindep hident
  rw [← charFunDensity_gaussianReal]
  exact hindep.localLimit_stable_nonlattice hident hlattice
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
    (isStableLawWithIndex_two_gaussianReal 0 hV).not_isDegenerate
    (by simpa only [div_eq_inv_mul] using hclt) H ε hε

end TauCeti.Probability
