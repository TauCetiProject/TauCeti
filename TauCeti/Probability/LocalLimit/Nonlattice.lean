/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.LocalLimit.Analytic
import TauCeti.Probability.LocalLimit.Density
import TauCeti.Probability.LocalLimit.Interval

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

Suppose first that the second moment is finite. By
`TauCeti.Probability.eventually_abs_mul_measureReal_Icc_sub_charFunDensity_le` it is enough that
for every `T > 0` the characteristic function `χ(t / √n)ⁿ` of `(Sₙ - n m) / √n`, cut off to
`|t| ≤ T √n`, converges in `L¹` to `exp (-σ² t² / 2)`. The convergence is pointwise by the central
limit theorem. On `|t| ≤ δ √n` it is dominated thanks to the bound `|χ(v)| ≤ exp (-σ² v² / 4)` near
`0`, and on `δ √n < |t| ≤ T √n` the law being nonlattice gives `|χ| ≤ η < 1`, so that this part is
at most `2 T √n ηⁿ` plus a Gaussian tail.

With an infinite second moment, let `φ` be the characteristic function of `X 0`. For every `M`,
`|φ(t)|² ≤ 1 - M t²` for small `|t|`. With `M = 1` this holds for `|t| < δ₀`, so for `T < δ₀` and
every `δ > 0` it bounds `|φ|` by some `η < 1` on `δ ≤ |t| ≤ T`, whether or not the law is lattice.
Hence `∫_{|t| ≤ T} |φ(t)|ⁿ dt ≤ √(2π / (n M)) + 2 T ηⁿ` with `M` as large as we like. By Esseen's
concentration inequality this integral, for a small `T`, bounds `P(Sₙ ∈ [x, x + h])` up to a factor
that depends only on `H` and `T`.

## Main results

* `TauCeti.Probability.localLimit_nonlattice`: Stone's local limit theorem at the scale `√n`.
* `TauCeti.Probability.eventually_sqrt_mul_measureReal_sum_mem_Icc_le_of_not_memLp`: with an
  infinite second moment, `√n · P(Sₙ ∈ [x, x + h]) → 0` uniformly, for lattice laws as well.
* `TauCeti.Probability.exists_forall_tendsto_sqrt_mul_integral_norm_charFun_pow`: for a law with an
  infinite second moment, `√n ∫_{-T}^{T} |φ(t)|ⁿ dt → 0` for all small `T`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.4 and its proof
  (pp. 164–166), for a finite second moment.
* C. Stone, *A local limit theorem for nonlattice multi-dimensional distribution functions*,
  Ann. Math. Statist. 36 (1965), 546–551.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The criterion for interval probabilities at the scale `√n`, for partial sums: it is enough
that the powers `χ(t / √n)ⁿ`, cut off to `|t| ≤ T √n`, converge in `L¹` to the characteristic
function of `ν` for every `T > 0`, where `χ` is the characteristic function of `X 0 - m`. -/
private theorem eventually_abs_sqrt_mul_measureReal_sum_mem_Icc_sub_le (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (m : ℝ) {ν : Measure ℝ}
    (hν : Integrable (charFun ν))
    (hlim : ∀ T > 0, Tendsto (fun n : ℕ ↦ ∫ t, ‖(Ioc (-(T * √n)) (T * √n)).indicator
      (fun t ↦ charFun (P.map fun ω ↦ X 0 ω - m) (t / √n) ^ n) t - charFun ν t‖) atTop (𝓝 0))
    (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ∀ h ∈ Icc 0 H,
      |√n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * ν.charFunDensity ((x - n * m) / √n)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hS (n : ℕ) : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
  have hφ (n : ℕ) : charFun ((P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω).map
      fun x ↦ (x - n * m) / √n) = fun t ↦ charFun (P.map fun ω ↦ X 0 ω - m) (t / √n) ^ n := by
    ext t
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hS n),
      ← charFun_map_inv_sqrt_mul_sum_sub hindep hident]
    simp only [Function.comp_def, div_eq_inv_mul]
  filter_upwards [eventually_abs_mul_measureReal_Icc_sub_charFunDensity_le
    (ρ := fun n : ℕ ↦ P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (b := fun n ↦ n * m)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hν
    (by simpa only [Function.comp_apply, hφ] using hlim) H hε] with n hn x h hh
  have h₁ := hn x h hh
  rwa [map_measureReal_apply_of_aemeasurable (hS n) measurableSet_Icc] at h₁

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
  set ε' := ε / (2 * π) with hε'
  have hε'₀ : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hnear⟩ := exists_mul_sq_le_one_sub_norm_charFun_sq hμ (2 / (π * ε' ^ 2))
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
  calc _ ≤ √n * (√(2 * π / (n * (2 / (π * ε' ^ 2)))) + 2 * T * √(1 - δ ^ 2) ^ n) := by gcongr
    _ = ε / 2 + 2 * T * (√n * √(1 - δ ^ 2) ^ n) := by
        rw [mul_add, hgauss, hε']
        field_simp
    _ < ε := by linarith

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
  have hV := variance_pos_of_not_isLatticeLaw hX hlattice
  set V := Var[X 0; P]
  set χ := charFun (P.map fun ω ↦ X 0 ω - P[X 0])
  have hnorm (t : ℝ) : ‖χ t‖ = ‖charFun (P.map (X 0)) t‖ :=
    Measure.norm_charFun_map_sub_const P (X 0) P[X 0] t
  have hν := integrable_charFun_gaussianReal 0 (v := V.toNNReal) (by simpa using hV)
  simp_rw [← charFunDensity_gaussianReal]
  refine eventually_abs_sqrt_mul_measureReal_sum_mem_Icc_sub_le hindep hident P[X 0] hν
    (fun T hT ↦ ?_) H hε
  have hlim (t : ℝ) : Tendsto (fun n : ℕ ↦ χ (t / √n) ^ n) atTop
      (𝓝 (charFun (gaussianReal 0 V.toNNReal) t)) := by
    have h₁ := (tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id) .id hX hindep
      hident).tendsto_charFun t
    simpa only [charFun_map_inv_sqrt_mul_sum_sub hindep hident, Measure.map_id] using h₁
  -- Near `0` the variance gives a Gaussian bound, away from `0` the law is nonlattice.
  obtain ⟨δ, hδ, hsmall⟩ := exists_norm_charFun_le_exp_neg_variance (hident 0).aemeasurable_fst
  have hδ' : 0 < min δ (T / 2) := by positivity
  obtain ⟨η, hη, hfar⟩ := Measure.exists_lt_one_norm_charFun_le_of_not_isLatticeLaw _ hlattice hδ' T
  exact tendsto_integral_norm_indicator_Ioc_pow_sub tendsto_id
    (.of_forall fun _ ↦ measurable_charFun.aemeasurable) hν (.of_forall hlim) hδ'
    ((min_le_right _ _).trans_lt (half_lt_self hT)) (div_pos hV four_pos)
    (.of_forall fun _ v hv ↦ (hnorm v).trans_le (hsmall v (hv.trans (min_le_left _ _)))) hη
    (.of_forall fun _ v h₁ h₂ ↦ (hnorm v).trans_le (hfar v h₁ h₂))

end TauCeti.Probability
